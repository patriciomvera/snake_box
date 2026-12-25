import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
def a0 : List Nat := [39464374272,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,59379802542092,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,230912744001564,230908447985693,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,420060422705197,525617834987566,525613538971695,406868431835184,420063108370481,406868430917682,543208410681395,420062571368500,420062570450997,55572860983,58794086456,63089053753,58794151994,63089119291,63089512508,486040249208894,521224621297727,459650894303296,486039175204929,521223547293762,450852653797443,521227842523204,486039173369925,521223545458758,459651433074759,490438295785544,525622667874377,459651431239754,490437758652491,525622130741324,455251237245005,525626425970766,490437756817487,525622128906320,490441517404241,486042933760082,486042931925075,552014705430612,490440978436181,512434434576470,525629111111767,543221297156184,512434433658969,508035313406042,525628573192283,525630184984668,521231601340509,521231599505502,525629647851615,525629646016608,516831405510753,33021464674,31947067491,31946543204,31945494629,33020809318,33020285031,33019236456,26577834089,26576785514,22281818219,3664450022650534889795930886252,66311589997,67385331822,65774129263,65773604976,65772556401,67385397362,66311000179,66310475892,66309427317,67384742006,67384217719,67383169144,60941766777,60940718202,56645750907,302267762492004626020765820,556419732115581,547622564827262,547622563254399,556418657849472,556418656276609,538822175264898,279308438048899,266113760596100,279307900129413,560817778692230,547623101763719,547623101239432,547623100190857,560817241297034,560817240772747,560817239724172,543220759761037,279309511921806,274910927491215,274910926442640,279308972953745,560818852565138,556420268658835,556420268134548,560818315169942,560818314645655,30506011840789780536712618436202648,295011697808224143180173473,398064284766375,398065358508205,19797929666750622442888318721102001,25962752079892577376412472009822386,468433028944056,30506011840789485172599462931763386,2069153403848387370242970064074006318682300,28883389355891336869634975299932349,345287726633155,111413072068,102286266565,36750057930947762262217,113023029450,102285611211,99063206097,111950074066,102285480147,111412809941,3773395998924552176819246731478,696981374102783361978077160749058582122711,101212262617,3733781917667420008022474756314,32470161148251430588636,295005647095979992025796829,3525793483219698919142050631902,277153449228916991009379161167478526178,297431763849446150641553635,3723878398533872666546276143332,3723878398533872686337485443301,101210689766,2828570663971066087,101211738345,3733781915305948501027127824618,28558900489821163078034899139006699,28558900489821163059899554081837292,3763492480381300689685441286381,110875087086,94768959727,696976719776319439693567222224401157886195,27747505070471363116819264557584629,3763492480381300689674971222262,3050483746679072898637832458487,111412285688,3773395996563080669823899799801,3773395996563116707419160842490,696982703574168056091517481936670884892925,4179440331810156906986159476990,309521907741522755330183423,309521907741311623594217729,85080571636512317136627024050283909379,2466237714718169757560147808516,2972668251002507526,2468265072334999816,3855294611787321609,3098725050708693258,114097164555,2828570663970148620,3109858921857354220447923507472,295012731510465797989470481,295011255230437562432753938,2179001770368223919152820293908,20528215269236653302680787537269016,4107722697297137946,25962752096817538851023880478265627,295005647204097169408266524,30992789678531565498054730271527199,39195906339,24795162540335207420196,29517817253581004345637,29517817271175069602086,30107896891158669955367,30108185121534821667112,30108185147923100733737,39846372423455736303915,3134852824983638317,3711313577287061807,3711348765417247025,26861305980577678692658,31583672463447323906355,31584104822205959606580,31584104822205691007285,27451601799733551108406,32173968282603196322103,32174472690159777059128,32174472690159508328761,26566410312165588341050,33649960036470056161595,33650104151658132017468,4143711926126645566,3351060798986621248,4215778315720823106,4215778316257694020,129756600832325,116561923379526,129756062912839,402469848453448,411265941475657,398071264022858,402469310533963,27452034198080779260236,33650680691584670011725,31289353326164871090510,33650680691583862575439,48110946184425621393745,3855534333513404755,4143764709665116501,4143782301851160919,4143782303461773657,48701314078768254816603,4215848693592887645,191337842970974,186939257491807,481643276636512,468448598135137,481643813507426,472846644646243,481642737668452,32174977212080062009701,508035851194726,516831944216935,516832481087848,4215875087778287978,2047375332365407694500056957029581749096812,3109936306392582184694204404078,30992789678531565876379095108882799,2436561010782828160068721873269,2069153403604909313644324564816465576989047,295012731618618168333963640,2416739460830457272853517996410,101211410811,111411237244,102284431741,3773395991840137655824617050494,5709469936918560072515004448829761915332366720,25962752021863400093065536457970049,37635699906033354150275,92082573701,20203696715578226576055978371223944,2416692306082340262381890441609,2466271571725911845520245133706,3050424501049752422387882791309,2466271564641623431916009689486,30830530399283615123786943664918928,3763492480381300654490598871441,85080896432399607344496919866110644629,547623098323350,4060598090105047969224826229143,251482546378110312668205464,113023685017,3496097431305398786334775841178,2416686261453242209024809800091,36750256177291491479964,309522645467146318597034401,102821302690,3793203032468739777818262507939,696982703330798930958641585321491863441829,98526663079,23762234893601007636907,27894593875670116110767,308312834257907733994901939,102823268789,696982703574227489305465317472948042207671,3405101791461773758,309522645683396082896179647,4630230433353634240,297428516934245611226206657,3733781915305984529824146788802,166173703189637101787670385428721013191,309521907705489559727772104,110339330505,3119755196439147967406891864523,110874169804,4110115682525797128192438309325,2535609509748563508814213517775,696979375635865440794415236090391373353424,102284235217,2337513710559841927693408276948,114634297813,309522350427347328759075286,112487010775,115168023000,101209379289,114632462810,4228957926297193634582754234843,309517775202462680950510044,37783526058004213338590,114095854047,696978715159865378626698897816232640385507,112486945252,3733781919438559667069225144806,3525797111177821447951516570087,115169595880,169494257635361510844028435956245074409,2069153403604909313643881680776333404279274,26612432974071876165585884099514865,3535711512562530955135843832307,2416692303573204730794384953845,20771693319789193640304440762831352,25962752021863400147132921242685945,2535609512109782783455913775610,2535592584787088904005767172603,261155133526665655663464956,95841587710,2308728140896677467511659840658200012657151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 129707717026817626493175526163162600722368130199533357631245471491311576933359548566431519987805127335627786031060623635698907926895588137411293806696789299775282154558296468894389288679040020615969411862721987281669235090196135843006889787691222519903023361061998117825944332233985280177186729713938056715091114945147412167939769679279513900433929094192582741342320588122306195831376969752362495267020550272856383987323305810240483153019552958921100130116247712056594473475889651778763704224208462023804232952919055291186503806651106331784750236784142073767642415652088896724274642454997513895475247960756092058520632539317025713060931641862542598921610538031416089312100603125439475317411103395993033834015940407882161069115622604442116544624573450818187716829123142642477248158122057993364841027525151316094779793966152925676310242933799559254625210494564815864329565544096330982784110961091995990436057864541138195181502431060044510547863581198551987719468904086880932540380758312129731778738886197493976812379168558431958169696372795787276278613427348749305014719263820561965141979567075212311307062922653626476429039568833173048300519686071637904440149434895933883988487422824375047381600519206025649756181984862015775216596515950870389023401190490382668246157540558768822074407860166829292406747730761480372136583837534030968897460383187238131559543887923645971622959413695153914784959377462075226523453853239050128808801747163117427577199440044888215959670943858206932684175327327221641651884716235626022596748515492636683773853690746681398877278389967714932726290284523437783226764961546985488927447041502452857326341240675639335888224915920037650726902724472346191925237686841647238220500952016276436855545350376337782833171092425913353416734082020572408145990534018444482650352142099412341553527082538861870656879579407712104303183502184172866490411461065342417452914636198388440176087238850678682453816948021011728203340630473828714435031671362672063554174084802604333817927806073349090256422092056510593199099641148727945823388283614778090445397784958512474979420865843287929251533573322557743739479373048322588830679697742709777930252599566405004591499363563106683493255325254101877058851409116625733706645551699111224526323675358804179775722321208822194575871959112658381334043547039812317635047585376555703707283980677358408087498836584872384364176122456230713659417430243310981268518469971934200905816932481970364115626566620949143520255337850444571276657562613695159058669397994922235897896199859400624301982603548178685830974425447107492292958123273131580208396287426567775959767301213471770477049568661791750800700190748464479451092976935147377868597203207742312604611963281106024832243158602295138469015662700917661613419662012023195862293482911842492125520383462534053461662266270214643134218412870083809692476845264490183813141163271323073767580568608619898316399736734558534933355452294207310418688566980957836923804162401620595323894747599646678439552607024590402185371818619954561817534777503205440154449588518188385635112887578402821550879879023026774268903470215582860444181593264693032240438883582224088027633336494746964082177810016629335049239478191350051296668973807584001996005884376539193084733852593034870048042306174555367004821726683441141586873594815714543095073946577998580932335369201684337292681867140837082988422101283373021606775844560139860657262136715874209781459041405590654545925211007385879228679534737184557903645192012487450524046265203211009757818753057325353320346895918638790991845140494931512299455507563718245347908996105098459184638622363404378560866206786859792042421777094621912425252036624767116411724158410278488968180859687016222572930722830452599087263891607374231319648717256718288207042417130473936095951814815128079829515762156926689267364871186564511137179446803067467280625147539416057635309867660137871556147685951136249181999572096234465427962743677883768554531654787497243269063568998135747193382476176719675599013031684272894588601936913649227510374605345035545658352364006227487592594601740227307260485687988319780980159695773827252994755399325599928050628570336712562460886164312066)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [237277583079404843588110059891242177028,113021456901,102284038662,3783299521305122741461758972423,2047375331797450693488095628601432407675401,111949287946,2047375332365407694500056957029581750145547,5709649634589617181709917370910577794564526604,2900663432448315918,37339615071783410504210,308312096280054001072411157,2139403405146746744934171709975,301051014243997462827766296,3621230590160048665,31732021037371931005466,2139420336602033732033748537884,3496097432190896545068362273314,36750112053307322602020,295011697808224134318658085,308312834257920928134238759,30506001942105612290022095569293864,30830500685095895032009041818554922,301051014243997454774669867,110876398124,82955899437,92084539951,113022505520,91545834033,110338544179,3909566521305731637,3909566521306518070,94768894519,309522350517476503427224120,3333000191993844282,4558164037853516347,20528274693979708235415442967007806,86177911359,115169989184,91546620481,111948763716,101211345477,111946928710,279293744178296237845058126,111947715151,115708039760,116243075665,631625224389899330441326747595227770786386,543216461877843,268413411711560621195203157,413470488450011326327755352,309522645665377284733538906,538809288495707,114634429020,102283252317,3367343204000553657863777161824,101210296930,2139419128709628192471013134949,3733769825604958437173826884198,3060342529211794655077980967528,393664624464489,3477168178373071466,3477168178370843243,4630195248981480044,94767059565,115170382447,3723869935314923325417062142576,84567298673,3060335275214119078536250462834,116241896051,4053699299419361908,110873252469,305885389230775280165589623,3733781915305984538622387294840,309521760131528172884660857,2386991418316611182935186608766,30505942512520507894589773817057925,547622561387142,305894982708713084797325962,696975390548343466654173791035206272684683,30505942512520507606339600282030732,4053730104537191059,3179170265135377921180229571220,36601799413621196591767,3377255188124370147898277368473,5709671416650001142848737455092506658691748507,309521021829358072054551198,116241765023,3377206820907361338047855202977,37340551996459176792739,308309292032646041167401637,696975387951878086045910720626117986357928,4228957934562307853889759351465,5709649634590590866137211279969364507026789036,327668424643248,2337496786336146917072230191799,111409926840,91545703097,658863764641812813899765644146821007282876,305885979526554850129711805,5174252060130572374919735821926356673981190847,24989127097901136677703773338604224,2535602258555117275268959965889,30830500677841897176270915827012291,3723874771756413820453822173895,2535602259293131199588933604041,2228519375481486008107172139728,309522350427347330101252819,658863765453128986948294088357766152983264,3525793482629349026009961337573,116242682598,301054408678979835053249256,2822658046391908618701372396265,113020539626,20528274693979708235415436524557036,301058836167914263832040173,301051014117890070554481390,301051013685478532941746928,77050188529,2783002856490740222604595630834,2228553230422868340097043960576,115168154369,3188933404172620546,2535602259293131225977212670723,2466273990020489103136084235012,2466273985887697764501454623495,3733733552221550857218802979592,696978715159736631650144885105955707687689,106579596042,35569466286038946714386,2188929472002876404135522210580,114094936853,24989127097901874673604897635177238,25963187852927376764293770183185176,28558900526089675608296515823440665,28558890615315806407566541582209818,15254194488525728526929091183088412,37783417958417406104350,301054408534926234663260961,20771544739177414800245473228100388,2505862676308218940559023149862,25962752096817538851017276966015783,2466248598445738116050577986345,3367337155091774904431989625644,4125695326173926189,15659842680596105442085650321675062,3723878398533872664338930373431,22717170371062338806881139238245176,3260977809439724347,5397422868256251734110376840413778372941452093,3733767407458171298334319973182,309521760131561166825886528,2505891698054629703074910245701,115708171078,261158970269176840963724103,2060181287704392399250813883210,3763492480381354750471275680587,2535573240645719407059767661388,23123214745060572502395818968093517,305894982168248144163705678,696959437215928667055878524734971201327951,86177649489,696981374102783336584288512231770889917267,3724005336778040008708385936212,76513317717,696978715159736629234064511634332235469654,205375867702510263550828125266090529628,4630261234711532381,3405119383649784670,696978715159736631649702163248186678448991,696978715159825763332973432498943389471584,3387150241382492785279350117217,4486062470865818466,551988664079204,3387186512698874105117072888679,305886717450398385488663401,281805747016070815818368521879325119340,4630248025539613550,301054408372735060392055663,3367340786149004507199608329072,2047364698541441415170712255066095569474417,205376111140952779020607747143664014199,35274390528624593081208,85080409565408419409273415886410093436,3723878398533872664343494792061,3723869935315049426208776000383,111411499905,3773395996563116707419159270274,696981374102783342633197795423546388779907,16815404409903687393688016553646282997443990410,3405119387944752011,3367343204000643734258934485901,301058541290275644221690767,33945288105427861017489,3783299521305050677263940031378,461828554846755164491027347,305894982708768070848746388,3763492480381300654490599134101,464033369756566,261150115777978264850502552,227301668694507496554763161,301058098532389076026004379,25962752021863400147132921242686364,3367337155829698736959615800221,1851340786573205404646491160347910930568094,25962742186043669650287302724785055,2228553227175755047148752343969,2505885651211994240328923124647,2047288275071379202564536148503400390857644,276872497293144161027920818,213350911158652800849216742856032129979,92083491773,631625224633317973171051116414000811086783,115706926016,4630248007016649665,3377240671420984715371491234755,4485992089236018116,2466271568036058467073384289222,301058098586432271553434568,30992789678532008598214867998970826,29517763210385475900363,301050276302176912354677709,4179382293777139200836807955406,80427705743796209186721612236208444367,696981373615767782922593417164850370843602,4630230441943569363,3763492480381300654496773182420,2525669720921750189614031705045,3981527350535787480,268414002115584923433702361,94768239578,696962762638974782829834699979537490383836,5709649634588562268607797672161985380414723041,102823138274,168167706273830821572112055185643934696,4169536812676609600694601389034,696981374102783336587683127520880899265516,295012731600610368238523374,2069121502376488532259658396730630276256751,189425375231147869802389764286326641653,2900654636356604919,23762162853617411593209,5709649634590590935470316698503629279748199420,10223433859156518355135774653355006,308313424697861878548534271]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 363326169023134711915980308305003356432431271012723370193502366743362861556881319988002014299286843368629154469398039137473625474322475314418776872301275369638091935710672155929670886913598634909907481484524772720386050954744388370158063757319174567775840439696236344499392152914762316814218760840973993399203114110340071884317779895844831318700093885522849641963253118679004681408569792119934799337190988178467309227283457479818992390592130599949398881657732520583860295941436132696949524266668013691503655122712304447196981774291249780175345628233925184841310653315611738568339986756193152405776904820840242194635238988541007913668289640460612957535439759581590299691114473094871342821086749534029467002507926633721917262414287973544834705233192417465085667030272890106318865664288695477673052578550918139512631900387321223818747974625790473644226332612615999555242112881676288830525629306074234709522637606771406038371852759220409360038954450323330274521376404329451700629401542152745156536206487226214380189718933115631975504985990937920006672061575376502611480809753571523593149525800398147214011542529872517920718739663333504527209616376521611362111482850753782201979234791137680069334094634058006537845041626729658330323555261935431879874155606419843831135133305407485798842842698923152025694082334273458972570422014207116715471769409245339775823748721241808440120039917729400509469077031557389905139424828790736955543053354722946767296452338512676070193051081787069096261370514625525652305877440396904450804886323456302876988803601081126197324231091380594645685386041158892325531338848592264619326376752612776673166009382958959274758930118809405465583311783110404182794977587505065438734775825738537086549652757188507945607620004853431525252186332305301350305015268042466500503695349183521896719540896737133651813089260102142321472368052027728792170205580634527091041285970363024151937139090872474732424836351590025947383230286234386967822708446134605468139984585365997491128184300020874418238170927403925801361836112962210784353223828445468100113697060035253873330646208512101606667410439638874849906258792243953674842956257173127658710542019567399188199565890973153252482955857517522956859328389154243178933117059747632611757511465073941217931325655453391764393020879489335134255684469393849302722227739392871459721303557011016290555389052491206221044890641772463620602238036109957081031038948649384596256716279530476822274539233637026621826294485920513163733791993156422281606918349337893171213528082427982615314965512670075602637936059691760154762549348418138011651942351641700235778338058859359091300616867179305859542621285930929105722161759417240853572561129143402741167227520683909967109042434170664098996751928717561149322994504085358784875664372493656123614749555659554543262368355380887766609206794949502494755424277613559755700358540316786540182753707038187116771718971844112450036375919788800743544017225726241291338179446661140760264198342943482181024005250594661077267390529160797677239369625106802624762204210650542018777720599619944839416696899621670426582749554505634827230564963666820918508713028546315034455252274508128830520454651565539790058430761142782922811378311068760075636440711804471898382741184577513789094125042471278265104624067645889478429155005832535785430448444698706265275587153777850485427440136531067744237142217744307884315292305693022077289714473749195705062997573181859591979070695974273795800259770859822211695982712525053040418847296883263795296314694642519119176498316284098688342609858239185922790566306143693440917558339692842871710379578282547744161181894040804797663421900308174796000869781775874320972156500275243672960352443644831633095683904027746384286386187467767676)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [309522645521213707139388417,2535607095586705494855033197589,93181479509729049178355104372686266487767009203308,309521317409670403855225965,2069142770024421090913625362110526580724846,275160580959274943605189786606227821680,277154422952952317414545497196648338545,643586502375149107664714944455693763168367679946495096,27585275527173273435013798521607289,27586166850049729907854410634630266,85080734133502650473727616095751115901,226643759113131562415362009980934689924,3169357432705607112966095770758,9817835178638213564422841539630218,20528235079903912113953252200715406,309518217924320462598313104,25476241661386796118286134603125906,37340479921228655137941,696978715159895089185427939478009283613847,24989127097901136677734559664182424,37783490024808610927770,4053593749522486427,2535607091159018465829089350815,4486128434318415009,30830500685096632955806388292818082,25475914766627096899847910121706659,25476598182064331606644001990415525,10884026937243248534600095947478644943449494699,30992789678531565876357098164425900,2387020436816935488611519829166,291385068013400438760281263,199393368086580535796344335724540630194,10304702164991478401066422056654005,308309292032646041163240630,1039984003682651840909436984366004775294139,2535573241531163122596215526588,2535609509748473419240485950653,3367337155829698741366789117118,2535609509748473419229479867584,37635573774458804376770,23041728506161468258095874416710851,5397411963268962988559803750810151665195947207,162184477164676966329528653120705008841,7700179592930818284975712998420560121403154125110058292428,419654487516093352603770795587804334603365970731824586203566052574,1393966072005891313583303992896390014178531,251480184870609704674923748,37635663831053085709541,20771713134087215055784415351215336,27747505066844585657975377033467113,27748544965491805048157392490763498,51227354412164778196979895966896824076275204697339582562833662,37340551996411657491714,169496609632190817485284704506316723474,1053683866360211352771967644257314650049991423959242010,1393966072005891313579614427823081800897824,51428270743479997838819843187676236007865879743506146632537390,35274444571820121527600,82955769137,631622563905409290578813469398817653265715,23041728506161468258095874416710968,51227354412164047446161230515437722233858846555829754596562339,3437809560727794795834132509714126342057235312867849957118451095573948,170161143768255052534732516515558233536,3367345621852282965716307154369,208698694095027766174269825506937116098,170161873984538946456008863840242537924,25070207200585007647063711259694535,51428123614927877367555629665681769310568963152136719747913165,17931512164243639475483996836500942,30505942510102213317329964324623824,15482517865710682153729525889005373216002564750174502780705042503200209355741495694847]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 421796078257520288882982813579034319807264742712347449689834545448530558124283842960184423902042649214984673568080215086304749568590743405218852188699132010548581615087183427458968008958911485903764145995653816200941853279647233797314630875951827848290118097207338051889559772738044539507784257196314272653556571087107343220113867229622531839060077477147539864653633595093725208919249675342312305009109509321738011379621817533507528337262113964077472993348792992834311641257363340278894175808410932654417876961576056700168904451404520326047569890536467197784618810352980987587450782189632897869139230565016440723931516332350407656639240637721086393082830275746114543686615556541720081097998555415675407533320277807466098242072363280784777202317001500789913392108132182472691932933360256327264477669075167613190281091333195420953622302227669690904245779189903291948853359184722384715787053968752656619181792656506859993062828691293654850189208074600677421342077189221144079644833698772312295555363415940840592638949823301053636437350076163909644656121839840130948695551563040143830960367518136230536263243956855611080869068166394269457642898812957198130560541193137093334244663496825602811437891319099837440410286119345304824317486593487152789031718267851044416203890896783130800843416700142982836799989966890120008974518476720931375362173208553383109864741793289134469915409984039846474897266349366630881794410381475039294885719969965586112528664813040336864496777738391778722050609056783061868413624895239883817750013012827069041526259735506807365489472636640843979589710786078458251710251899361183979820016185956989167862757096897321984725113015551201259861990130418329707136681767954236499280752073564335484729661937035558297459009513751082428070064337644643166172113679766587030234482654475976865881221454586228925735835511392094169291948158332441643320160691441106318847771633646185419785378143445938011552556260251647747780994982122502938639728653832151870160487138899026391569969836893156902449801895215788566930472683585444325959306273913266419481160981920512355585422201668338402397684045563036536835014511365486440974373379677442992605385758767853360395764026931734002694128769629889187989396164698479690673558735853739963890128246074418803971412463985960821399632204066689865389640121057127226898797884347727386613817084457119388238609066677321516130144288770086760313539747767622151556973083320137308777407440983998826289226331226385718966963235127986539368288274124802686971005697265121097959400922309165990116287525465379904503941000882696579285721842671067430644001668275734033192797002461579804323223251998160834146804656840794247079960057057100702337254632617096415856631352760120062192380785934376199298322360022063078164222121193604176967348033670309996586917205656476943499975663637846277228205700073812576639856373701691145804057861547660647503143309659404039502968573251128115677538459427597000226792120615623471197227723167516695798890146163221991468280462329722)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [696975387951878086046353748768245974439429,6253339161641029494341273080090583719170907309536178738817,691530869837734347137565324221160859768453,102822352519,696982703330798934589699265315005591983753,15165884363526664913933218418854405305583408783,114096772796,5174360963117194696409208404110017364249679550,2436534410725430145578361460415,28558890615315806407443396011267898,416360263961302281968611111241573113719878280580335807517684242258,50825227534324406443261294927879972281050062508764214665549661,25070326074256865352370201421682534,50825227534339022842280806265960643904591758243159187361765230,170161711725259698357772349279891396471,1393962083591618358769424305634647139456890,1851340786573205404646491160354512563738492,28558900526089675608296515823441789,2535602258996902140193845057408,4558164054496515969,20771653705711036570010122649638789,23041728506159402222755218484402054,170161387157184811581522937942889994119,28272963879487196122609243012804430780242034950540488460420693408606721937,124239058510516860380880824730073782410013447952277,3410823282370031944833633430554811103500784183914708339266484171282420,3157335509700473662985513071841626366808148878784292834366958082277133167851345919]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 173258493271635796928228769134436533796906955716727270592891953008129182829328874193152530137622226308577937722776941685055582513155967560049641163443585343660952483574283642208852287478088305613464298032589751013243893007143385860710214392068451493801811088792386643514604428242038344870165070089223552927024386625668151504561345958867781614768024245415093012935128980121359857440612827263710657443271986280042725422658753803156362461936244861533083563290937524497578611137611629932902337928058489895472663111388752369892900205771141936336619260771071052739438996234649194166889403180038665437336566414293009779454663979293966025865250073199909884969129005119268774721717709709378775054141167703132648783167501528631386756505692635139129712692295979816850878119907001293897731515250456227439001414745428477883764880389897120132279862907190070972041763070679820540474959640873692757399444609013685469903264512555002084263154150147233617303314633577137626218235428040068171501205438761801206826131086424877918631664587718137943261386504970810284706953798979255101173493497549195615388017796490847641309310502202603748167974544762859120934487938970036726018813082068883020180037236752042139898748731012831350617033004494501709402901269745830976044256856809171824752411053305676015005949268244874740184682267584197476493805009582553868269105755111228248073706040948075784744755854196550860871295276162049370129644632671432049098124930359666698303341706743197963709824623955548601096692040414140531810572875865237987203499792743123087519561712488200114410982331415701049439596294845241878040196413893711690958314976211889826515055456269864299753636505568128399037311329578535152486787617357327801116904350244189254119194366929721958672322977314535481784186075936483540996394248453921162206036671428437896079361338583585253836229435744884732608670551187576302704236545799646249482469593157911237846180709764717410711421344286522873784507442004070703475589913017576303207674197963605913919116069276638912399056022331415459707417859071110489045780113420259869743451976380476953054151380525563629610307604107288890750434722199305870792207501328556194387298043332731202765707218946413030939298439843845037358898285250987341827872687013411619602705094511278922265488694484320801063358422600221622329875231405992787556466166850735615647724448938136115343021761230464316150237232925074695484596435306297695348642818188503478472926213969914305382526844144556621628083496290863985175268280474794562109114829792993820575208777859392958918241719963007489017749491441679395226874442108415901752365652426685033778623063405315904782370464585923339956889137287443597336139626842189554144756935922564421977263857873158956649305796812433680618096512660392092262678077475527708519777458982756925954877534564730565282271269933154671137596953533408194568129319388274603300189992131581)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [50825227534324406220150393779391631052390416152543450599364677,20771653708129330787032541903132744,42387651298886783945400084295674830009436861929595,11419337388782780924555013006094598384135018627,3410823282371037447497227717538920787279437196087682034232975013026053,2773168248785530329362929948934,22717170354137377332263135310551308,186110175648617515027247293419416590608,1897341153707236865446816319980554603721779836603788122828005241348038368418208071,309521760131528181208062282,22717170371062338806881139238246731,27666325922917665504982516741216592,301058983327531287866415442,27747594227541633876106269963262291,470613796428117,1393964741804221002479084519859043618003303,5709649635920062161694806778472223415649048938,115706861931,3050424506805154581182138685804,3387157494051966750919270111597,1039987328699752625150122704742729327974766,3050424501049752422387882269039,8544979005248924822614042099278852768002909388366626787000004062475725230111053303884913251588562,27941464329183538353058502346557069615922758125469823156669376931480312317,33507798554978708276507289328589311]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 61546908419252712444910003747715000936157557600286215694597355738423764810079098059544151519845368434005766086057756473815474776541827236789376811206268832190127533343607674143378865455226434960276253181492890436805645884364694100025744230313377633119156883166136310550724386540371455025534281954913442647486805060028335838090593486993358799185069953337391552679522812428173141937379405243934707684858244773681017982546904109215665641608963739266508086379628287752523083266303986661250006996608399851946300963804878657944747784622748342255789949632433269977468701595656583858974664031468823677143659066446083586780087603448387611154964062793602097573577743274138404729820717186648945894232865218700382322724385598827402033625028376352616356716046559323528853445229812140811608615065655824222021835757271940597308646234481465957760742513075118341328301284032129109105709617218769750874698958299870780699523934150175732460616801700190981687292664961035154059795202944159757024177763711614248347002731709056396956357543311550866569733059562569242833244055325655682559304924548574525742655642892829194825326996163790427972959541399056424190132284206129915600461470706996169512715397301261553007988509014131393011915645467293313519294128560380880657334032482243663027726301666598717851411458731413707986316755640860349055134359373244498448577292127013033232106769542714770890397427678828101241751732170554719614130142402670770029582886703778967710718021489069222354389784031625929684336441614889169505541525746006867785393384202297588077992733633070380525717980818708625369324696599345291038970816606935703495552180311932620423653261497466758214889391323396268543568050826950970602648618015559743583411472094074649875747310274928348445351725176625409261685089853372366705728490938238609640306837056352962396401141938387174317522102340535655466839307458944551964982436274149966116686630610056548945802222840678841973450054339430200976544443648815795047295670015500319157885546151562881930481920280880578685462054469808343999981904149521083864143550810826549957096917601924371827714888002292942024705851524741527475927266797768937356876587571795097770463477130211541372506043776669273577088350056103607227752210393189620698934380999472092600703077331319830856680166007357888919975931857217446139648951973923354280113847055584883117634633823538994114617149824653426159250812828607131756278899759325716674291562034222296440419141752871885542725147588760579739151645211824858382212148263785004123986352679196838700864459501730880128173896810120650002085895483576139561063786411409607754467373773636174944994225590068917484663538777376530967271915339381981800930813632807042547960416324713193056230065437023565222248309427207749663312885243269683167320400396267841253025813800513764789039519879216807800804211115540490476577892424149808851537783954924)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [691534197289041227899465054364624648542797,6204251407998584743667378727503872052852252893854556592772,3603101826064489093,512428528081544,5040556489931438519799631004124939291076369035,5709682301696516845443603174216382146270599830,472846644157079,2535609513438380744113234320027,35274372424054317783708,11285489356786677784007641040092790576164510371,151276838801137227755618041673912165045427537320618,28558900526089675608296530587425451,44215688136765848354544851253781921725171383278252,30992789678531565876357098969733805,696973397598874832533676277728827463965359,696973397598874853085415211177519138511537,696978715159895100070040429053114183588530,4594223630059444916,4288379048182891878979671694005,3451289536271081566087060105209072125546715676291381960461466519313078,27747218134252147841720,3387150244924393752633693903546,265991427100954327112653500,308311653612226236653705917,3723877190198438995841274092222,261155133526670056931203775,2139353838155034741221621406401,696978715159865368954259233132682360167106,2535609513438380717723344640707,29856974738307892383735692444310212,25475964356764217491943253638814407,3477168185889266376,3773381483992360453131809200841,696981374102783347463882910898697907346124,82218076064157726863610773826065719025019273222875,4110191854149645906175587261148,3050424501049698372586425653981,3050428136091370625695794993886,4120019211105194389698636421855,85080409565396324099464226353736981217,696978715159895089184099233395771970296546,2525689064472805861821340195556,1388512247267268692208607853587410241460969,2535609509748563508813944888042,1039987993719953361225076880866102844857067,696978715159776246944607985985818578262765,62074235298668063604369877719334597484680949290783563305687868,2525703573353618755830309886781,419654487050208731008144762465168015045417453407584794080147282787,2535609513880561791650951240551,2535609513438380735317409569655,631625222361430574600788342190643834657658,419654487638749878251977921376289391845236712178503479123625253862,4341964877123034087,2535592586705838553249530256360,3410844677948682012922001419576168602037480208420795151661498731469823]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 804634909244243331451461784853685469164464764387721498392328685244434972209761178020449908204479808684830162284886347350519302305613667123108141370156153019238000507769010585691850658823344808331239020209210597730613330690614489947775373695014042678522197635280034756937830287837099453761749377139522268908615948578702036271050607204000836044228615420607727181311395441361484070999182533421685633296529586021558425992799826752979035343871952976477063959443155540238176509878186499554394531807774194715275091068463684243166130787293871800843182085278074712963670639144061810596444772597247589566799659843793648328150146249173569380647556541292841222739084178921564298131845425184198192870202133052798940410901241554537718112633696711879777146022329797168663626054449961181782593130392284191384624575800713838437059862692353045476010808283820082174457381499690054290977074176633531147810645867324883491825100055186100003164812866132485869485240616653516560612855675541434421474807256047489806489796437272298180611511243717970797839126568225309230049552490062938985300773012174356290073398116415026110070264115819727575102202962708120991297603370615372899334158853607574275038678976483536789336620441748880211663996775889876604924069827560652672135853596690170187880586724830804100428321193115515900960277829451392613973526953910955396281652374647872033696035631863224556805365727737128755109343425303869554675803633867351711278638193214013719058205708394172320108183878379759867278481204918539265223730531014777985275512085003078645001917004461747313652649705831880498724721503270025034204277133717133053346475366063131107881728127587525992969852617843055167754180200870831074910077246054717644437776237679035577295041220017704488658184488832132203578119120010949207915570641327488549942781683055822163844775343170256117013065576721526804973270027032501117369060492517683027991899777533779153367621623939966396748430680223272898103475004642217427219289877043713737423674869252400866469610543570105992071532160017227903098252849438790307732285398799261433558457304845035622970729421600055952103047626620660233694710073381237802530372115143956105181924337819590660601753628236162019843726949465744580696794511109298653374247284938077535733729939288782935475708422295083176269911274063708189247979828286225259212762377234132604905108038782340471895112585117981672316214817769579317388045824751142274680852419612615783651201053031492158574393742167080248816841348260067188885865295672134329905285571149093952364582014214881989984705735676547628603520750017368181732089111518664531330163960220742240277758998717311929620590233988307666000484550381938419629012761891485146426261033050754003278461169258126833860943306809526986586190659760361751556222765459054466952815863714478469117788981993157659409456150970963354101457241560694566468631837441461898252085586145897562974877235524558737565866302563777930218604370369187165505085)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [6253339165294962369305176718471130856747024397060794883098,20690563683795981453724519863491708,169497097697633707674127224990917893248,15209739850620408682285936955627833637412150704,308313424697795897379823026,5397411963268962988559803750810151665195949495,295012731618618159744032184,5397411963268962988559803750810151665195949501,6253339164198836114081085158973151048666181790956757065172,20690563677750319049715484291538393,419654487344453861165146363329418385371352364486230532308488297960,11374757673133321302774188681941404094517681645,573443012859249208600918344613630116230912873622767850283464693288359345111746327691426890369622614777340,20771524898283911517656106212007423]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2238770969316192130206103686904177494395842297508181320842965378199753656095660540922535556106911246343225483966860710942332424581520753367609549168905937831902540378188282992274525105687417540223342527208680921990737844285441251120667102521744819806201598004112725302313596820630938360437183057915211462397441074814535694267417591443574663152284562817607772355357056293076523921233707013993735778104724746539781448972398844905554650602738874228465243712807155092990911657402084493851327853390597968749177237849079697532950048989155753051125674792886413995959111176689585198400728566629258031308927653063183615820420781330031135072734889983202428504664332134410655764508766632013725094732863625558534824039177067583340954025434437957139699638627277048334125836032027338869318943386406461662915874977646734955895490212700634240053512811610907440191874657473458761625854994756953119203481969678117549744106834899894095013465492485965182494549497533239691590860031035271122529676678746970676825730176493581953743982404794253416891839491452346280210435624552206831708994155448424382023732044022373438364568815857123345050036805029828936839983053429708720027433488717621659050794412310537883158131320554422649055644340708171471511908917854653829821410462061998421270770928766605789689605054730878887096236311187603588486352838821936559418810419605828399751825279337244942967713052462692981975858306610359980689346146616745703807637093021814066957416926570012005991675564828814436093437466825320239468891719903970286635053823263434360494962486305230376427280798401922029861948331059212605822383077116000426930391415363401214574476656675985112512786024886621597572124944193790616085160061682076635527849486007899795173058312349231712112392076729444471022651310342978764569116485098016005768949005022217006089506400446003560030248225711187712263322278241294678053738138698403048292531263687607163675851295125421784751940967884907915959314383483293361105761016647676135611468319585516124710928793038076424058196057279922616689330098686675104716189615184595492344168034967280938506128433767486240792827185707121308968472378618586533353982142334198565691103417259402006147183046933882905785509247187802264533760292720771532206641727468939241700146433858110834469601978857491267950963894692197139897625743038286894731371771964966986428326232019091420840123331302873317324659766608063107059426314038353964286433350488478622568665637031505367123477547429014957768963991015035376307412215336216781584255064713590641246762835944513350539939785981904199660247398948615902679343625718650539148426445059782136195867258580849694996282470607939334301961616643432199287879667405529576453080267581192652933167986133847096399216375621042172694675792545206859409978235348817447836293194093584047180649333620832486776)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2594321892443201125,763347065094763351913816451255259008611477373204438828,2535607095586705459666366144302,20771713134086034446171294494170930,3377255186353266526451082469172,2535609513881156660471224082236,28272963839990667054193555500385717461801491771047936029475156423202185047,38483200980066882852126221622785706676845674913030804690468390265022963733239905106425263051988948330112564731828,1889955792497595568691039220156366218635820441771272017107328947223697808708739036,6277859095045790323647010270318190165775545429489395671007,1889955792607983063732245305602189371457378875402270614866219463984161244385910783]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1026848381283036453965607745212963633604364431483009115437152336488086527386397407945400060953920020114506401274340156528118702016575674540716391827629992924434012221352352718256051416105963782513137100275174798997600173158476874222371399742817740448220919693312871958006324795402042636203627832932558718050197905695248035974804852935560470102768923341761781246500628560606685359721569509473899604297297804629190059146601096241357235533875463809380208092885968259710276703879556279602361303136071170327395521769815205472139625134150734695468262893383018038367836013094988422416898115458219585639349902566786655677214696509038955012070780975537288757412055927132510007806415080930619820317563513927458329281125679706240908177358634195581592800857599335637615900308045656544829188637253953687577296694407490941404413831310963185055789106232156898832040536184816707789788208342223588041943023437523986768070810449297981215504706683303675030919366446179464868699158187164718060711826344371054749701636589392552237113720687072403709998579060340137024268743496747288876604266225371431767984834482852880717954006101897944169826285414097771716997107908723955564324807836975918092095990386387650281002947167138788292572812550176928107643051911786537085906477171715762375170550768074385689630263292004631370132286291186817233254061086675903491251400459319246326712944385615728670739930356093333617151607921895335659304800003696535524489700032725397196990053309325643316904334476654650992822373795777454738363951409122568987767845177669251767649434714299864031745145454274069065740662431390992813083635038569855435366246562992416267594695787865623290103818579365436777388691435227561826988412726794799143931560096169740177876151726614752165679435263835192399841782910216262809699505316368234384850361794998497794851523063212476984121665053090444125347399587108846032139998696586940529055732538500464939000897308262440532827793232533694941350628688496709592643686584558469546927741141396466197506211402072076726958551528123120813352752165858928389354728991035977657894644104900454025925894420608245426263867513914191559813704995167025348601366561204715376746773933572194979163550035263563659202046916641901146646775167962802918623016464880671142225012786679470896421060594453915366327454055536412355705768125346568386317247649702528770881522213227395571622402164763017664737776147056959144898868837902207747621149704572627293423450313959623335137220671049906944981788300760088108597782323328817439073968568280884385125012982246047837217061071695524451784130912119785035651905234790706730131980680551725942129545554468256442396641607523495152907407557493187042120256912217208185690011801156340538681124704967666808283300185612861764342629186287919426203100428649958674837585675202569436462192125)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [35274444560822589333582,763347065094763380494165541307766329557728209807220935,631625224633337783838457141342288332071113,2003732131537542069766782277191750594863469,3723878398533872664346716021102,5174273840196303125204644886426800130582258031,309520579431803472500269425,763347065094763399767971480189046486662930583872217508,37635916076618324091304,169497097677846010301360746454853231035,51227354424137399387194140885372136222560958732552622775607752,37635916048028336595403,15482517843997346017076114393359639814225647120799532107275533452419844842518659867117,51227354376243624241386588495454004093916023024834749475201534,4485992096750903807]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 46005091765823725450224547593331030140651977079372931744355715634019330850562309022503790344764858307303202978620907929098617543305515690946664348921426705019883334426396481350537444690178391045249737769897558056264373040125094513531776574669187240297688925683899836681948348343550798174697489048053249355337583572354838966135873955182176060521930555989912070257995711534693115704041717781451737846973837170394862660428267201728701906544804931588121171647884863330374576133982562250508419390138072597337172582398919789718233979064566341210517411747728677190200124966507829057512818509837380276944158001892540544595620562357520538090442258557534819014465118945854097136537044442884933477557651712007408952912705695752680501708368257802731444439963675366271409373792124915774731401547374306974483488107702662946436485609178464210743836098599299500774819517378919429928208373079104332519786691732813593773290448477759125278970355515657176514661880402797019936281090972292944861787553755283370601995378598005319987825288011670694610166493444474038603813650974679646891825453957715974499650152752200095700255230407406144013039717147285897202308172196289989399526028520168963318499935911416838485171248405613144946373135788403464285733990681952424790382661227215612921331367881496405240718310914077904898176042751130796785507741374258228857423622390116648096627312435035377167283546948896998706708915020157299407564612916372498808918548281749307791561942713743054642210031605547533849553990569503405172560285330866388889748902356362995931583844964839054349988881483271518801776834226326986686084516087536846390559785948828139302265499089394559359288626207729584763163032635902230441739067148672043071973820269715015239005992316677186495977905742858759128373108823540494877416867083657962640054283822587789417649470141751174262998339640333847078584210401277582291907293490285369446592242374893494139416760054112754252566554770632406943701500059256101268608362690153249306290902243281392632957058434006890408805193513746793519818818733642204990481729946207756671381958111810753091380749739504808527624850713841491234242696815861426465306715597598051403781513014218128502827901150608689565744431738196485627242680747137099024159248357237598179304954769355846062815351546328690460402834621224116752464098625099119648066806182327952449908656202061308565706515176405634060161497177395939816818245303046521418147340832234565560454274601741787195825993730077844894268589333706078955712977827072611946178928175654238998368132904251059505087822317045403116375437932681788879725737632680402473726568120758688704109198076727697313749462629061438018222269740821382690875369796704021883545240672182298727451325157576642763364631427252769596948773542645311448808936533456053957377461624282672165663712876372)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [143573987109859426783292477270082626106,763347065094763351913816451255259008395304591090656024,3260969004756771609,37635663806857926157083,20771713134083672740419935598289696,1393966071762383533127007692584784856621860,2228553225847157128276899799845,231612340889211071657107522516541197392010536006159192819396969376701852820298,25475914770253874358691797645828940,4697656361980558242276180109949633181872199860261433786421851705454299361216113620167205345444301678584669022,370281917236675045944190789607358473382248863412911665037691495276,1897368296564417099015828293477634984173121292008221030760405734002656401641022338,276489565526468874461226974432373547909,3763492480381300654496773186438,1388501613280131897320932553352704697344909,680645161547571172889382786810699802518421,41525516543454031741221571468863558953422530574655747078279141074633892770,25962752021863695313028309848728483,2535592584787088904004961870756,93180765929396965399372434329674339281044310205351,231612340633086641806166417133526190580825845560633799407276631297224010769329,83086567571724999937675814845981270963,20771713135295107641551540827726775,1128513115656149547521669260328633063972963357056574410,275160580959274943604685319674408870860,5397411963267177888925464735473459160024753101,169494825839859850747184156176257065939,231612340889211071657009430809938266555443711551986956457577400029520281084902,421294367250794282669137838688920636234243068008680842556890653690,15254934875887414471385401761704019956905550847]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3888818807928399699363828214782658268923954299769750799396383502798547108499788705159475773072221502725162550220591004630274272159763496403656573545585482562081874324599665250796380465305376263438460199033366813287198223791565146407322418781724654447295687100226398480831688662194446524358828435259237222762985892298745440424014788653854957312690375221153136781996625302203047368692560907097296429430962093587738786910805736426902028545564729298679078079853382235091019763174325660604510244703105702658942647148969577413830433467085476436481213187852943728173613864892501319399732494156753675019951610115761185990497236642380995780374920713656226402890411006514712750024071766269104896086474658286459081237696740630051527778897877383684983620521029109557258572664109691126793139047429929726014296916426617206505684069870076095872217450087866491176331735377707555592750687785685755257979154559889980202417127935818974485043789834531008394091682942260595216379456269640663524474732952843701910008389279260414675946229528371119524499311556661812555260075491348646696403944642443056723055982498351281435390545405006023383840846874482518719131485602170696008744003009616823004419069016113072105766018599818558213081114028134713946195817611509920746197831453174823807097820010113635401676570835329196201970966054212547996330072278920739603908096503599513497751527870271534434869110589746514358280473238657921568881959230040909337997578092894428839747975924887786430934212131486745874613391722176984757690460767164648957226288001354284045055202758082566677446635160874388203649319399760270995470611005236757521384313666576375779873228423561497524527372029206264653427781559413985936516425546757370971373793879089521877700539242322427979331669566402225817038046047931805776105768312023792971930411843518217121349998155832257946166813248273478135603656186925690620054133148017000006480300904874706787794498355614088887937042004667196186832633878119019696436974887474938893616480954294880932547778034382222411666770039567810493031785793252023321670162305163897943935270411253963782767713446768534325078310412639753858592575221715100486926306941518788940138616913961206111722171211370359383031238722615655479784299545483132191106707964320979948031485582290640734152087872994397053114884396021564833150489685222804038214413405180768935024202197041027508576741825115101846342764428571975598393062985713043829887721190094610306192152691721917865437346271445202235524247056153045702503930256591896352891379606685039993228805101828615708772774143065020779828090879622569524822487282112041574857776058862164853687389035191672247511040770305255025812079340658245203480527829205979810675576498651631520987205510073976257614771125173802990944380128751874536193669652625657348193137409052785372005868799239857473021570859902257143682558387859896907416051804765949949)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3451292826074526781696164640894602459967952051981817609397921733256246,673518786747669528066133613466004059048860462913037398,308313129117545159704912983,20771713129248412454085742837113949,2525686645587860679074663113859,28272990799936128976519807042670641991053751492299872646145068869150712977,3773395991840173693419877049591,308311358410295443220342049,27585225991437814779633172836820258,27585225991437814761618774327338275,170161873994446093104884662605880501544,5709671416650001093298491197036747552300442929,4100197659086643859704460748082,5174273840196303125204644886426800130582258997,11374605215989866659952534544913617235686860090,3451292826074526796670710773798956936372877112564345791166390664275346,35569538438201992586643,849421890522938946622771592945371024336286,3451292827480597582404171599434051811261573389681423697497951339947446,3333000207026234809,20771713126829232270789476226213349,421300393807925633993842263451936529431756847500700167753413174773,1043089250969562568263161855155291381395038977353527398745006120730981017400303782173929514495]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4175776431180762386261920393602144182545620454371660509725130088166290336102757143743170163836198646208174988967889169005636123054553589098775062204234827245504878191890306938640258581567352025243773295670703371211592736586896600848539649397318070393835985326203418663253638645836624192211603265961737099851261799102646950149947523591368910000144116173387870900516367285038625817070683292494754275425306850827859452003014904939579691897773351724814021058766203266812692502189797484588476667081209726527186008849371954568977243100993855916013504244015762090803710847173195565794044748765479642701232724285079538860519307732020204585244564605458477012886338070888866325140258429452314349491954118175634749822681089827193734107437314401177314990306973243609651370582513177615125054356812028780836571828566307844193175535793393803471906827546330789049393036892939163677367901146360688490976616850527723074895686744569595745609094213937574225764371476939806039715065241334274716506565107784066423027784835131287095178351685016363903319842762219425012203582413570444379209341474097231125900397677480546981031449013445702282305037736076504134839602677953720681091117622784475334744047561725166500832516509918088294868339816170159784056853934185215316728850817727152404528038999730575533884615582201198167832703662983537436140152021867300025222977292922106253524235932505277644271099455272688178865061201312109312850069438712594238134557989028214261880403631244859433744717212594271209881363224135960539054097701401860640467779067744928086438574449709239410724101228071807840454150641671729207726821023452111233682017987975675026169314846401250205422514737636706424144601402474298392614036091839973637162469744601612797799405920772622194788080262839918481444883489019619504698144611575444500841238862358673827956882863382698499111639595471616401412538220611903523693371981063761545178065355129416624957347619299250167511488921591374001776134447818374016757153786077010636115490017142446496105412294751665789689933446259373705197561068131835169432602604750939621604177128128992160202634169846943351470075428944721101372333591718247427479504808367089271418620233517499332155614693951094314235867862475831856482190309041097426558544016083748388168133379422999123071338619431408783505778731484798681043712965166928761441905773431454396967124744086282608209493791289000527992117131676903435069879098585726209662880225538212989385751985847389075613546697593776682690575408046113088132189970288095934937066829594266361945039613785126749847734215477830329463927140698871762344400282550856576036977079443697071606747050966941368100313520139577071015250475645055031913748271493152255095134884350095862664261364148496114281197906580611854531411024635666946411840778132519368145616821977598183830497965355197683918247321588862225254090978645878453386048830389058417951525660)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [4100212171066924124447533016587,4594197233455867431,309522645683371894986712673,218001829662727834747721229707197785749,667516031248460165039283364100076107028929202350597789,3451292826074526781696161607862582376579328306347124536215143352739618,2535609512847940792173610346277,250569863037253999955964889059222497062,3773381483992360453135567300391,3333061792829810472,37635699906023689299759,28272990799936128412753033697103858744096104702997105207885561724802803570,680645161547779190342035107826118416017271,1140485371247625733327720387861825975074837078425446297,376352563012112131873286425121265779927740394185897790435339241921975931611063,138859427558044234875429471089953741046230317672382,343795313861172479216528502518734544176083470701000607447862557549315060508616,149553322590653145495484061640981784527,2738454672705365968,3387244546008696476932430702545,83566295845201899735619208788485827174107678686955247676401622,33588908383938524353927742001915863,1897368296674845040563472977798936516555526627454722224230074464057417396369598463]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 25497608032559954885787137340452485839335248611729902992320696940478350638685832659405535028264640491573667981610534060167082396780007678538126691384570794010776365152301100895422020359866933084436564539675573955090948398790755568427557281053179640908293100183952763763170065120977366949265590859918312286767445081961909400469595425783231335834671895162114145862005764921594837487037096690318634362680955666556894618184758489077198622654556179795641205899868699507873112683796879562494870371945632076606749694001590903107775675772981845233872455265002551987977662699407050496382221843648242067512626027698608317528755733777162996053018557809131961540510679769670940140807421179723997881159373915285891320771540928766679647524634873550628051221454884595687552442091708841861854304826337568474371107911981287667651314106844267653577178488283923944107858545837842908642837242021481160141085594020087084530484657436492077498604728564648242109913875546764227955524214392080231388962026601596602854583070497034468905724840046202676114173348817351725124401614061799512874175019454837056807798920652866551499783079081303883164622137390978324582020605213918682281170291844614527983598271013067133851629137337946608011055094686240289957213391549001522492789491629066515993333853052782715432002552936478959692258441915690078148146612083836510187058383761074305641644932096412018197989083994146461433926976229546029807941343051388684432466610043071257488537695140399028166695094573094249954367205616925619285836787825037635058348388650014917846665925679970132245381928942010653847091588863157579066301052163913276336400901123529701657252774361469819986818459382428498365329057370596647003644856635653266828125127731216310181518514037148369181025601473561422512996719284032403385000182751559094461374956139234852433522643912397431798997472408592412546054366748172956900104738140789995407358993381618219098871553842357783981318995417113833565694339407188552682901808228256883550302390175050718685808481263151967750848524881228334617074260628278751000431056985118467993294077016265894176117301904071745818088376646756221992478695222189976191728229054561118371331471512226161482859697603378981865179745094999193072054659421331484368144477103926764704957090180074461694375135469582329082878663867830239135606725794847266554693203257150524063294851939661979762250158807926651128184959193511733011542639702402758292817498891817936170898358109773707706888349879200354545129621093629936957788245660592397569936504253164430734684880109158476402089111084484501807092560099892247065055433287527973022322680287631654803256575177101191895630903962973258129405909171959220122438108324384785502926155859681072242664020322881679774957937822347106293059555558918684642339416542647735736127598034066730960200974545083254323558986315604706848044378291096932449128019123839476641056163120)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3451292822257828175383427407863618586724580449873738567114965763336510,28272990832848027952940248455324723756924715262218285624097293618375174480,22717160465124172884609681695844689,28883300214535773545686455465158994,166173703189609294426126588039360653651,419648862546090080356396408476946439823952778182902606747769907545,3367337157157936372267916503386,3525801946881099906468215400795,25962752079892577412450061631662439,1043089252487487577573558835112505564723626899455254953223933730692516805854843368318102546859,4196471306273600119889211681436155563971300572140760545848862027756128338069210801300639747416806438681726951656579017215]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 6971511503509135055720377809655295078897952177315879416960922883998689649808190344038539439967333885549800513350867538832980683608284245634022766284026058135519610864652727037390507383415479254546823678855109192653722673423772939371130739858045330537619681219001467782251511949768444302829848645676445855150995659612079241259594925629879363487566782816139260622329134107746285723020448328665440034296838060375314814212475868543277848971772966528774538968393443708015063006386393279808740972534056457469522717608995575310473142487387184920532702463082269983375312709854773675337453464898085174997197461784516971235252386144087258117907530781984308990707140865796799087404110094016787301436544264455601550716180065546479511588047306189859530729629994866787285672820469434856541583764365602271717225102559021313139853344148233333657799036003625800389083767195563264976422048708426785132037597679473036909990058863939650085072209885466435179271721494515595989237353888939212099528617465455019743094222569582812543295397123710592825257048363591409768045453933683962200631976302153609649406063297906298552105740990650473038135807349356537183552384430882133457180685819921411649104957425235910817672681213819034590665873061176208248542170126295169142101577992192223790031345044055627059838301905775382692388439040804349862943901528883840993168440938402389140285544993526477438342201270379973051714261538141048639642651589437608633439836353176951450897444886535345041763535855758746155605937763751826885488002203242511472585033868214833570715739151353214783270221657297368017960459170958363063939094486947997185168079017413025614688191108674915178470840971264663721001442904255914272362007501037398817058605829854227281006367903628481610918155578917448463020427045890751070383480539713209283881474375421441669162024844465908591460956924312674916246021127043335432239148747543438025875253739411178412553216077001180372958382885379375245625621517041640859243242163843528053401249125156304311052084155542821051687979898662054267593096985935092142738275438622233052601056390022260741423156144498726651367116685354619848659029952277358079568186245044693948804078366354018993628699930444946070851678312113940884004602493026061596857674736665529179094263600554244455125031804631215227097884769462700413351639313255264201193380378610294229972159094091440935921448208712624670420489339001721359904846653850153913833896463966221516888606335607516428441689932048586447514846979997906545251841377714381302598689273575747001662903143503889103654447699537474209289278062559317970487279334684323354864120115574677078722808789150351508221735447984374313831316690446117762471610346476671141329907337572371960315962399997248180440926676417363081181733172307582209879604440995919479005169495062561605185979839445470486)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3763488852275532122107911186976,309521760077484973330573910,421300393342020040937460563450084673377381465826008665084737989435,6179695559655398860891518752921938170712938318950887435077,295012141214655439283825478,26713858069393739000649,696981374021653712680776631060791145671499,419648862546281642299004644589558145185474139293224468222738803541,2254113484646190218856530814700524784462681,2047282292328552606456527005912323101600611,1694929325205031355774613277988947465726139189949511690763072183207345071647224482501814659955,1072655101268941443005573813787960853539700,308309292032646025866488694,343797080735246571212754625324793256276201927324620321846893831079837840321419,3621195402294602636,4100212171066924089263160929166,13884962896809627065282011865793806261426426223877437847599237596760161650435794031223811349261311]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4461271936148152776778287976598957244359449984931212118995189944761638441323320563504838598248227001279560495029599093122014229143164689578367504300777349610676975907499892510033399903132947062793019584755680555792132531742788577818004326962922081101231181336194979314498384021447091060359463380592549290596480861814873150830265394955452889672536528453001210522963961995485142239417409041846781782418411379954907914447414171387234339905054282879525605428241622435246455922958138868583070346781280462644455586424800468868715128772676977976465495528812871129828188500827769450108985155787075530727449254627771093070290661425307530424646509373250411015824475131771747941361191630853558281992680260529399426022176470943064156666190675554042261251577707940591438499433939971168751786536644323105939135011992768835583391808799365476426997026261578150840140713069977385412076418371313246101067046208726031455675353860097575710952490017497362899346853337093899732748408688568984611471161890083104861648725687737892699739359985227653562161064223830341813027756081068025418105669979783745568274240720300666870716835502544592684036451044975687554998735100661636972002516329915538013358180801472170009320531389804698500046952527706889823855416068152993520724409556142102941462098828815566065958746639228858150596631649372673964005596272581533248769743815160800672569091417291358366930507302913301260509548270416975750682244434976744650912753548738280225608242240294557526290968356006912392124124204085843578988006614065010287555771426323010132946465173395475703873989239019475927508245607533282330106532528318696586074099100311061132870236672069559520843020133476794421423349647010107713080467360543943876315137041144929480293002711867202098585274218487488550856606284359104380114348506664173317518516131689194812295827502559121741120983740451724679511300692014683582894948637544418510979770918960662780505380567780621199136803360690279910084532878580423378437863771241762984604609054234848792328445937595043958372570417512612196598173717818466542037956614170837596943693225322524500898950511402819112623355765874738527110055165972163690653753637948851420930658490640469410088715859981838258621098908480921092201778843133555715755851208694381572190967281036484593198242911749688306621627597058468821629513813102614114166202234350419765773382275793805452063298759946730150800100623516438486173636313548953361010449005716040157589544777796909215494081786501426554812143983675374735665256231971475679665371484916818606068168111696068029668891849410218051813188721892013691765677991740479988545260484383775999328067528598567876624463674220502280964414807849127906445122954653622735640557167993653432886798900823286559751348394062416439135699436642006242639533752701881845596501559626664384852)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [327668424518670,261151591571659518334741529,29856974738309073029393002677152822,538787542871181,20690543876752105810274801710050509,36602664210315654474970,281711595204945775912856797,3050424501049752422387882274014,299847991454552811915324639,3763492480381300654490599140587,696981374021653712680776576962610640596255,419651474041354784540970067598081097901868370279013296786614365484,34831632655246777527598,30506724902715332374911129287929142,332092512808247,419648862644433220412501203241013281340614537009649269973568826704,419648862546281666049476725105860499025963788545289533703651437996,376352673440019119904038966444598831897329123759473527783404567487845474348543]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 130881318905365049804258854387400715675076022741973265707465048419894322825587373810631505364590450067534653431804472634531980478079830675834512885575291166615068889978491779640195982779927388693099025608628064062826982040517579630135842112166594452819102087408960308998188205503815204563239602431031229964672306408478053873105453287768950663193772989828209532784252760256151043740406648298450489773617168342034424377467848645825437761404158169233637849853134037763484729123477850711220519980933783425182789421006972368034744185794068286949578896726389413892187903283549100762556205170089278450778138787129425139681578580807277143345145150290647478791976551229160387326256337908633926800736252520165174102445597994373142298561813687710117852279441923761343526847123614257276598586892343746455765741337332412753869045320358939666919841920148151420338913875286814463874052401560495781646830052181888657981665477332717386963017311687097671044955960515749576178508741438155388322021523156221657678287440744312159755240126822482985850273223275380087871728101505179337627700437075557835918090761741667576159230026025464894718430320863873854318189597226172774096026354053939538721034795797937292760560634417695814885800253353835771732056423428569042069820187208063424279978949596694300704981759213326782860428436983442192848903432732477220352913784536826926021801423687097241495581778446877470863025884943409727663685003890750498007999820516376358716651954363412156051536825778244432762045710283225174836416269982160822745556903960706795318083827922490484937095511637974780193542009655074948456176373012718672496769559906450730640719349974644877066546327231230422988541148640810501472325579478023139926167630836509164473628102222096223577318029566896363522433956963066169281858618966263820198587849812648449408246229862947342935898475215045237131875481157963454366158699932324549080563860662056618321145625284110731751807800192682585791742270382358065542693477281014256727109238123559635591544044001433297299272863766209093897670955478676422811757028177990053862899643134037328852810966327358635721428194868074501615444549475878372809568917035253699588538443766314585556013523185640378989676004195587491746184503964277811531246829568797108775743931990777151507807906434351138535818212901911929482507292004301665985712629617984025548238748009763036569640616541876434865022906058149165012515197393544852537427992021535200843253487222156204450686648483183671098781733431609400428818354563647618545444538258883092711805973428009892618073748958161716375275946725628896717779594289412433064996347112342915786547625514086520795716575307970629986288950989190969870112904444775303419326504010884070192835158782729814535304876138531715644251817106290008447926406035963642875034937733218783210369341434852258148778088106091895953004598904088598357461705550568134377500751962109)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [272040188702045547884981763,696978715159776243314141106262990519938564,51226667791294145788452715402944101801084223812220067494080100,3723878398533872701730648796774,25476598182064331606637404920655463,35569466310229545758312,696981373615767782922593417164850371112555,3119749143249679667988829711980,35434114669,19797870205722820133627166364708463,464029343231600,3909335605877943923,3909313611885719158,3909388382434504313,3909388385120890492,481642735677053,4017487970317315711,2720464469087760002,543190959206020,3909335605876371079,3549129003306856073,30108635455094245338763,30108635386924524416654,309521022117658833593446031,538793987550864,4197618765568028307,4197618765567110806,3332927621004275351,3333035391398325913,3909388382436077211,3909388378676407965,261158675986180504375537310,2436561007091605847881825431199,309521317409705596817256096,538793986895522,4269685152475917989,538792913153703,4269863279803903657,4269929250501570219,4269685155698978478,4197601170159840945,19797929617176841428231210399313588,4197618762345885367,253900693057180352771141304,26861179837974454251195,26861179837989486833342,340889142701759,166173459523378544448469696753676824256,297428516934245598341312193,3188794843964255939,3404994014356582086,4629973125887438537,3404994014357368524,4629964329794416335,4629973128034922193,2900529283439931092,2900529283439537879,4630107279459364568,2900458905031945947,3332927624225500893,3332804475701964510,3404862067592539872,3188689285478362850,3404862069740023525,3333066162691518183,2416674169685748197033971166954,3333066177724296940,3333066162690600686,3332927624226418417,26612115992504192394536138495110899,4629977526081433334,4629977527156748025,4629977527157010171,4629977526083006206,4629977526082481921,4629977527155175172,4629977527156223751,4629977523933949705,4629977523934998283,543192569818892,543192570933005,543220756852494,222465965343991384744144655,261155133526670053709983504,295005647204031185825705745,295005647204097173703241490,27747218096864454389523,295005056800169633320152852,37783111678449780797205,309521317409705588227321622,229723652944902799149248279,20771604159083880686265386021039898,309517479982482315373719323,309521907705524752689803036,309521907705524744099868445,309517775202462693835419422,309517775202445088764473119,309517775130387494726545184,37783219778036588031777,309521317301597208548683554,309521907741557939702279971,309521907741557948292214564,309513052187373504032681765,309513052259448690256654118,309513052259448694551621415,309513052259431098070609704,309512757039468324679855913,3404994008987873068,4269898481625083693,3404994011135356719,3404994011135881009,3405128185109557042,3404835679313473333,27893656907024627019575,265987294922175630145367864,265991427100947726281355065,212794558642941571084332858,265991427100947728428838715,251482546378114711788465980,34831632582670418063165,30108635455098540699455,267204780931709796950388546,267204780931648221076172613,552017923551046,552013628583751,552013628649288,552017923616585,285334240503034159461445450,4269929250501963595,4269929247278509901,4269929250499735375,4269929247280344913,516831403192146,4305958048057798484,295012584026615990945001301,4269658764196851544,4630221644776746841,4269863279804297051,4269685155697143645,4269863276582678367,4269863279802068833,4269863276580843363,4269911669321379684,286545526587043738820194152,4269924866682531689,4269775323435249514,286549955228785302861950829,286549955228758911361658736,4269801711714316145,4305962459794517874,3188794838594629493,2540322667446677366,3188794843963338616,2179001769039697793960267755387,2468265085219909501,3765255598414245760,3765220414042156930,2900529273775861636,3765255604856696711,2139341748600321390945778544523,3693261764239568781,2900458905031683984,24794892168196845514643,24794892297939217592213,24794892297952102494103,24795396701117885362073,24795396701117885099931,24795396701105000198045,223678138114639618760290208,223678138114762767283826595,223678138114762767284744102,281713661005989281802792873,280502669871779273676959658,309520136601859309996355499,251482546053851139497537452,251482546378114710714724269,280502669871783671723470766,2540322671742037935,3693261792425684912,3693261792426209201,3693261768534929331,30107626648762680127413,30107626648766975487927,3981522957050458040,2540126954376933307,30107626648766975094717,223678138114762764062601152,26861179736819384496067,280502669871783687829598148,280501489100014571170836421,297427631382417280946876358,297428516934219210062245831,297428516826132819005353928,481642737184713,3981663689977638859,3981663682459217869,3981663689975410639,3945494157615574993,4017692479480082387,4017692487533473749,4017692487533146071,285334240503047360043429848,227304030166014491901702105,281713661005971689616748508,4143749286165000158,4143764709392560095,4215875087505731552,34386910944130993795044,4143764709393018853,214005550966207418919858152,214005550966101865803591659,33945342142012089970669,3134881389465743343,230931693140413786476228594,230931693140550125918072821,3711348761387053046,288967807336567059718844407,4215751927169658872,269622632606906276981485563,269622632606972250363506686,307100071101135224488833023]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 65622330948826313861136993787350116826979511543345980063456529959732825032224414168860822259084611461442336281279885563702080089870951339746397495944522481478265252101727560746208909554301082562703067243500739700764318895459133811611453403203396731309846395231582179996916139222489366467093935360818699048905563700358508565855061726851743693048613324512836491399085519545819653728927287724874039466729206938565432567539275135006441029102765627592639078397814528713616837737395283046293117770644679920128275504343359500729387664586874820484188495706733972967724791836280388114803089957026489478872169217591830169333926161019022457590365907272724661071075553984880536391150134570053341985273159646428117044414018681142298819664926817013144975702024554075078894186926508442031251758426186743203259340427760756089836480332292883145476310042438207282058134897472482079748528755410536315827727804840888958622927238460893046404701757242584313936425965830241467696117375749066793628601582184641074693431201668022808031154672914841556303821068974284533564652050151343242127683788194826986981791514906441682173978821852948289584782422571975359261540067362044310919120361987159423221017092929926996039709731008615634846008547845189805970518733693897025131938814918121760278976259447052377414437562477776256854290754825804140838483685448610667939441091453114714734059020044568940102056763740147368434279977599324608060284609061637292225537378547720534007521125562912850601146954777345235644775383955935651259385391365265577720167912840612366557780697645599743967403985102111450478178624807747921408131069708952253970860543722192247970113138334290704712113190824184851514841921638725470626458540603720623396551274978940069324917609327274273603470959554300761666280621535863107626959847479578388559454290066558373842997601950889669001818969243625556530518285938465611358489517577034478203175182139505384108703716796574423384797659670203356629253199546865101915537265859474625882379012766559256080040172303636162083392917987712237809114407860501445284024366501700593651505110363327904367956898136439399561008726723072153625753028123066483102312488768607479854848823061112329359817460867824967565125080825182616202454005387474370325658396310914767122067192923169036926017130666091718659779425260417856971113560276537036230149611012196520496224421408381763931533355375368601430909981718786605175728824542981964130462306004437084314381568677251868943452172167426630670678013114684248941301034786825479004470620778007667024913557281723869278983392067523255868601841124430725680142767604326178469726344859653708141821238915912451413716691332295137971902284600248094172124499772277406504099632563796631990928875884544882624844561307318192549479911425674804430493146847615101744220855500780034063952529039485430804920154069290536258369357035352134716123042887283450197457889030077005555795768081803444430463936502825863578261159612635152685962470923110914405330560474655158181310762970566888343505122378645750036897859400543217957981836441238244203310754440911941050544142054111255485522507599885435948518502869208945539905389161226879075959678414358066262180067820983300853622529145413417478509302882828261052073426028502240119774936486096480142935092000766095955760685342035613358709511273081767337771242617000112635410291574584825294137540465868013131648380341045119527624647272693962343097019988698134475214749345975474275624288266044460582156876273806958558406256610693344219899400290256384200326180478758873920882515912506285228748266804617881138182907003634445458913994276135447853521474664326118325926184125750653130642571304476411264173040995930109)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [269622632606972247679152129,309520136673969689182351362,309520136673916904034283523,3134819809297477637,2416686261009979831313793167367,23761586234516103376904,228505427822304281140047885,228496573277049315358846994,194651372802356177241944087,228505427714204695943622684,22286062947366245019680,19797870205722967851824703669186594,262354761052225875018035239,262351219097215336421568556,3981632903649833006,4629973128036495409,4630239236962791474,3981454775249940531,538793985323060,262354761052225875019608121,262354761052221473750298686,262354760872077488655478851,538792911581253,4414040056906133574,4413934498418929735,327661982068809,340888605831242,3981659301863239755,3981632903652061261,3981632896133640271,4017696910007611472,4017696907860127825,4017696894975225938,3909584125302157395,3909584115639267412,3909388385120432215,464035518754904,3981659314748141657,4629946733313405020,4629973121592471646,4629977519638982753,4629964329795465316,4629964325499449447,4629973125888487530,4629973128035971179,3909335602118275181,3909388385118859376,4630177648204591217,3765255604858531956,3765464512067809398,3765460114021298296,3765460118317052026,3765460114019463292,32173914188804359434367,4197726519855427713,4197862859297271939,4269924863460913284,4197862857149395078,4197862859296878728,4197862853927252106,4197726517707550860,4197726519855034510,4197832090420261007,4197832096861139088,4197832094176784529,4197862857148477587,4197862859295961237,4197726517706633367,4197726519854117017,4630212839019917466,4269924875272466587,4305953663701495964,4450068862515032221,543207871754398,543207871951007,4450033669553008800,543220755542177,4630243625345495202,543220756656291,194651372189866627919556776,3981536154948087977,310712679712929322119508142,310712679784986916157436083,269622631183768794732409015,28188912916191249412285,3909531332636324030,4630177654647828671,3909531339078774976,3332995813542211777,3333017807532863682,3441165780369027267,3333066177723904197,3333035376365023431,3333035391398719689,3333035376365940939,3405128181887938764,4630107283754332365,265991427100934532141822158,265991426992848141084930255,285334240503047353600979152,285334240394947768404553937,3333017803774767314,2900529273776124115,2900529283439800532,3333052994590617813,2900379739120742616,2900529272702120155,2900458903957942494,194651372802360575288455395,3441156977833554148,3441139385647509733,3044734649991180518,3296967015181070568,3296967002833039594,2468265085220172011,2468130931916419310,3333066177722986736,3909456565845635313,3693384928871067891,393660597940468,3224940212033040629,402469310050550,3333057393710477559,402469307429112,309520136673969680592417017,309519841453954130643529978,508035310170363,3765460118314430717,302267467199971058545209598,37783183744840985620735,3188911412866330880,2972668238117613825,3044796222642991362,3044796200899719427,2972668251002777861,3044796222643253510,3044796222644826375,2972595670350180617,4215745300034662667,2337513710559445538330243379469,288967807336567059718385934,3333066159469375760,3333035373143798033,252695900208876776013213972,252695900208841591641125143,3044734633616617753,3188920201175380251,3044734620731453725,3188920201173807391,3188920201174724897,3188920188288905507,3188920182920196389,3188920188289823015,3765464516362776873,3765464505623523627,3765464516363563309,3765464512065974575,3765319387536961840,4197814496086470961,3765464516360941875,4269872090124398900,4017688111767105845,4305962468384452918,4017666091201016120,4017688109082423609,4017648513778921786,4017666099254079804,4017666099254407486,4450082058265375039,3188858635233538368,144901349133823219849134191889670353220,3188933395314913606,3188933395314258248,3441156982128521545,3188933377059729738,3188933382428438860,3188933382429356366,3441165778221543759,3441152570391802193,3729418120178446675,4161781306925265236,4161763684406014294,35274102256442300445015,3441134978205757785,4305931677227495770,4450082049675440475,4305949251964776797,4305958076243980638,4305958076243521887,4305826106662465888,3729365358919299425,4305896488559980898,4305896475406643556,4305949273708048741,1584734937823747352389596229993,2436561007091750084027724607853,33945288105411482235247,34979170574622059409777,2436527152446596538720227438963,297427630913880183925649781,288960574339203587943444857,1862017788374426322114429464956,2139411874859382312565744087422,2535586537648440792181857595777,2188929472002606168336065114499,227302258882196275537260934,279293744088092273029689736,34388009956585591943562,20284826289905448847676945359843724,222468621639056402794033551,227299897410698060177748371,227304324917506126621847958,261153657138559822728278426,2416720103701300881718806065565,309521022027578026697699743,295011993460532464421450145,297429992673582371053253028,178940503226575527728787880,215210638998255837792580012,222468621639056406016045487,2139341748600753815682359767475,261155132806010540784628151,261148049256180663871877563,280502668286327467560153535,23761730499256014090688,166828499292906827820227497280958902721,261150115507762287208280514,24352170440183073255876,17931472532025100451799034669969866,2060181287704068120257170518476,155969288980203687767847375,295012731600467404611924433,2416724939404651450613618487763,227305210361248067991777750,14929438187508089520926071361909209,33945288105393228624347,2179035627817570763241108287966,2535596211121753634608466637281,1393962747637560196879402538445858148463076,646567599135589222680859435322190089578541415010021863,19960307770096206695849335431410153,5811884623608244647299044995026758371972046949107993522667,6057083910877894653136632674686865858945947980350047793646,28041321078955369509362,162183503628755323419111549355014140408,287757109908769475543446011,20771623968550035493797628031807997,2535598631334360073257549312511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 378490328201012475823252328687692845711759939075729200183636201887948095951139056836126010763203738168952471715175437793423053742564700288683836662618261567880846796443666309840281887001293920068857418731097159436084100343437206498403879406135558484017506337039525807038839555441349782464913032626156379276440103339898863785622270248508403256824401603946830655504013596657462513328701373643724386249445028461608848267049998645584235862121809350653025127051439509242915070102945301160120272799045734718728783622718891659634352296105755152952672054891944464119464506972740840800724282218839973697865455337334979828462411012177822163130555747066192246326348135076337512342113761969978043303063079029577725237742597195419511250193541241836994632117486048963891591997556279069168828162561534774833346282569099253099821927179231391925422544844036715867386303894209898556954063008245065292751568844320499974856394343616895389062580146076101594891098364601136658634190772452314275490649255530534535071348816588446579764341060294191921056054801462078704730576317052382117790644252633078774571502241648616967396908187735291596872854300908712897356552638614638632919891352608259621416990228247213254344699348925156780420181842204722639621346776048234650150295906206658829319894643388315340106322053178324827965983700366439645772535074194508224361545352756148904948719951609025476522340689818385312237145331400300853295058731735607991628056834102913185865456340520195622850771234978576504542973835656098197020921187427554131858213602571270415808048335816344808436999770255529835641194017097157258039988699869571590096442677762543003743459837228201008910791679793877163614805429634372847285768804994380474467698003978446567145051260222117741390649161835000329400076416743927952301864062095237310147853529378383181131973820024829304139637239117016506070332095756395734498351873301517113965212241332545832400563996306011055233336113384108913210389206536964886466343631651951379065698010720306127829311306783894078004401199726662523071171805355910422567186096660908183622689511006362781612246921965051989102358280366379990665008348230215574233168347226341711627974079193756651113282043252619673037419889606055309023643662446783326334691742159246646623613346443641920081295365379834777470999966643972338813425691677712208267759617921544393032422142658972325117008003683520612503495913848211384849395199180019056861340253191785842730342969749204974713633409086787037343384459150853878371256629559652141295255079116470712081766798272915062459226280365927094448317555523715004793532247369327819979739410514782235422785642330280984412080274138158527917863868780677650985572214118073652790838324084016246968924103604573477080527595803068317633270419351363018335516274206888245016157809113235583710746058516383499171547949302015038187705573399866469692478205866173819757256759771260759055897880077404261308913342341832526150841964519331027983212091250489614456448431466867595404301112283716767264488945751932785308703541610738616955774863022195274659674975570760012317583546602592914566522143338437913639340799367155553149293113968128347333144833755980654202478195412642081366630697307492971817018862756348022122781535940162094177875397802222682406835485399870926811198827017440592381666024910981854464075132024193920083947194325223476317652638775033994064440494119083242239300557229433644661053154259378907700978043960104513190723045602087905596085295569334106825781846809265205171581926759988251999476537370285312389867365003263354820199022663577761584201759452295694899398443982724742994590882869512795161527524209249153448544174333131515508354671966291295312305594158683118405085640223006758454093318832689930435559251207357740402332628170132373303205776)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2535603468218824695829374120448,20771663611648611601989458031817218,261146573588835516111663623,20771623995127216659456479262945805,1393954106114065040293544507804626042171921,124239058494181967479366782519505194265149151261204,170161143768267149908631502665356947992,2367204931050850553443844567577,35273904049691459269146,20771544684763355480449786313716258,151276838773832223264169989148585693964525464334884,3451284598551642012118139997191812364535500091902487032229564747723302,2535603468218752640433017270823,34536322565486465266217,34536232504485276037675,297429992673586770173768238,34977260795473318556208,10571228424747192403343619699141473499823616562,4522067079435596339,34684058707055683252791,2535552680641041085551484875323,2179035627816958242905461043775,2535552680641041085551486448195,309520136169463166354862660,2139382852079341359376980783687,1214212565989171578701220236793348524651081,265991427100947724402307658,2535567196014765604528758207054,4449939106989617743,298632867258570470497595986,170160981439526634759410255400004006486,20771623995146403237001125813039705,20771663582629964478425108410544731,309521021757291681923478108,2535603467923100116571523134047,35124870803259837330019,2198842661361722366229431202407,20771604179638571621174652308566634,81484425958058340947725492758567557959920558682732,309517479477901026290971249,309521907543375366842167922,309517479982480116350464627,11419310151569971976482688010827401681598788214,35273453658931121894008,2535588959633141468272687067773,309516888839801699788665472,421292557091281991015864205991497822647677362177031973390527345283,24351954225629182440068,20365975776477002337445484609942151,261155133094205713235587722,43390417053244224192095256816093372096980574835528373283435149,33945288105411483808399,332092513104528,680641837504115213948245969921349211796121,287123064924724094276169424281807762076,233958488471912458624851263858265830047,29856974723800044570442618959868576,281706577618392367849550497,85080734083956028188793194526219580067,19148654818123022965204587353256615,28558900509164714169729300489089704,16877005108871725987103547402498729,2416744296533735573023362298539,3723878399419406515654096597676,2297877871589615669211180839597,28558900509164714133691718383448750,3367337155829680722554127004335,17850550866327872476093108213134002,1393940811561922637386066330777558029447862,2060125674460034647933258838716,44195823188658990586163833327717421381194009192896672911995742,2060145021258005555851467174751,36454964027177931060067,5709671415985387184570361218836958254500557668,1897336630689340682989092017117989003013598929150527149197811170368227983447700432,44195823281455210483680519151150275512144646824465588292563926,118873793106330648734072024422514619617757597200053146161411424455959405041803796329280502,6277724386976636117598890193088119042372632897412401738751]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 5776758831375898712815113099571803140877764695478952514675388294716878994541666256135339581368366734810260041020779010337469084687973954381473954902501562560391933914936909419125830830750278549060240647903011263494571709667097850695792019750673497126645348550795981224999283461030129383768469129947440652420599664939544677816570021347335732148307871607598561725754560292164513898103833101376124915414328255358347771281609559563707763063619615062561130970004991387370835094223973464503922034073854622560986523034756322568342401466371832700273091401072330705386806473401888520709318132904556058353932455071360402386423085681639314910579685075799289047908345713240954349226193763552190241650544472234719580069716362392982304715863968219874562719254875069585235552113839342722450261389161346154158003423655680296119097114762385524190135689507396065468708691583317320514866146065736738860302204336061128414741206374310913954250053079832790274407536125504721110793584929244793669740605632699042575468869768110679437526542953707744334850487628404312073909506715730780081452630064182521037014330731072830051294860013625796833107844610837035704668169885842744021717755459884000467693551885476199277512026921568358809693889033172108892086797506661065888262754289659175859753233812887450095065534963427837889055113825001905853326737489238969007009272567666125151346026955590383199685575743854253879142675334710464677888635315737106683879582920149123170241077458108679699902531717219529563176967478219359933956494384580943386447262740890828329026331788761603458383731053260510002007467090501893171575851135251596544813807625524368410126621686400204261485889198289090055264916480929913356544185949523311173181904070783552314673444067910661903714747758085212089969343529554278818745448332033118120669493694427404055981185412309031434862399520037428569178849585027964133046740281437135761653608243230424328107779257142789414004677342264483221195667744465082766343168402919251617878527520501513719637879625211257333032617053218768969045327601623864426488587758597237261907143892196721437289776564386453574867310112594026817947927802899293960228583013441770586893881607789831351348191701869557282739355281058250560268067041468066051623212143195721635734861006662123110682668477289027564799511030887241525168325616274156276935521780448763290050553431289978434183857448534178011634094950229454004193290927729921745577853866998288125005487509622678275054303074739571532514397920139629579746521660742411020873988850654895651656311539427774622159958926436174519932955294363606551149981008954457506931428904077167830028094747546478429164514063861691973283209437836777860391614125716303264435005410630157670639229010072721954306433927093638951257081538672158175808145287498611811504182169156971382072724428883206452270007341740707487311167476161957371228908741442297126417183268701698956566387718868905850430843672122911405879924825790414302190121744726411986956223587016747943794168442065778283043332733245408041650292219806007195754854896218197062542700076405392198782890599417039786754046)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [766323777662349509022188151624091960906973532580754433,227305210901715202279617565,15542981678607078416725902154520734446073984091264979302401891309886723221751664850065,3783433712218764044866278077586,28558900489821163078004112812979361,5709671415985387214280922161235669910001890495,25714098593342864796151316222434729042544112653771220433122569,28558900489821163078004112812979476,227302996751809671010333974,48600103715090723355381135017841372758095558489478,8631781203356565153937626084782490309680453157890682303886,309517479045548845933933968,421287335915909808588854786220149999753107112686852586446720120218,2535530924107241687664913036730,48600103742317965980597120275746685026816058340859,51627494972200655359440175755572110566747260849236162087630335]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1007741542874139488884279201310531154244013389725940068221518716781622004809795839482787974992449989398807306580891420109094223847144836975732500687904556996305841299077470510545205624348467581028776811470331291603507732695425835893082365543235078360866212330898992960572316948424615595585310446371536764194139547625699115028286273350537985622101121789842975379742985189794675654922011161575141237039644959903270792234977454159779965505437315688895970590579388869364115961857154558847367099382991545211403445249004687986040702976745578856688755444977514340066511408006884677801940973366370701531320861759058832190213900743101199214850258457903435615781408705297536220345920960203883027003508078315777814420848599498762614161020638233760660879816584405299126617063636236351679939004155472621406031088255733179775215658294592663406759088207335473468809872381732362577732783160555837645331231906019396982821655761279683892413500472870091420501959962262977256724287863652715629814027529046743712777409575369288639368437261922109557542199906999046743045961146099145366499050145308012869504595691526450248355625599329350516117196705116368108777772189297196283484394811313450660845998601007424714992144955308237266282996751451259070806288464826893359758426441004833284632348949509287350034143029729273270911322046586588186667451837169272894437456170244164379068174825939875717325174771580499031321565217047336268125254401797724255584115113047455771362981775132003858789173168320776191119129200781178717582980920109495300070150999572648098065744150711512415854722170510668805491497756736056914985358617363368740041309768847388146914324511919008864379314815373685936994541203638158512931451705015342085868054424075020227655322450311857043738486750864683611410524834984626708543890807761884745931029529544098887290354119005040676246175600493191339657675603382108452991618610308683875243680316846867700322742241031152087381420079200261242021478655916044493800215529919000766679201424747443859146601761349036702473067358824405820040967186893861354833245962369069417805643566523643856646835461511815250463907838959141137657098576328328812423166491358675403063174997672106713617100867037414529870788044904587742758728708525334465087734482273967887975923130125178883386559544311405494527572874714794726855885495455424334900414370780033812691068866113943353527612458025966742216009137848746774669804388468182913735121920697548192092898659745649625030126401480190071237718539975292203218613419842545703287605521770216441781211815723374855770053367048261042927684448689533097549644157967959458748039692268893720739954803945768119135636995454665384843792190040392201035960384411956940148113229397798513199738062067052204368065509812094162882675291643756021890439489711099587212371940447191094782009160826703165338129634319320609459513503862968320244740016094772)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1393954103679779698685740238782634281809413,10304702164991478653268008168601159,12008493896337467128834206813795915,1393962748367885433997987246779476648932941,5174273838200594892342533331866783335213282894,3783299521305050677263134078546,562761441630746393949562166568692317668414075964274273,309521022117588448206272100,295012730825764712262678117,20771663611646397596335467165922923,15543204033792645131185799019680184986982729835814094110038243005385665672546225796731,253228318989209752806616308317693294209,562767287681946225236836064603650919628157019238315656,30992789678531565876379088396990089,11414543468700810094379984910050430521722545558337567593435926520777968405792133461665,85080571874225820227346549785687111336,2436553755900015486608018257577,122302606976210525231227183333777127091,215211524946524076824606389,3763492480381300654490599143095,227304324917462142935250617,4305947072536491706,189990833758070570622584599591505682940489497361924274185239256241077823224885612202538685,20771663611646398244932978344474321,25111251528671922230607641649898798855165351790582978950313761,2535586537500866839592181184290,2416686253778423729694073829156,5709649634590590866137211279969311724025722661,30936401939110761979447254234635513289308337643045602978281354,93547078084425386124579238983620977641053162780561,4209121874843481996410426242962,85080896402660028639841881043818788757,2210946020647235161640240699473744046456042098248179902923002509637593,28883300220580992939569960044345306,4477402093662465762043288768108179711277733542189163846495439082090046573911920156658159020996175065292257279]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 23267934726278385680433306285602843147276003544439429923250256984655548146261812724229383012450921468881707330498842570923413714994976280944201099853145259384371348491593735094821042552688370242416581859173359845512779053474093158904865157202804397376276257359001444805847999204942862753839006100411911094187267554005192037924022961577733948708592714373373299955884771982848113483729899662649115671217392661010800465871598076202004242275170310278358648764675676232139244442013994410756731427485872673858584105881127286786034582551561387724647423976084016190721060964394943589325941367436369514409356329485375431321207604252565379311322347717578256858894597869140879475004265053776759640591935964388038870133334301553796505712280801742783788791522051749917616616421204086918486215938994311679718876904254547719717593840141191163882998610415074255165533336095599615822332046921734139409760491971618469326229000732623256313730409729960891025402540996983841260457671385221283079942583898904671396621299648247958135309343806623513231948958066280825625815805365246436367889526919470131210248905653281208627908883534319795594908737786055029669182704529675448501392453004017372949157962780546987568376796172089575526273609637442613095819142121116565967370988627100950248239977516540859016182135059065556514117423650349749056520786613819675532879634101346948716037419175474173028612297841339156483833602393309407697792029116756892346465955866179098582459452610408123426924219499728975614611004226981578947546922626843725120452387792149102188910343793214447690288783165197620947099670351478337128369327013396201209325934162619228977269710179397715953987115832612839916145023164454030409629873258964686172921694810680501218028647853453231937508608465033201379635119892810040102827265772067964270476100691427737186931343828492160730696346673328585499342651910558496723949647008042488122177891350627274135937532823188550176429823855536417608024269622344156935707421587410400018203447745534972181295694571461614178810775985212451693755267220155349075062940831845973707780018151340025166358543357285065199625748159771164824482809397646056211587301511103324652802386831268378654720507289462532067949026030443544117475765388447759355395732907801914852785273113279110875422339916843191563521445712975784380481586111680530465254287183617348283169263443254291329352130068292262212490101044929201676764590457521023121223960269200338581156256047316367468392294241554757290754629085691836110039511545577260450846526823198731478285244858533581579382159988581108445476474856015513722904867405557267051016367338826594371185706777304579715615343036086829324866970453197184478602481017917771431521496644819992805120187326708176075678105086466470163816804478328888289526836763886933930833701410246303511206250722962528781998164037927835923171167640086818661565121948992057172880259856684100343035838854701536779692)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3733781910583041515824864049162,1366659066207492733503746379583384257017892,114633652285,113022580800,102822033473,2844587125199175264483957068133190755930012726840898730331,696978715159895100069745281147934830770524,2476175091301586310109243390301,309521907561303985727093086,288967364398536516628855135,10571250204812923044729704138868933948190636387,2060145019929479540642561931620,20365975771641299059039754670258550,2535598632218290407782499498360,3397062224620361103849827088761,297427631166138928536861050,1143478891931747131265361611793079270862201455909026174,4149692291362706362119788444064,51427436691715304627197165242538556957178352583228510752750053,20771049445882908250351186981173737,766339485191925171820467579326458825529148922762246641,16794954336671349296770753923660279,2535562346734827625166914173434,99064265212,3496097430124626995241842915837,37782823236946188089855]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 140398489624571679991827802151302659292925681100976116408839356379266604543907587015819930402238786471107315737575601771814320287873899673412833862470243071987547425242986081828609471429245736060129112720501610810999243542203575472382923481567203819932162864698377081574652028906602318333937806443850881428978395083275758037965752538130468642490202726316806107397750473662897554986212014522046205877364786207471769288826046279244420203477817142572062126179963641907706296756518181338738148837385518953285565270055085939440351104068556716485022325887987821839628029553487233889524954303648191290123737803453445474017412373729579523620473842762907015217918176509217017133862024400322907338272423809969737919186758544426593939052865338061034500999245525408745624050034861253509646791972851688743050424522632485028157468253708937967618292867901147311877184411337584573526274070632202615542729802175979402828484514054157190837663047305457533052617787577993592067943601283176302114657778163624739741420648851418400384061852022046174501639746422076186769974230498233301933779576661095107961278134973867701291247324895694629692472982717365135961379360515834278987565057207972413551736553561542519724803127584742543307997586481536095865772230425842228725102477085301296468402243223432224394275593038691242151027953657790963961474938282513587268922517141623467406952697380443001977901846869533309190794282641790549827377774701251271412148637104149724831932731697219310958308295801107328647220300711876347782460941118535282677534411518827248105072100197585819471598112616154862236361673068107168045634115094196687323701620925749257297819226594695889042281870784818733761472991191509082247499879114533125584856545453801602583912647812044262249299783309369202172005904278850712188493315526335095601150427613276516294480022354083596437475328361523533080165870812363373572333730751530798204378981378652414027926246454240332922201963575725600130659180711988058454847383392074547338762007638095320216359429526589089531168709851256572079574960722140942689975825098229107034672823568984299826720149966292338560957925574301988732583967941324710485436322694287900211683221483383249880429829547315037369227850462217205186037786839854836334608092639201049902200218962631589831720523060690247241488573252047083180401533275996835524607353991387278881531979577490124781385890810957039110145061820866213123252689665217403946561144639720773098593728914681339285713406543295357804163403709518371342513461724377878898023425092035359030242091321996261877512498943786659351607556473783967905180828567181722364534774365500189967220155612996943760183704193684488593118209805433818919703692797126918722713642779813274486339217816819879296460955088687576332528626758369006871461037798814007830873665563436602409636971425943469348889187333265657342990669032900537823026790944699490255985)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [261155131941134673973361154,696982703249649489134168797501668012833407,2535528504485741876639500745536,20771524928510009045533165497105218,309521906696472113339317155,766339125258540128622677788609202236422039522379840425,26122913731888301882283,363681417552259674864694354237574971478361458126509034329587956720,302263924560206647998692338,3464557213601747609572031555679141963182873007371141191269541091064821,362048769578337033928242922401690867703613417921787195069553327103]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1007835804803344950066178953961461201881411772253054092973923109248850482989220639868620025032091358029213876144872867833987968134598694287719888332826452894580097121417076076789997455540312739119992090583237872187138789926116518150393674364674610582846650391612890215707410728971253168478142075927447607608166833304193556458757168350894848735612426311894112982852703365596273561222261971517445377271242817838310759496729052717627058206847674925164864838251185972577529275437456920794120933055012136419267143529133984075081289576031227032209206015620300480668012540083625691390057672671833459941019280633103785440015640736712599034864557008833849171709074963992367955568121458015740003915269231983588062256828271181903548209311278105163410137026155924053590478551130964956672147672674411612289952755767911840303760113196650542776841118392346571600530147719533621716718048879415772389891969078916129527235754261196201417113097939161134681477272782713702051563447170611361053740951192443067688155737239964947137570116434981076553243796437588042978393725408501288633367491177594621798302953740923254468350495261837541972350196268401261126618540085859913334011301238308651174423062025401348471544535280667676127638167289364609402667610666732908429894239773640685703703293271922609317449649508608528449667143627591809628684215538884676171851778535802343341845478832476315366394086270905924277502425840307490294156732144912902472453560743642752205537338278013319336770862864187485486153105377472130562119180705671496623055572407632949799443341409590820196886226450942954137309755045612335524247610073981529300658562218722002736681633530747215823743950884175819361696126649600384619953989183597555309424899006606620319177875601743311023155238629007885204946571364467023117022733225843656459686523019477542932180117229616835638099021413756025526066427429510729523969194768907818245168394019666322319661555800400078606704312896716689532894592848766200924567110166964547993101260569403331651775445233142122018043359335717487132453043040453002792625571205008161729730496692556008685876603544598720332668397379538824596929151289454276758072656339659811508766024468709865017356781175750766239951702534684695427750023930873712771000278880703893469873587042918656244649125438097882514884115867048082244782271301024159585358480507319815543944549946266003215091328557767177651139283080925402962177477236509009478596153088736193786366080098897679155439969953010585443731268390357506910194257740286317343296267456180501324773664581744375905640357885478659259588352278667114432066257352113681399464699720391346143335901415201271129722058899082267314053580473208856055400413636231577661686333015730940978902637923445899238311477614179325095616731831870687559980683211234252210829601128811355712485582046810665145713545578660347279060099321569600299142490657409010)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [19482031767178800020659,282921259344760264836660416,253228318989209753544558128860113288385,843985350860359782948341785651647548996805,30937186696569248111316753705899020072906060703144077852982480,1624356273226471383263620119762,28558900489821163078034912023919827,3773388737842498116878146026708,84416120135610191061536125089752267996,633896633231284385748309621983,207357681137734946544990460935706102898066749493380917938155535614,28558900489821163023960917284535551,295009779274655323624324352,309516889110017677432470785,261155132914114527249054978,297427630913871382464183556,696982703574168036743981425088598631234822,212295199244115804262859542928149700308009380171237182590434262282,170158709047117440191325819968521387277,3783299521305122719465619832078,27155877354625513438482,696981373615767788967370575634322064129300,2844587125199175264479969221856837737675084251240598191386,277818063068333778743005314008912379164,696981373615767816776353793599939138960676,210649694588658013653575839493049975903120235027294828329265904936,2060145019929407421476946591017,146231631844632595875175642670782004539,658863766345693705949001741010332718382522,24910384285114728602109470008239106624355796769994241257029089,309521907597407550073159138,19392330962053210693746513795268068,27748544975168081707646068865154534,1023675710514405512932405553099498145332717,36453720791757076970992,27748544975168081707646068865154546,8251972706159904779951581879647430340656119285,11419272027979552773945295719950130108555509242,82361852606411821865568416673997502738133317626471697210981887]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3417464568529032633457760532197096847013594793089776036896447002719787991189422014902972488758484691305724031665910750756461732326207799930199676377719268701685516584608458523210843523506339574412322883104262662134440205714385570218216548676836692729725305165425657223641451823278200662172035813113120953756487126994086009059394091794759951583921948723540537286591125086559216397222045948090936412572723444679205975202602480822800234759945542823096654510572263905293762225896192451195284081566681255429875318358870997953310410313283284960854324113610685882389168916812462544696219836474538464999271719957767835977980827296566016089646590023714886805360737327371889419403951076929362112057073289615433612079053258478967977019522278137034816441962770701675340349390200929199402206460088346322036367796639885530223551230940047528115450656621893383425149046790660801524382798876751739410621581255688306338265679990355205336644889528076257432454982115534143140182331141751583769568823952102554873274582003540462450586715104973202253148757998729879471613355883513560967104782357432749397036586725920898810431214911841746614095035931146184063241762538198176473837643681926901805044984522172556559440658772428001147133003546712084940526571796464413615778944488579359243797540638888168614392467756473056139764051325395842772950495563439525386678981608764908963201439320637157555289564850442033809986454286242770634005681752652242588822751502426426962453924588967881124310789250404072137838248437599377454495610605427003618392086709097255030385989457960266109308763974582761451676795277354812625703961617260422911767637279832551373752222261477476273330096967768376817256648128240030018217812322148292025040757132532159507685843732542884185216933751823894377871874831093635394633616220728184732626627079476072777194278874384308372047534248817731595082961041827912981610509564253762740728400886185302426016070848985996926142877201723767524022296376535589868006307622281516204544957016530156155485355485784934805587006274411478632823391266699765997037247439308122555863977392895172489783424235449384372082741872492819372134082146731887622316464896269404944718410799452694927467922715169096984860502253221122374395932376130618637941541940308845394539204866044252440277936564264269502941359432233664842612134659434852329244751873026844695901055025112046197776348017298125192000815131864598262682484068348695410673873173543214313616010009793475705618433391691607807048634659420991669679870656293837301878254483401644286415618641553111843597027056188084560926235633203810593002923148562216783130149267045065942409976232676940514047664779781012571919589060458241159313380130350321585151362928901709600951933490321319537858692590288824993027865324008976557200839616779338987308590838185580064557963319624412717070296115573218948857387859582540510501866796751621331536314557602834497865958218280129418240463516662215175984970741462362673529664331086956820564590969)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [27747218061667197402760,20770772142470139824442782507384531,170156112898578149606661467508661173982,2367161405736433252528250470112,190897814161878886519600499784636792482232607846446553515459919733,30506011840789780536712614140755831,22639440173215767680109199165742539990410123339164178770177714321256660946,14025979844353017233098612516447377018287737969572643573326872915068108776,20771505126306263556753721259868139,282921554708838226305171436,41525489634515594087260978342524321666188947175208621776649372360436727807]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 222495669484065952391307530642592307289044444132164603326962338986545894252431740263537402809940158268625745841277790999285938197721496285847933619560138703300687872356657138972095841282710509927002577192103392565670366801069051410197884353162055517287773559767901438355363135547180696853132550085064536425337785273029880302008139177433094307791439447582963883938614197278174277855428979516884355695889038003303835501486875200315892355220307640407504458697900483397601175299562266906419203773291161729593406052807718873675103040212053734887592518282146768085142896333638575395536975649565156443186584165030655263443221173969039369204638597513492977820431356255563530435344307886350031230542346422909982735632379181800063360017591586749851215399744229027440360431487858080658694421974620855028961794630751779524048533340830486880429516644801225046970553014691791802536746562616654309040042894667898382519188449434258008383494777330713374412689545765712985607085296408146834440509773796416085644124705300663604624510881913467583183687881759904272757269585350382134755331163245465517671350935869098847446072896732811303311395739362410339478443695257509726615029239786729612072252288360302764943615269395150481355396455011877775411461705661469629864769749723180944717432800486875255034586650152766626736240814163220114498946706483194534669193516662551339154956132820668485261172379086373364143395331257554192864621172632879583326329709872357022476908996635740889872852977116511416310540945787028137288420443967087417251519059562308514683766495553313505750624179858047613756650555616645943998074586839095419400550931970599100218163585460191150968445560457192971487724516623089765512482300038366781797375624229632274413903334774630533069538838016278808113879733045375331444310071049754339271223193690032061833192909700059580902697751009864836048995842872584007749983740590581171269878145572073881718898159235974226730472349972162171201887696514325029326302039415034112896900638062817853841701611590796916277059776197193837003531848749212437495060067087428022666103569665090162477580612832956932617230875756923612450395209040748418946292685499402068826992984412409015507093793526810200263617444744407822126337624953999515356966931387952770941381320699880189207490445284715624960488161625049394503155145672048433481218020695446854192157047488159707774472143053524317325054500687818640184302265953344797616195617063256796806707242444710105156614693055383975883188578134603472256466280224366027321245994922965477736564148384368347826011338938737970746712989682953214673969249050642087680124125354430641008172259155725649702497814604395215441029899956282654060902096145979891956715911966569535487192953695893863603265213597722743109708869375707853170241190795508916737664006982524235416433793303804)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309521317247553995839914010,3060294170850303987673142149151,658863765047480833564429114803056401858606,4197832094177280106,309521907597321788165472371,212611665963782903674993946727150596694498865720242463418030342837376903692458,29856974733472189069180194777514161,3050507925195465184623450538306,27586226269962689858565979924742502,122963569704549305485727359834478231914,236621487644028318372981568469512667532,29075095441968912056717,162184964378315542895138662998074638734,190897814161878886519600499780649108494877860227735132334618886640,85140722330893048249549840399188684450179494593016,227305210901653616742777338,680641838234311681126442215621267940753919]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 6115629357739419192813244356104227001393478964237684999005959720198011484649352648348599845787937347147543357062745979412688601215506311464721590731125208703019752918816538437808397580969044693816083076233993693198601676354958007206302725225986330298163806352017679978750849691409226364071763058284786116037962620019723345141202373944701558478771165082437448738261424761263496814879982592337317184457324784689319999418341585212428211476373782090308424277537069251220199985123070320125799867055692766207440271628311885660905483754069379374530431219490835831144435825016608688631366255757212345882572636200895228059875148168114527561112110062593831825360610355518339089869613928207894197173465623694630886312235288389676788729225421059809857598906386563626436595988823085577882347898069237049745940706028894421698959271304176798670458824705970421405056924037330792505286035381388625806724071478545936027714916100754095433783424729453400187419461962329103171961932831112991357253214059887860699985916287330269743272409625817556099972612339446260180768543523284825771758765401962087648980914203303213784598737762923301901886936137782992227172889260214349594629604391161462764914181831312951745296092624188810049269888838380508936069102375718189849238409143237846791912328359542870426495115100837911297016614862338540950970213029292348288285034961916869818150645001808150656218399344895919806380877044032580977227525221483172742493861878573195959819927502494971650516538117727011231781475796690484067308064125331798442649250485340540117742729963411919250792185727569039690958094313705050334125464535141508701167978813770864030504548278397310559303696358325157362435870633488669659613034496065626202649088214507652925352340033416743336513711770819627405566324432673954118177303421429769654223651174847293414966233763979176596730916339019502558304725698113469427837944978129459625252306620177723584395503764184189165563210013840719140231572050619988058155642483962672076890331021833763568654938866815606611526420264693038123915484317469870109470594764641057184868200069956488704117462264688981676254479185877878136992092881171241571528659270450033999649048380822768477826150876921666483475822965558545233410004437044240438294752588449506465851828596691444170134612980741489003635223574198474357079771016627877992423165426233331754024171118887461396508190334554526133590739832659661548277576356745434008888338880014466764692135586765168388348880652143830210194995903580597931954075526860711656824012012060289035737854143600908653168298070921295245189100080829175594686289248625172163574262983198487816594868016030880143881189593808831108043246409869575993873962752607955105516851159468658455764450024088724191387626845322532887091293801525591401254583272204483924920692791208326406879308414617282002791219152283344539391312977820289013894108065979453182306781445276412659652629884)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [309521317193286483294437940,28558900489821163023976310447587893,5688997635963559656038861751375629500088668997309965288041,84775302320069925134352934378095560781051101758070,8251972704830271086427974230643983475534348920,5689174233956457098111538126114287068504755407351278518908,421299389471537190296349624742423374838767903711497461540919558853,34643504541972847946087474830394109,197483849736274358163909231416109363421315109197753908770101576540,85080896432399607344208680686349730713,3464544043739378368013434957276058449937513500654729584445616927851442,14136340346537263933500723070265728400319055429490783364290732497673175990,20771663541514236550072381660644280,20771663597138697861373962836722637,21371255061545604274738826886176772282382096310373536010963466728744341125816100897791]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1212787065091140100148093343315359097205964043439897224439601208470125897375634598880884016964256671633698034986040528066925591202958353226213071588271499224641588523649625610660830033043669697528771984676282158058956176400224415743264818475257467622332097277305176014991539490950148447161204479113843819355622815649451186843158993338593056212579726138933793118589597295214945924301957699468864591867222417686041836057245069230084522669098729081733242200367176071238379255446733984092008513365858899440839992161840979835965208679921932474289405629726612884680358612706499951239570452820772928807972527900636210128637308138557601234951462955623391866561655812381089467160835988835306787365846757098740780483367901700421732663309239006352467595599142632191386220719689758566637469978663347238424701068734834191195627323413017885111278695462620677477407756824390034272370538248633380500559359214124373878518338283207177109803333865754021487742677295160203275223323060436593211385395916652942147442388867139667184988292985294207899931943287700321166645336585524236017121220480246140411072332255464038672959057344571384583772618055473038173030793207837760592494147353436841530903506396635528167448258641382770048633852646338651292963287493092987948938819342977109517633203673895351876111361173842828105451314287156071835152310262601192594747715982589333419294768644001326273636996394865363290601443530513579602191847531479991092718049545486749765460771612546082347820817583156224828739465349442099702431242667385682620464976780440003490242471937025893740646418065998980011184255609858128986141942071825916480872010326318133046860698442176370196548164002723645059911229554038459392963730610003480104974056117160487798481681047250145335302112735797491069549521044209443875327769505356982024738619681803466836853826009824339065294819442122100997411907921204833017313061498110390587034998924650806774190943124375150248044679456958941094579442637645536571962302745712206159245088587648185496472116998426654644777496872848650437060868256952216648764516137313196437711003063479062662792350804511496272364116426372964595685869089509444498034278948112371787340638688462535755784362242313224513195427847054366628378689832885414003789475878345845771208088446710379503940647702476600159531659337124927774927379825982247680807970508936025651054438152739979868680500693316230282629957882006448834827811475383700316136920672573981751349805964445370568095861852037030538200944126687819536535012133204381845677434253788909424228150005995768823414483010865336546280641920067687508643616846039081853346741294660387780154283258081434475595404067336909910722367172400276802770896983306632391989704533347938091971968413791529868312431508468332720081073989437774591570639730723906944694996641702423398798682315257171122288753425904489692474022842734638)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3387150241825214643048379270162,3644784427818549212905823814675,3367337155829698736951294280726,3763492480676610742041685410839,1862147413749195516107245573081217633109019,11195671072365865904995880461569725013209105453,23302857729633105312929509227302823386805321724325168268494246,28558900526089675536221329599481255,2535598632220308038011507197352,696978715322273232442685178436080498787754,3387157494051966757516339889579,1181544793663738137769156596524914416600498,144231542195280534395648998597890459059,5575817930838815084378341715347453040894035391,691536856232048346562072438830242864874946,30830520495764186554722439661012420,170160332115212391907878313500628927950,237276609157276134076090985359933588943,84415795567535306351844551099689780692,2179035620733156281831045219798,4060590835221856577763650651607,2178972751277585727135343855064,309519841453954113461601753,24989127097901136785827553160250843,29074789135630457390556,249913767681111685130969939924113606111,14936031068509804429885108476349568353393796472832975257178192929913661950438904055291,18555401529365511999826241009734398567692944895]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 186041748762680404286415873078573307896806997600512542379784467111422313740724365998741093541018416612198222051762045486843710532238598967394916721963459294132698900320586533269127371124964578253656299227109348225425213543528726730934843426380803739892395696467687515393335589377586970653055803761188228478646277567454215834607671694043006447978839320689598981166291254326773629281730610996632636482872827144900187768015635237308228508218134036220361051424449559313127381355208246479932453914093917031384372217122129984434843820107835271595606241007067932028582357768313081989360437453853417549154729416282087668521607232288424488165118709084043136886391293627011076246734170237313730898541127623718381008219415989977973716177462623634788042829886090766784891578344635787162417132231598829150755446444963646970030664141665664575078391125765373522815162873220365286892880254285455342518186318681164287795324986738163500016030534267839538048627589016316733894717548122813549028485945917711939731208051635801603837720766395128749498461268125888812550749975396223857945564463702503990027285518148050686303919921982162589134120242955866980950591411390336577832390297760077572654338297744208869263863926949759016071942437979462502379106898473817762229036470795904305563170560366524318795469410794475417413178880402817091973662367628627059892790298093443942303589076044756362532758198702710141182594726272580664204215531950677524773959356919965074240883125779743400326771101441185051767067761196864361279109410727719583120567424743709525737607237162444625256248411720675609908931916594125623769802894972163086652861950162459645920472689251154933554424078132537978018973479408526583627829767926733781310281871978069710216231661176504441266889373445954106374556569858992221669082350468871419150851955419626714728276863700538366174655242158456977174157892667881351267781700542002857801264329994375431424988029966879449278559120404839066826660801776391297197413504806474160156970279316196557171885149012524933662499627377117805672182610696192646859048545945491783507370021253045413860384404602928106214430227155140816229921416108654037042792751701545740105719332536714947065192336362630541840658687888618360978316339505859486708211282461857594145666053924032416250420275345697741973986050238200372716766928916897721927954171970909165062137820461587693439847472850906051687863839203818625868264655712632896227820777009108738239299605651352204023220683944701934719601708658138194583901602143982681630455025857338896098850715268696571073688395207271805465646396360427914429708233339661025564767416190336660896222638785024933239311172830750034720275407386672513953890594108636003338289031887232301481269390600323947318191074396258357172341063847441542070579252731235755363693012441209539241662230187297378848546641073361303526167914175395232434560175130961190300706886674775286156657)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [649557099485739049499312483207478336681701766031001091,17850590534816694935412564659422728,20771544757308350255089959535920651,34388009956583444465165,5174360963117194666684139170815886702287144463,20771623995141681014752196869375504,20771544740387521481586836091717143,2139382847946568092348486043162,2416724948111604731999782225436,1366659066207492733503746379576787187254813,5709671412660775642841675329738924394325788190,20771604173594680392864454817105442,2535586541190810320817108829731,33589205502847464287865035117544996,25475914806521648947130672886826533,10304702164991478365028828407678508,2535569614457565370476894111277,44195896841233133475102731724451781966903897094381442846836273,3763624253295746788246847112775,9817637093724522541903393038288471,13805123961251500709731487802485409633118727286531276979962513356019582694,9817567764243519634663350095857383,20771524916418241695876078283933418,156864157677276160919544403385244993262,1685187567122351187974067241194199954030362251491555909929155466741521,2060145019929353439854069303059,1393934830117289168279579051821067371824946,1685187567724952954571188594522435738658298227437382032597702779979653,222456519205638648858429350,41964302984282679036186046537151454080474323955238328067085535696640395186,344676195744410239441256364196410613376960153197644894670850093821695244224480,1198433564971132767903240701921,66718523734726888749248202490538591173215737726777119006795523709775689540656586944423140071517472767]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 18176109588260283656224901568182637141904148192216570697418364255774294321843575930504559027724827944054372873097285572535454227725163344123620479072587160812329208967008923412252373468862907198684359283198189963029399882722290231208247204639546009013689485107719813451468093637424293756987056268900714867259020414184617097018024019651760946698415893847153924424577627005257093738228713348442174428074510462382105244518645220885455563877270558389336478471688068091200423168906320627686834415682649278346775684433712988471156382173242511650561067371166739962684600944855305378445084046564756589435960691343161620993703124368802146739428936890617533376803062336015759403231038634409896097023922525950213267595693564747895074770923292355045259661450523479447705251097590304136007191415779293546881093528900101463550022003094770084007562830810009101798643253627646371450256543572697343082979234708254623483655347984717489514121417314699459175714033859068363022298133191760485939816443455758209602554759137756056601996658455966055706861093646199307983440949247022918025104943633620855755739015715102239322532587985607394175800751000575802906681110878434865936787049870818792802772750371167850538283425107258849502436774950626057222950625176364615738950256836301831989089061906027330533347043811823924227715344868168471049750233323160192568702252527917289053699987230165155623492094869158856872234569860864251637924665052068602053195940055657737027107054663698144473336330038191988834302165424762536260569925935156846702835261424161152037710925262759097630795391395573889205427372891408046746103729580099396493888301569023196576054334408718834201107089351837336114605175302149760505309452259213501770245101276797284023255532358321635269618401650008342481193845929762192697921676229263380444566394083590887705955337064790444062512297115611887092844998868998651252983543374406473167689041706685546730838077860737749923216933437973405135715057774156232979766507188385147181836221456802450022557939358591100912083968128792094323441864739776422047968173987950510745042750188708037186595146198025844364114788358700953605678296657804752627649672194254600105183318818256414453716806859136762224329830685165198291226968807675343217478782089061762261673396208083017673449186899468383742827521945004342462463207075846478210176004181138582101158740669317101899670014173087768012012016581719949249316918081244968305954066257678013166056550363886979658253729314286642184885838607803904778778623687341348873029602125173398132148358099151431098709518086827387010648313044339305093351782093958044517592621652232406917420965437972152675382912549795004918706156359930883669141221462164528185925636456922649048567041336644075105942655082110976503693248608755854407995868516329832061052241951167720822324441116662745367263010035541940954550075827215678456383393615711829185978487129516582330339014831105548754692885810746515018969915260)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [285335421148453955318237211,1938453072505124126963317885601132298520604,124961793134527297363079825343017142313,2275885573061478121616990073008753222502456,3367337155829680722554127009849,3773381488715303467118207027260,2535598632220019807639113582653,19960030355466986186761991059458113,76536456906848666537423070509715397433348273913165354562603091,1871978128940227150820040263822,2307751163739633055309863340202,2535598623364970281461831846059,34388009956585592342701,30830520495764186554687263879350446,3783299521305050683860203849903,25111251528671922409019052408312514153592381411855689463744690,680645826161727565198400144518654738712757,4103816282623949409550538404564868031792597180,25476598182067725825581157196941555,69792279000475471633329281266306187222917027875069,17780583776897003393306971449193673148480464465942948743689804725273348364,212295199268635732916713759217365382007403748726605351252539328851,19797929626853561205993386574235989,5709671415985387095433842538950714818587937110,85080409565402373451433233906032855383,5709671416650406979207696902906889940396296542,5709671415985387144956279961668705680563521887,18824235340775347997534425465768294,265995558306801545015478633,2139398573428091102713608948075,1039985997524645518283246340076595195824492,2139382853850444941256790133103,143571552982918521759669971539892652409,1053669613641259913170790741251963410240296709643848061,25111374200153478722734667467166864630822059873548880568764799,5661794512679949281685323572645921595430749052799316185158238335519143,309521021757291680311757224,309521021180690184077527465,20320426432515930867073974466587001443570040787092010994443496834904738225,357099600190242358250014864830214841343111711260376142455568452022,220752525024529310465111406861187377498555654037160778988825091239742938925497,42388365009856058952984241292279078079973869373882,5174360963117194696409209141979780315047676348,166464933335170505663143621477254800190741883708653634085535278152630544222661,20320426432515930867073974466587001443570040787092010994443494635881482718,1897304054997577669129679176818358075317054837272499398387876830298378855244220923,838159506184952379510084924078395494838928816413788671]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 261631216337640875940220773799464577335636715761952982074980067236681407865322339483103255375350991305664289190264219511072089549151600416722048416393387433098433388303826236493730492026618378460462165153202103705867839714126974220336660961552977710468234115526492666547821532465794981277340585598526067826495670841103644880963928502619951008855131301929331139356940960432209546875894928491044148981955296762579932906172483095236332583720205157975247051920467919360832142247043664915290716989403538601201183707965336781075336713271963803654935729287297392441672301663152626590528964363715358250793213354111666770106933186018748779859421035889181612251045677957554917715824352470794226579956421768340995656643088207400507227881336188510942743168387129185726525529141403235312747542428706243754355129281095395245076076179292901648400376269899263037822390990300656468256234377361575689784742588254061645667183618357871590800646679171067921645476063306187490713627478372603113088417486039802255098564124701628283529917839875799650706736748277158148823995318731567552237385038402683911201893550684701721155426440151763362228907662399128071679466690921264587669711712824266407586568629407278559691705745035511968138815991036408046104695485143172355825428240508991964390226325936841489001033591088102761266414790831206356132470425587620236431950109021010078820026459962061909865708543906156068544593787298547925960038885395917607345920683115477492170199325522009146036898482551754154934827208292276653867984807358664433976916539569203101600334121263802268628786995911000239896454600978774551527808218381238683591109023910034902132150604852077112417402197395737306656705525544471847545544339713485265314720992329468860011816797635858036654977564282841993149420854997331585797018741239290831425734760064228017406169441085352601025127995656181278130693333353600678062019989437292890667066118425270165950005648071620484744239353703642414225661253665426260796647292850468181877469409747905440023058388636255201122309117802317321636973774089493516404284368136991186161375986390180405193697946186352991252887774011469231958358102757061164834760962890480508806107321032481285033328005906078371917835834730486864879038543034796392411729161811526893216936098581604346283109963534521558307185583360418374175863743679927618598469280749436313753672722078895082787072670699984918116317487889468052422888550069194124066820732955379361172373621187257496568570147057198839296529219129451574470542417090554182407524243739330429014822742441482050793706214171455150514459543154989127799849415127166698371016989051415056270655820657781513407294529096608097784658545075407548650800357549387326469897749996530700885137389595251388498031761092757968585951868957522425859635232514248113653642193792143378806202711704527667726900660197429021146660015940679188201396762657553630966262917422692820632419738380719427648751980726748095264925369604892115762342199870488)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535523660517745673921001998893,680641838234242345602581349947332250061460,2535598632220019807642335726231,261145687928841642823142042,309521316328595364503636654,3763491271455481050865130687151,252563461552855428174528744739916139185,680645826161658229675129880873460645153485,30830500677841897104213320446429903,691536855745082323798214493482364932049685,3065338321371084278444708545936586200389694996562267720537,34977260815278487685979,309521021829358086281644892,309519841453951931620281181,33832594418091284332952402132978526,2535528505667036179848013302624,1608287000371677866873624953448991409141133015786860861116991836288084972518624145,302798150862132358116672605753606586989672613558933412904994360235,5174322843515676861567346148466867138154089390,2535603466890064579184571403186,571735060122753519491844418438819613911912255874288573,23041728506161468258095874416724926,1043086763867446429875099474720380073075270372676292795438714121318862624039584001252636871646,1608287000371677866874428594146542634054595812363417062005621164061654600823458784,213515960377109975137825858060123098653569841610910566303736819667589116054502,573443013793767980746944909997601662088241698200152471557216050409740061911003470318977670043334393580543]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 466559956527693815076016900135603615343680684833809837013407988801539156630559576488150833257640623191711702643106739499316968208447348286176761441787119803494102743166510134049945906512338593460117935589295759011405035072041179357582600565647932853981784839978492105116824334401380690693741102684328904582541057728023702426426704417442674726502218684446325290133719506546572224732486044186372799718815911111994998929328976485855243098944185518484848622036319440874423117236252446649928789813615108089343510735471777784355287439112203949739974461421873812354491974440568677189741355846773812376575703988258330604900157267062701967901456033190209691135708550409901631939925640517072579026594763399828010473724995252288019160424290765705918723303728037797429806278897261412003559637555063330497629889826664463109614422782177829163590007529220077357806114124171232880803572117874799760851158601803563921702624185698288391042124298516048672640454882966391663629235757566241270858663248660607909619752002176298163466832936670023815156371708417385637336537794981198402729449096956367992441426732827602126149589449118076817397872501153690830308774206473211230932175732264841196680305607364204903681803079463590328194243011572610262818649414361789450647359457710387496996825447029414079659520832453171134585638255562682072914375293652228333130977395903588083751500327784901349886069147891678992387462937781243858540512505689113167328997857893552608465243473527022978343502637670363045689044968313371150154631433428141229240800985193781488111184108383071563144326123105345031634824365436599625302580675992541177288820697519425834790058493158686719166424660658202209991017132564419242956776830383691587773749890766334125473513919839854666193714442792132021028709507119066310168424908694827504363894136515719301451105036170842680017962206469252194308244317542604710402045274114780438407597608843933804123537935183452845685417373312871247685522443768129439919237853955569937558865115761342779184724594735861310169751467519799311857156780866231831669885225499457098787357397537952615289040306370921624805092658194922993821640917956243173810788317946161061010244863902089708177398026940826402910287185579644167842078953583685894722700310037843789692548945693608770476264559697999951062483789645765818655903589089230856465105797454125329132588739133361529556743375124836704402031636738950860279761970199913324989344379670661751399544824378223650280589196541741654411731360810365684286523753528452373487524889820021765805533209591225379223576105232506525202025322364838328051837583460881313118182280518933832760933150822758437294876050794146320635999921568062747657037011185866564786759518430196201915788614545786692034494484316653094520674131802855291311410677701497852412848062174140256948282835938641959910475082335012538621813346372428357923694376311282376835317783065910692506422875279101)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [84410846095018810664357553767239273611,5174322840856977451371709639765039052998986894,696978715322273223978433319515419535101133,2925457010532174026175555323954484153427329555085962549448836941204794,9679155041386842631734661659158637074344201532,28272923419815716385326077667094374538059317738338175934081845408024907083,6277850114117916709369285306512331933640334888129493650766,1546350085606965695691462384620460487363939,25312315030446360336665782448014673965024086131386746887753062,2925457011536632975318980158448633209292056949382263940666327529278860,109921610363365135284419889452396776705670519628943517830562726912899004370802126745095583,85080896363045947382709650666342567353,24795396738501280452026,10304662521892459715125405979495868,35126762262324089998783,2925457010532174026175554922519291842724479845576208607861089925451202,46773449817457150932455018066683779756039619628491,295012730663685696769379791,1862084285050087471287615638992,2925457010532174026175554922519291843211267584421194443128643491843549,2925457010532174038150734900052454704193727550012245085315310358744559,43592706596349050638907731380227312940638835146149701301587447,309391820274973453359958536596270139761813414252158227935446715903]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 60704890263080153587265993535879447405528161573367173731040393779958796330161314378242388362787814392705498835872500534563514281142108957630127079814528436585258112281327069059286657009296773118063175682135222347792395332905355094475101860700352962260967700735602073670288200846589352744265627048924298990073942958475665883858633746329026322044353615358929204982703350374928167357141953177756318779172086059525874483805944645510461704153064989519357284093018577078211356785905952777351059469599161528959536749381776189283689672788267702712953563632859813380744885473890241921619231994840552573007877000011424284716616537770883932171466391476259540989934692472779822077129570257973788358117051282278964907382752352013549688690275070579102339964118656022708797540531683070972650804793887559001303199647648262633144582462325640012928646314276058087127947864551537757998896272526573402241158864743805673901403135251720664361900091449528173061167496864099607515123379130247210956360434129660572701665887328561531660529525747944198033812979545627013226318359809248078280220817011670325050406965123801050212077869351242155769303428275058452248135744912686987659749551037770959786375908891330557559340115370903889498862065519482292023228271219774154680306254115919110885586327358391521710833847033795831770753952303045027528871802494169638363141376965478975913855843685223525093513805881946803763174305038772459747532104185931781686733699051539737906585101062857907941005148010946676569009051470880523163048652293378492978277059070490745888913512122032878757744415755127930567571071855218952449228734942473286624344626028751550520569575701708266061716253917925453020866041019866768763673749829793358960627983862551619168530692489888363904059145760070941131348226541397445070556157797634826937495366515651160221809869411515249300048119877887317473137520156328466147428194757518539426601900400464495980264211854611829659772828043763605980305675719134852535048048477642800134531109774006253717434441752565473581782194837578081343442010713898928797978558938359156528230163619900500766008070825405365834977926319320391709108725253280626045295768722341888534322935174544406062671597729239355132541545366089816010824448834753977157881203475151330488774319403345163540733519738234715060314292801318765504872074659125026112028989046725453367244691973581523562683100029420147199870172179452771248605620339108307526453889711009377741000240842951858596796881426760962951149412888960747554426261829718103650681090223695341975139133013462977450559895264011980969805027208514187314962256692590973814139069239909064368619939999281570199342610091022419182855572024487863776237422677893138314127828844566521583186931463654624233792232760469749265365646564447770847316610349875328792488691385579659752559638697063822582705196855356653970486805607985090663953741054500182811259520814022864628)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [162183422479377574523268365508885368351,34536232504480978456097,30587022612778262002377363609505337,5397422868256819770357688302587926526751821370,4103816282623949518504978340127244362323643966,696978715159984231752573828512334404931232,32468539656637070855843,15254035992299359008612283017776896,214414843686509662811445278165852651078102905813451120273463483309833690140425,37045277922313553989416,287123064924724095604334960205500665667,236621812202202103276306461526291304289,43591161709131866891467231529090234559827394302050998174732285,9817835193146799265425077967015935]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 224730173905494059782085755015834818617171793355164828978820188917929819199533651873711782243883336319353284270607841393611955490652655911011612005506595010360965742030728418274401338920230101600533016284689329342426215581026259258823795814904514601995720249287894818322318121324498607637637781285326128417879616804800486225486486408727901147191287625352659427083227832292996137748635860302765005682759307135786417314249198101342586742867575840083054932066898242337823887542106921946115658739826110969879554059268028341473101834795957673318600149829540868739718686198451980687462215813576424501191640385907939475438873371007484319096369537456836196111450429669466173658195082408478073627242500245736376733130249433381897708430027424933257448122714704002256255521444654849640934610344259082137715487850756593732291305595151281420603500085577046824779285223180244119963801859082320636323019239860472885028306827738057689178452986811473779836641904008317761960448473282599360266236299314254865348897125805328227619358970095362998976901778424359981515151467895149945343882078719837723053722845487792868042886680916051543484818195459191135120998947933162947223248732428828496518851443743523986514557154482164456542618503188945248818756114831602753628939398708790518649946799860704412163315053289402119617367376877605270659400205768778997937634292552161285045747222823652597790121795372220059235940998440020324314964779984493801473093687390959624036939145034776376237134085871957978534170401864392317106582743056374975722501971779851340639683037906962219886733821968248855310865089830352304207847060148244827592602258645741928937019233431533914008149673785610337413389387237837203131234698893271497202781407416180312902186545356771492873099782211254793586446440980017696580114922977351893565421108248691908164584186499276733585070685729479360313559316954689224016440300782870592968927321441127982826793673493993687676577135923081747706925962607970232493464369048401643720378492126099830681258733554477974749470226945299895988662923288025786129909753705397069646973832754419722138045577103245236105044227022885713865587792715501900103882179576519373742017979401211938789261650797268906555716514059015780243018643619390627533796656420305169162979381255153477248672709159398139125706199295203446253279345754270832516580756589794253159560014415352705105641393222864130621616855418340416989132650770983876165839146128691661623724885669285476653644219113221715372607474820462289102650831984701816506774518390619675829275095927745160785759637359832126047993330998263748320873470711214503440053588024587378209081722748930502883393197642609135652772898336779348738040851418004460582094820820543408163812370178739522199413722014192162093749767177323552998726104208963581606573757614469267284527497266330134016527435392138816)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1862084279737208899713297305815,20771534832029731627527569276621017,2139382853850444941243904971156,25312241455685852507177412728709509956137335247771729673179611,2783042754880701183365567271388,199129354293601558189832715379006175650731053396989907247892648418,20771505123888708074341511910150627,1393954107412178885941734163055877221470695,20771534851374907582130056791609834,70000401261404319314857307759503063661426064152627550757094972361767235685120759489407888324026847743]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 593253774699892059715333513939261335070026232894195416680860759304934483658506890516959064079399661438057429254418503611965910105299895586663766110569543367742144610696887582048037369254491217763226193160887370439742634631513288628851341974444622189819660004571130155628240272903520251294056030401793973663491474255446647692186907158326913389018810896604080576030690371761806775963796984957234450019635887284300567344458563280898787700392070902125588452595189664491980040052334045115419230766101128211802154467703098977310844748598215125262469362077901809216257663466754494323521164594025261661975451433677409267868027506922643545811589869925925281481078343553892550715976670389344446449936288863010997510691788618340054243939088885051205166763807411394845530476343920001072109432194950686341082655436086582039604901815585548132412522289761992620404000100708790606519222315701000954059676452781505570312970237339511349071937858213122815792481370450316582486698433681593270081208666802082038128568514410229664891438881055072838382920095115664849229485705487223965841719365245380418721608264987936013418152715278600966343686873437164543730348122428686813109263363787815624312830532290563026427276279947000745816562802714423781558662954901420214694871237507520400146028287963871211040063250937105001212937696637000386450102228991677574039979440392632622095450824583515356539606497812577549688314590524905295077382579075064967800010948497202702399771446222409375982070841156698549494459451695780980926820900757540965174465718979346477542909301689354782390782523709807287326055264009501982990613905625931488073615964245608788867514729694899760772949982483016647903334724761066402029193335543207489347983507460420134918659905267239884264522410783207562059253983117858986334686089766462058333297937567954055485315550033613474261010968544963151563640948493841988740835383398525873081398234103468190138886774741082918048233445110852273996921630168040060399669118767559715446094464964389409303087441374356455455074618525778426046231975744926748927009065926228744928810036045338971962610342172591065186049868543162343069346554043796852199145114397094255302681229708813441518240288345841267797528806274566544359068102651548457771318432773168659522111796112854721379705110051852328402239744492897509814371142338526941682551611276803547942322479745392372874365736870166896953511271874131649917231344188556646534730958040564315200746792889391719515496360487535369595586067199820124480866805305473333011187976530093029339828456061439644373287753077552574930950815378403699347019122312927890375980674394511097572029626636031374136255476557455262518439500891241543638209181857528850439253266661285299778510184100485164676860884476777830961571106797297297281020752302151473124730050870668080989434)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [11419310148911515955226479741719239709822767631,170160413363811540364402269794306052727,9244539956310989255098935606337935201023947088269918360206,33588581500060336878544044622992026,30108635492477640692386,309521022099644417903317668,3109858921119466429900986962597,2967258606755667391509774336198966412638095692742517183382,309521022099644417903711128,20771604159091850724716283287851929,5395030871811904453180395730561138644989624021735795479451,92083704732,2060182498991701489093278454685,1393962748367845812662584252497439267771314,766339125258518418349693129643087976816876020432393141,146230008974524626888741065815195407299,27720594793318656179981543742204943334387788485098094994247440570925044686,479170747667531012628397372091110835770342,94768059367,10884032354509186571883305230816346892091708394,362034305958814495217025367572737816852546702576667385917057127414,27585225991437814779633170419176439,362034305958838443018415915492304723898661905417806593983316087805,213515960350150032488118408624258632212985750066334377392472290862737744581631]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1990010576295999014181408904457436732323843165686951697627556148509362288558565244526316206895819101039984322540415894461952805373232894648283773029593807858258872426374223195052041873029634194950314892976209934572605783530085782218818180868445786849488168780893988167317302886148242390952585305352191869969379546029099054685106326860686566206804093714475688231782043032584356359685265505469052020349658362498868081502168985080475464211410655634438163449379242199148602857229645282429285925354887708228011288613544369720625171517403213088164079245348701799794284665230975763020913998732519867650415273367040474294097963225224549051128254701881144281656664823578114109253167627719439594515657564111439499616159124963053857778048564895250064269911008498469026786066231724384956256362456858087940046819254819669877003862203384261393393997957601420771439017202714148078889974318167042794875135676340180149430813698078792137435958804339739453220803067140819653196232006629155173422970995416486634589896979805013045600564414666932684323073299231832284980489731884698992749851631578379354002476150836434566317196252592852991818987922995172861474771100079397131115232690246906838645061743083855831981051796096602388533493153799703192744579171076534316257842663023289968876816053497117271198893408467784129747821359633395624288477978712452515298650232416606316372733527245994070451912611534126338753740970919179791098462702661394356537167086063915318259725834883151102798431467823293158865031997888426756515841000371497273393086557580683252469527217597718120071758915246145693056159148336473464413481056125055675234982617719267780169585468413720009970688897855048866846653339916375343446551012584335076429190922191882810603276607785217771602490770206889846955778549753306076547315344795760328766230835227212152403012011550714421990686102045172949370365328950715922813393359716069448101159999882983701836053204197396837195333184529171974165340352279248146259964239125106646151131632026439620026234397166642867369917879206050440766156360887676631461587575308158120426257585289054580803453878230086945533396590913131767147140617258629232523745222019461944275122642313439733266702044880370350191253181389028547391309734043984802871499204361519671929052836910784672799643582812936660849689508670403168533285534053410329007736889156530867069493950715073941584330671029683157818487826604956680602358691886058955042945046683527041707296208667520669688445263731103214212074114397624764889864722694650166830270119203399480426170513919117937633658737850051577637123608014669367275442588189788357364428147016575760304371111907045067977368297283910031653409296044380097740044027299016242744741386585033416381729031271900518217201537534726601448796187009873037590991777174345713780713357611452643963482121737340260097527264849398075088073517991358886162982899589359613480749418299872)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [43390171782117936793308871209180026496127426301404710554949008,23302857729633105312929509227302823386805321742350562162759106,23302857729633105312929513215067980004929284254149378048644553,357097791894532018628892912285328439599380498987534154698349729240,89161948653564465988483466203699925825209479615964,357097791796437338236709756904511824129073696497813574129359115775]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 8645557904576422345585448733557790562362732137223348757459856381076551253756776608005180676797571462438888340022806807202455744016854376012801473865091582550426430712547409397695488289492551802984818717423845118118908459685918932851637118007148746808655969263180790602766633451666387319307457637088838606409112981453637681671107693710684809345179735470525246692262907932657231282391547648947603970770871236208035300754235872622099060120403313157198142129976868745429199556451025605346769449411963085329217870124801915806835847420097048941947840093842478649824405996012526151792266066004985155703132014679439711144250171186117328288155864028004654728967375493536258539002865544796759516346215726635535812576484260562020710041386948552920624726997547063742465900441059713804257858043392366898078282828279781062325386222382293178827767814423917984514531238461918550811397752996136535758124826115221804615817301826130286190115286159925484197373463061201755669502277316752434395015271253798225788830471138288331422347002399830109768832357332506082514960739072476919664855931753424956576577577553193266216075133784645615291134771817225056299131397762783358638468644464777905596213732417531191591947891168932019745086485474886358409127701124588242842320331957841358428026975626189484121356123805210505514286091251172564459337427425465810893573740670476406999395210653357945827277961085834613518774597450129689407818396273803499041233565882637697944988908410476650765441470755024963199463269405098184673350283848006257981832962573518640990912544500085735682503723362273249151975106724055681599338254467498543119050295840174241430875506649392911221833835080328558861349827380520864502440596154325329746145176807273572059460159594052430376871458480344914343247012404076493094942413127435557118530072462211530000100301927472209567404078372170632019830056960607384110954215262600604895920246946107557447442459319228432371935255571720432527595730919925694437682852083803852975589714236174546784367767194464513914833798471670484110035846111138387248286508763715305040738532313068208350141982430020515960946425394071821238883103281985729435002358036654483953445542198594466102340229073603772969276770484070994818055130312825349046131324969297102876324723350448697469483141695761168893554601298864798214326958461157914145920105197643906791360395408411223637291230058470855422903625591801234538010893316522871892381609251497729214929500728267747571835563476459553791117612959983132781318617182946884733621115019359210067707101971183955542523884176864737541159092013689531294072096220490879427174410135899692247046375877864220303116368947392326420064623535548962317617433540957625435211350040465671381777825559867843888347448115546027329659598442530946183730257432625782460369854657082006261539034312612123099520090231658550139307634020)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [5709682301696517112872505862560442633046087175,347239639306561728014491635967833152216752195063371577,79292039670364881340384190929591714478275443709768,2416721324433108794108999128941,85080896155065975563353879781588359097,28272734672196786043766999542206349629329312790579481884037347441587640298,2925353342740334193674568391287909938911626814458612573962051139524607]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 8051849368506738181647259084414884416763864652244952426003748585720890438182416028095148913840508946046967329057218066941909716291752405337877985336157002666344155287713803897136395100622709781044318537486148439275241136325050946949042999495309416525298322632077632943379848773765637051430558661301150101011099565705391759434757350622422785631643027929382720553290632771318759502073824031570314325729452682670572401896438153780623147818533127395143454456774538661800499664680063219909430075191719900696627023744296452937902802560991254815769398589820602615835714777347007479637864606113546569454064021757205739133398386341305618242531588799864661223479893775955754045185549714141833042589878634470674628076326234359536678337717610126090953524544282352622178030475949184257243261098466448921998031956317855682843678225112724715261346785715813727717199123627423298737004658515726923834040872912553541972239843651852125274125979805997538875813180073573029467435874495356636113523841413825880065982244217429386526457910388730642744696186096834077828404425976022206261426533900217912852602876395346590385574594231581883262543103363042238950908207395002996029595092296188390230774453446800037803326365134354911853163934988981217758170982752216986042489290964502495783595956332465656787746079207024543044444976590115294403590499287839776074510992707125101414765506296048285779664234911011083889566462063765407749451953570151352612769954635725267349179659483134324980455517686073531064906783480783659459961848681734420462032719273708087427174870591714338605183979995318313561751906509218272770927983976600892527883712571738304471201867273406961395073456743431740040420905041562412233220675989891903456637154123577277550663139026748431449985059603673288166506601759479038298010401281826310338264231624587852089269031166093442262917754634361561872849061165806284881660762974932176150520343378721275464673306058595189534911256208850080891119872217710235015563481152588693700135413532168665960677130548714518852524649342726819906418969275486237426304514030940809259604259197152291428145887021394908431532459318302524029960367560520712567401224239276439002362077007775058255459033164487001584377767667889220709985194021566774153439081088667059155435226461758643680740406528185330851065943130243007169620906193672316644943152008952960768963360421620045513353249029148277947880491408685728101144071153866202675717848894665385776619576147932479413393377317553336014889306481981943055324529051952628282531422600677815743529196944802464440465880186376172876257595730781875820210641404200660633690501584752595878051712692070016393035788903749082384340472851600856526599271210978592861597509079539670627034246923807044756193441080744637120771836812993604946566092465308781156964971053992224956255982661304751961962807074827060026)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [696982703574168036747376076415306046265357,9679155041386842631734661659158637074344204422,85080896363042316620249683705732290755,14273685695107717237237790073166099473943779531,1808323262062455230598091200085814948663683351206738030091611156634813900205447421,233961733647573330970902385238375160066,28640030164499559346984915500554502,357097791992611733244131387805516470474987256061283429190893951398,3763491271455481086040912353703,1631267671980342709267744924294195760932456143665179340100355683375539,14136461705790782121910658988031651829618557583069074492700582039570209204,1685187565314643988857078954468235022279730432510260485062562903873996,2535562346734827658153605880277,2535562346144171509243148294617,170158708690548393374468855187337173496,127327862484608885934466312181985741123647271338343387027529714745008417369051051156167167]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 56675637449450610529815448635088053324197532495383760468115134135571269248527514064828219510015816911473157986184830990572706545821872708693265265543478509801471066857788815655729601107223102211251665338715205661315622748677769989425014289478378270716878554927395041222716759112539226645845212615983822970250503650087641106704709192720548498300368573370039254700694433288074185116846099974009200934462466308451460915769675083937530493979097218484958323602515148658029384109257058415613144170151130797197349484006608863440655916577622819397431218317381788769414943383244281554998140257704117562630639383230333599900866568440733672832281649978381276990691446504142127109445459961003498527913518265349427168928389287370124004275122550776732088357108249131895544569596354036823890337148654819731692230773595572487980891919120322111708073356393948141730790652352941066092083137386598270155110297541369739418060235255523043750044786399481998459275339925787081599124163235941402768574542275726838362385280456342212954982273994174152828549877236613381602219289059095693016701014829632695397214055802294631726060548820111190339434997747947964310630386508205607635669281019254855458870566531712762921224846358193639935198102987402789288117137493375450492053816277908009755756197565828779004681407825240807183028037116003914020841678465499618796582852750191166925558845517611322462352151069042194266939530423388402013773353151365186186368222449517889421649059067156811466568962803024455903428746366207971553874097818418665064448668746411334996280432128050036368049936065568878332260776983174236837528969002959887510407089754997960413572483590594303740305244948474892357393391202752290766187114574123624387799497893147585985536873963693532535325872957043419777486667651007295509301503052777308157899033362623831123602149744323721032602338577121258023319767531517921201295823372944841370278644759933512363721378982936945934433798264836640954179828741414912987413123736821381514694599144466854617107618004415578503852564126498173082737358043158817161575741384224493968986512024729396691217812816900477807244813572275879614959099737377430570378621824168239739179972539249523523447245091575603926169313917046854634208752081745836774730877780153903105710376445159659600285720671465228536101463859597151412376154156929192476839136788759555557139651901012724173694634544684687255028001168683632182017556999618755807930688488581503115290222190416823497152029541973754019392247306712714700443161046818213461882562296190649372041766091202728935159093020231198439451728398661310677139708926488374802484943233665419788831852816264471881037805993893124371348827595913943547063276099386441083458254880125624234695784283617026164326415404451854976446309782211436069966660522693773505228915133263735809296530695495107046469359625177586788427885993008624633464231982)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [261146278368855160199469636,17525230079161642781551471453067893,23303053910022096503075190571410893733573218796598844245793415,85080409565402373894641550811883789051,287123064924720466908360700451771013890,24307782506542427092836656615963070839300602064928368770014034,30921522301159570419899650788365172315099850107303758202177265811384294229,207356877178302268792612305257863364783938504537028357806419991386,27586226269962689948646768565181311,190901028136068078875924842451243689152809884779195667776516250618,383170293067709530887812098700751859925028311600356351]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 108273127758134164419838737054713271458145456544962377696284135298041833803766759134880642565769204762330898306587684261686311363603189155712459808197151849230128998198157105495236758317607832602572258417322209771578237294519286197235139159452456375389558995968846431873508750700609925242778030384504385408453786635229258299933434531463700828596652304184643689439261261425300253030846799898895199588949499658888556370601112690289597113366478573324658088235052136308570673395349134094302045432114265479004509127553392404398009727201498293660412603314930188498728169159994068848551872923898394296108690156908824930820147071973760391729936219119386955451704646293691242209211567783835455497262972400862498164038630452561038212358652817056537426495741695872501758437193734934339122306259128612750443230637181775972539101480624932269175738694284002611045098179440498822182677656690943956067288639538254066563629621654760937157928678883286526509135801294684277317201204071477534665981717586606611917004928998752196956042714954834681143143811200550923985493163630049213508628761542025068578589125947381525769855591871778746132950882500936322290205376544649826468048326901779167199519185974415709244760127251147941922886214117677239383879951509900576347187098824113830034586436980489154547239691402269131254296729555887071565649722339619455443361338793548937436059896652084093418837526008577347315485865799048178252690128714816053836271924935573420256759512599514952987679065875945431846384360289103825438679976674960836124305592406784002023465304790247921273769431599136594839483919658930665902610968932946185612138098854714110679206188336165289608357072539990503676501440535986385629641016127816899988629441918871467271930806497652719878477052872266444972025110816056237883752085166378113527439601347630893759522629315503524303822627300873245221077857285236302898256314213683238982319093411807969579636536230246332948510730726408534116014476832506377843371493681440401797800523325295994484619366134009730603375606374872541420216983288142550602907256503409051731682475350583879809249824060505730427834009818461610960427892982460759504182953366363120890074483795652158811207048079053444376007485486075269525177157857384045678283597870909687354265598972923704827157618519350345744740474968587264613123595753800700429800426249574813268001788866093349629424406847678353519962105554239509434939172561615461745757404558976356930348718405021581737128955676276696874485272620214025041546078113184438909435516614825781884517003733328375984872251154772786089237223539805336638344229270918928202273262116989839197578257671593403476768003253740764995505515516194627063975366647198252759925642785770232979030540869670572715913494303878233485936548435893367234165975876461495145778511301071195277586909508363688762531416483387198586608991953902757829861)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [6277760308491150023132018528247523826049681747081889340447,3525793483219698919150641634350,1938474340153056685617284796918037033409585,288960574339203587943062629,2844587125199175264481963226149416902434940040857216670900,2844649984020336499994840222352991203446480059864927820981,4340533257374548402880937533923495236795943244960017013942,4340551216306667925015996420802719654481688777059105103031,4634613755217754469403655901738497967383821804858910563512,2844587125199353675894715968636223190914007216484636023993,2844587125199353675894715481808864221222497294510769953978,4634613755217754469403655901797925135226801725502609022142,4340374618679324320023681114953328047855574691762139684031,4634637709229902647672798511542171467407649665676107963587,4340374611371503808598853272525638604129023875807204367556,4305962470803561669,25914941301997589277398027965417918562449295501401389569531078,2972677039846907079,25914941316972135365809782402176297653105698474312916775066824,31879288692395890236618,401550519748562118536027646873302295687221766522870709560738962635,27156814112127991045324,31878297830102413663439,34241048387993196059856,37966976633940016343935520402954269908920610389197803093613777,406477995644531168567344924547910177731033468770325523243513535698,17710892081741086612691,3723869935315049448196860075220,2561484574323201016330770262701049045670772858627047523254175749758169,302267466641313578116734170,297431761831604795537120475,261150114426746624975330524,413471373767621662277950685,2480519159246314839824535536331853253656164127126485467939384102247646,222465965307826231103479007,526587172196081202533263282725750979552038872337189469469853408481,2535598632217677814875058527458,2535598628087192530390775520483,2297844012811094458693144173796,3248549315490802066600730975461,2139310312397661472357356461286,35049202261318416316579911195319527,2070083603224962338983527734504,28558890586300848794992708804435177,8519837533566493314430551030537794432140991722,1524572014448781904819577396587118719556843,17525824365341722594201208133278959,28558890605644399850649508184579312,4745241893439011767568235311913716605496787862149917029006425593601265,85080409585238430661429841973366906098,691530872677321210459296418401600739630323,696981374021653709053999154202508603055348,658863766751341904067402171331178494745845,5709682301696517112868875247692440453545352438,696981373615817339213923635121848692038903,11419310151569972006240404144317350303599647992,68697178655777028787478081652660004282267376180473,128621779008942860494481291656733814726587713346810,2480578399218281842613698221686257291535520976250782456384555043118350,3451136479436572082863598941918507705977440509125486865226537586253103,401540878193847371089877299235084076573101723212186628149136186706,34536322565486464949588,81484336727851632778866646382985802779331238944090,4090301396164705704361229639003,111947930972,33950195481651579302202269780959047300592311152522848811736414,32468593693245193641312,32765308862096431930722,37780733498543997508964,303472260372298475667938662,1822363807399419796633300786536,286547592640418585009413482,10385792183276656951541931841314155,144231542195280534395648998597890465132,75110144792879912424015157257841466733,30830500677841897014081954271583598,680641836936118580722173575125834830699887,199040292803337036341423440711756646698707831975649519347891806023986522479985,85080409585238431694609639687687658866,19229903342308632714966078421949811,696978715159825769381882679655331242073460,84416120086088964188185423317154979189,11419097784793466888600653375239019559299603831,2535598632218290407786259176824,309520136601859292814433726,10304424831359697510227923646307775,27666464563740175296339029747850688,22717170333582096533880294559309256,28558900509164714133658722028543464,23302857729631643766674354373711168372654926932877458344107519]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 17315392154926270347832234831222834459098814002287940665553294100157472281443087893303467692452607382715140747836190657889884557210123213829189239591938503370872353606275499694975434875148942350211479478315298155548440608442847714280214057545310248700567908391854914023384554197014779337411611696830560580956055383021516954573269221464815563600051034786482809688415356324803534531599733301953395537882734866769484244402316088420274854352113716017989909378125324840058691450776918672402975130468407323772217609615722647822210306189549538926139870547518117801970504584887296825324412201674731437951603348999960975917370187621842691826930914417229068022465858407640204376221873415679897055004171458772313082780597626124465891856909750223302588023168385262342950799109575769376723993459526118085301425639821742264659325146222619015587184087140934639788655495566682656495326644306652865265850751794151980929987980183844072859271896942960114203584555427529662707862854955559405552364678560852546614283582803643895760006377578819406633130241604664717134657701185509158940567408008845669393483187750879006493194013898428596187759788680706786212910125800633736845053812026030603341874890835858018120184640497029430929109379000815436103399132322931301804312001830292089122262282962645940778355245843389958976056682710036279496420307354991540538789854913209683410966619011956374457260531647302418545032887076868381423721444398754678382437661441169841330148672402978503908154654546095718727782647409770849189575654873068141536914033829359612451166348709475441585404713078029930263627861000240313423591034174607719331687084351097925038919337365733576209204940816399480325763271308903744683637704001790360322504787031891238089792381680597871649861048565646508239806483699611122594830048472290775167833743699107850337500706649391748876832685310132197926783044795921356815987218745846636357701418635760233150499890077540782993539198923049839171120409955730088315947067083163574561087668952190781263880077242904894469009551170095657098693857656726898758579782039520862328969207474856370920469254208776457696365222484951353098999173683349711042335151085178639771200707099408538174688043401067885909846310696632156760498776136404337556050579483254448124488522040062628614384740790667492304534153743499127749983261813143207756516278918272066307929139736319315042647135820973339466182130897410072719025593959491245784799641641387866064075183289670985475478075950372670309770647531007736804308260993527899425483013539838044978440430984628072807628990149097486971820247472615251432128649725059117419621946653981985142832522946061179151568639327068208518998163801891558827558469707700829520061355853168110355938860714924836928660488740764110650324312833522042422623767440461646032482674926492208280592242340575694006488932428130645142320638883513816078004404322845842164313855732962518309802390956086876588299564876165119540024449929605300416153007689237950583779705254537723948205364838456599958227475849819017280636437392717419086209062517812634549519552503564165974123229210236710752930840845028490577948626352570389594689677830171684406052216)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2844587125199175264479969302986476152281783963627136081409,3289320851876984859915901620901894000284820574220398357317650584559106,295005647204031172940553733,691514918939515740540465743231566949801480,20771604154251276929176833787715084,162183340676215143111669282402397380120,3289357052173776844453668262860739531144544329110128168910983401168410,84416120086069619604328332739973504541,2416744296533159259623604248094,3451228637936110242133668379617064566854434529410157803829399789362721,49618552503089086996330190890991138515365379787776546254216739,4129922732009881355041239883300,696982702843496172789981111226475985133095,2372738611545342957882675587065425637429460600704924287180941210279466,288967807390610255246843476,261155132878085723250515627,696982702843813124129796989288870098656949,86599681677824140808476148969511731709579281194683,8544714160725989212588456993402570735344467294945162836361292199233438179237735760978516451647198,234619127048220928224491502469831614219,4129916686052077215054167695117,25842888444302404792171858024032285768540065784316789424785583128223276820,7710886200608944186970916518937280428732461204386591022914205541538037883906183257888,189425375231147869802894231218145615654,295010369642523277441130300,22717170371062338806867943756521325,309521022099574049157308271,143572526677257799496838896751829082090,20771623995146403237001118296858604,25713853295269043583935880092982696679501500885219402907770878,2535569610030743232707168854015]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 69566901798828055454773756587193718989494584650219217469063540070924868361896529747269030070286575835878113458488195676830452920889171318237516705809130112777949621927463843471553930173407763967619109627258700898637061754277287043933723083088831834831226683972905499511323131936487793200224384999911474204231309471732062359334529381195476664518576823632240197504817267490739118151128666780539332523687939384777678344137317013999640677403000767800909743708144731677027078785283037440231384477846493694939765105322079649004080946806398244795340965230457896651130475685136344791595788464982784589093377185761851513019034963725371571422987096968634603861653519174093562334040566871860959883383828352896780874520377046474214964633488374179348673338890967371095923623341016460849977973118735592093309149151049363323155989864495823365064986392697795960745038037369452165330920105655105552075903843384748764661754239846425045251856402527435398038465368458425476352110924859301156057366726174218485065505538962281158155564025743584791825657637602715126408320569678179099238429836502340957992290357439784336076432062185809981674674171189443663233597390555306042781424567470354711211777232272222082932812138336723554369874047405405146264566143031946456451141425958427017011820578232185124315786933486038174526335501061790468926279274495571074939202277385182572731654695933936356202664752395271584201901605647530232175851184007991755645129562591327352610872970734791393182220148446272112781759363130276951073432709301565078068062176087063504767330453190652012412784881025985338397352407917209750543122438011220084434484067270212011407694722668462043290966299303886801384247535882928089033516106372912285599485356909079121323851655956222968489462500427542677285601401776665392474418957997284153105418662054926721289089671630530101773498654900416140121407436567922438198193686649289552981476105622713677788737822791844170246543978304083169390774342773168488811564784353057148945662241483882587570718599637233812694362867932985199904478326744511299577200546768085625496340619017599814618725726092117646875675773678942418236969481665244298803430498370288221038489223195216636480060944161837453225574087497717853273308734501807811654831702057630515929369558157517654897622535470249975968839010684745861985288809062706934899008445684334469819237894366575346865902271489487030206246473007732931307670733539153539867903523112614616975108691772023230372587927510388606647521318872401021398572969507335524336045899909753322152543050349064230232895708029178975598742487190973495156923021751319738051636962939104877897004285232710752328814167336976755058369059742531591140356432927007497526780672782995120655264609711989536372872269863873288647346853429576340988018343750220960189451427892315950145212491108784029937591405582096142941423935232884679468815120856393840216875743624689004710068326793617286465705049328583522779475213685732307337868993908318012584)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [412262447948007033103245317,26946156858497265132763102898620833693059133968120651655040490240977002583,1017766366024558415000062848292608636744325694394884314,1344880994886811948672336857882233263513822,1916614522122050365728239021614737618952506,421298182894702415805904822452833351554820000784158039279208620433,295005055827251350549717480,347239639306539949277339963181004590064144313022538218,13915605822694287672334521026393921823695411651014371956969640952119026175]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2056363118715527478069862231115083574330587557021190227174294313667568236377041871696163827486921707008916925575439913721916500484235142594205671300017993592820334837660286493579832448167175972299926171479862455895670331605796535536328048743688285669202894709109302909851538432751924793060304385105104999492412295239019850453896027946378768642854489387341972617235017164844795777063592627852077106513421920145412219713893009829903582319517189319617561884713862570523625953799853345275066741789458170035638109715220826715822695685451561453911625712992408955210114968896866453968390898491555099933226636727481370429251181107225298454722194336644637484215451075341238842809645096891388939238532589677120807453875703873186536615221225926457127979805813789354640122024962152090164597542965406687099520844285098386891185573934419422243199599894194764515684632748961285268716368996040991029773087901314184979692588067169627272441391473189322974844922441871301546371290253862291700733204810870815945724253727334120356555009362424782526535100022522457191330152620603609902723357206588942954400035078794074275700571341702978807059027510476611352576203106169143949373089764444144085496438932168416476271975443358614601456305480229690950683757613268866650283843993654801091233130513634816739099978744959649813812905069942252658801610634245701679311411357034293104109596453205973384017752255519864076263432464773912093620329407560441756882109511101719197408325257910759685342809165005538735767734483323795335781426482576965405111701301737832398845261686008908256127957512134603646647726900964377433000814591328479906993469321501523031890853341837542218734205790143593243331964629219062357893612910551136369330732200713917586482119040369244388708932066252023522816318927863139855814357232645825019958165615840048340433167313944792713381863400523892847591522159157312553537870653249966973414871492015544843218166211982892177304759626386117404233983597054351324255130990374735129234062377959369111348884885322895280681740794310489462688116266631500030766292801494627750265693325271957658143703842334432603986654114695013856814927893914706485094875756337963065371663049565884009911183992545998979112554574674200821239929647453875261791125568022982993191708100385174001979357833267646394235392861934545656533009714025009232609282496662457846151804310988408909671005666944633753765526044074209122281275558392214079436937230669393516426303218062722139706091994003692490249263248401434038161362548325409511511994202653213433438416900732185191759420217841574164539244359893893129324135319941519835294737976147733897528806568901852827466555371821215209597414293921581223893628359474036946583843398621710570983897229559139006933594441354904987510598933049261342536680990824810053550575008898184063561693317253352240671718565306211235058272334323095161634503977614557603463974)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2844599100379331209057576951096188781964649405350526182137,3065338321371084278444708545936581363358232945941925192556,411425153981469809767196893618956867634926753746589257169073988529,2967258606755667391509774336198961575606633642122174653389,3089858250024938500178442098370986310296132771896862827483,25713853295270140825228363445566907994692705769888980566402047]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 61704608642447017798875213919580131827534745023916220271164465137847414398691665055626907449205765798192378822841619913083152590728513697311022661982505599633507916310594654089251913229547058612640305119309074501256581929006653021465983125541854536830891856570317330330774294634826719800386005578359478859869543974998971299590225663532392626563276555625664766146264359893508401993549186128415959448114956054773606457411540502523798246879930232802417293130004642597871641958045754393911095147325510497282951210929951037246582337611424773465704605089873206834868869367720484040905605346127836360981420004261336277609434661905449386301217401806082219582454304369003613002967614280456036771711441799203998942036047881400984158589225553953650747575505852962295171362416180446896676972147853872718752920655152350102299065491544712342153615482744957434686372161394610863242517190198683641047238882852144941299951566810579750743306815191202995197668096689465179278849222986650430744325223745966118536855044692087246686807822093181376365506754522246465421439944198642638779083175470560813374238769937631684651580227230605842095839687843196036908961657400111162593936005287783121513026464834375178723120167885155805965543848099390322315218817042561577267622461451150124208234036866089947919632972668460123552500981562800143483384744921859107162055084941803477360741869486515548299193028735423009278716944860003704043870270968165574142657715471424212545624525183648566154203083245421340245821039344177118387295057479565923031330372946909872799346641620524388181560270417516596633685581324132366485767120288900347353130449501634782891654665189489710148708393195800379541130940166883044398920394132528371931618284324227608213752033019914310794472425289659664183009762577080395593592768354152834491994571722580953068800135185887526037742995503714852736175274738076572552831381735194886029754113180774254610656969965536859468473370898131646127339877487908014676219480677554350000674027421539149456575282077871907355545551260046509714238969462335725176916475513750748584949414089699480297938753097442868591707499465522219640667398634496945258136099504026807078369618150177129824301197042024641382038902772954114196461027435125785762781482722756813588763894493684704919365229262421914310898794333910308714102814836464012178062971189735765719717094681237370402125155496653812112380309560952965276159095946261073141183340887380988754768464283152444510686572623503243040680812858773115314364581286868391453824159264807462249361198630036003736386177838565302028535937789356056973991152076500956613928604419760918993951390833664363237848998848709119616510093889703568141918756304059525585323892967949143278756005633897397101442480597171285197087728213527777989380575387323630176752136376574329711412051386564190568581100446445135185748807003174678086543039716)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [347239639306561728014491635962996120754701574720840725,2297877869817215028660267410454,2436534405707068896059181261848,295012731402225464567686170,2198845085706867772596064838686,2198847497065253061516075754528,27156273680172707112031,2139382852078620761445294957786,696962762476675882247957647502127163008267,347239639440480534080960810135934124258688817875772691,13357449459699287914552818346857524113353726321689755814648663976130180945429318460748,230931693194456982004688220,362214185394978926969120750064230906259270394758948248,84415389364680806049904431245673784743,76332622458591110614192532225861420839805733566452771488130475,421272469630059054639248751036129611804306914048138981195496678846,304443856311214050640377794976998563844671707644984084681095505369,2844599100379331258058237787711327520690592875525148632552,25513206790932841797824408593869820786269897717938298328573422,1043083779867319569177818192647218254300431061959802423436105124031316785218674749675361920511]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 21182408264147839051686107895429978563193642068042705217859652833622250110930703897602129664294435394486178807644994330133485562678532054047576872299119480384472465328002737529312727943877543829579509140234044038058302098880811814868029265323401694605938202382171907100113612612199138459338905678200616794086571479411367662261346908504590580644539000253835812465430683670360612064991643124937655050471674892073804930905755863159684044418377832583213799913717099812521261691347533317430098032094485764870468657780264047042870963225893891087651166462588837251644361733365494487390344817688858916644701670566154088116391550621395348880225810112781259904247768583410794531911654133211005002779590217533716233519979916140677136767029180329113309599834208101790126514198948126063405612320984653646571242630034860020017572991059293402084165381669557269009735111560699099139151923640337100782218089362187991345853990135894974406610824087504581699510432016152004091018019252548869842470218504781834849513176872620215544671875484911727793630073890041004051772214698205625720406207820105330995713659781576548399834435553732761520011267591299889750087226018618296967797940386514826090730919607217795893536823576549438084104671115949293056270811509332569532990110500470620088912653406608716021268811517471827450127024494224074346923525373351225024135114537826505572520627751870567690545735465589937775997707508608014534163740630037876793852206859710583844861161964251467774123038783270575136346218132777133147162745076953979011133768439716979800294634793932885270552695062253645375032401072787297969592779503994655477287612919413997659588092180263186184099890609107094036057403355019450963982273297410705880403585225389783609193909615639282167969015421638754509879039113000477055971457237566150965241765528908861444206974850130065121302190485679113947313659195266526758624823490759055856535506586681771855545761033802531799603382627698220966631601130193483261275385644089835048124840620618907103592236934685941175444573603676200755492152695291728136712336306869849868755832894688002428325288753506081208901746360378488750710979981918016723643329568854611602188545435472422021535310588258072977870462028414746015479108642448578172555179674662111643867764063228853260559810823720803522741177782004730294725718150707678235845416741547131471777487953195068561943199158007587069072853520514700790389705437832538814870576059583716606370069511442131540312844943037033219936071973578060503484506299320196959185357170159556661121462784999865255168491061461225317372156084719299886654848141343906043848994287991160966503362894707932995148540697440800596322512243555955620523397260145443413781409363728038093812923132868071447146006091563096311006313060251061915595358729497036441525093444172036692541535124671368746301313870684367645413938848572687361338099838385683582175390704070376855289147861981961930495144958784354790)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [347241101120523826572123998953052586722895365856159308,162180744597126237475716571027415819861,5709671412660369955031891015112521970000488022,294996496465969952686630488,1685187567925942830706592229458562299937968655161305207171112097146459,696975387951878086046796524675807601911388,294995610878112840958043743,1712162324737103446811221660144200467908518540808010812918836773906022,2992764729949397678963294062010341964327314878373132028425884891375212,904553889577943595381400942603433313142861336828770138818156183287228039662494916237958178434,1185844892419332258817297780389932266160519234090631508312069932246582106180413066,279811905220483191107787495941193787023,6302358069418670194093484912680733821359773371284140385939,3050424501049698372586425673364,15903231575286415233894889966691991,4313802114630297211153588938317356847900103393766501827706503469524635,2157003091856657940649401379903867960640397513193557095972512232760988,85080896432358496339493670092348057312,222464194294377922935285591,25713853295269775449797251982685684291492995990560207352227736,14929438210477236254827155148400543,1904664089559296638252841754209549080492590139092195324793295380018792221721028517,197483849834375033271548351541055185850217074809532950521179662275,14246876167366097567189719575242205218609524830980110206552270265461106644,2965791617236306657765519158906945729125484507386478306223356918753252,70000367894747064076920941840185595870988589129528521745492078127004761792096103387719958928623822847]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 53232570222782779316208902336001756940421992479610343482341867370344115848361903574553526865026072160734975277783611729062824561740603713554064656999862370173565404475760284847031338123705807029087465151563448261870896749494864441108980575988491719274899381744609181020592695718174973255718852474730169331862118318759547244064997041998092039191403937702802333414582203454057715397933112870077185552374989482586479889146218056372393979385805525722051071680155728834966684578367372064943629219972893645656720803838862506498236679700340724208656010826811585251969722489859806219902275040037080766577850230705773009589986424796604650536215300406952614724367301337472090212699224074963081719710697715662649153293468521966580372868974919277540263571416353188886675478707122632454087737696570714019176696575563507700685149761143153473547914851024941649065478997636061704264712454660789201653279281419082754264315432639838497555006856286380853429886055479341370639425746145707182015484169315152233862774606246163545806748253148883945955723440256025444354398906344899627350176293868202995896876492125477547554057143414139200439236658589194424401934454055579444474746855958499693761166924408504465164400059338710220327523431177062408936027124424899680365673363898025343024142892334454245099694384836288228113444072663500434146122497342257963418001050065107483348759773320243916110829710049994090985197528960825564340978330268487000173933879739059992081262255392087738681014626339263388769096106399348756067659101694971756293890734711972446212637735865126312078170555824788373054209984334798387880474228364990947892097298298127105214481953483772737596840764413017872801402828411226832096655777244194848544156401860902123273249653440928241297717581292593397596072202014817623556772507894320035694014499507054277187119286642166906019742872095830923927615415427540620620299306479819306569384353820030477535622878953101066740465100728873446611281790764118658581588924442386515105176735183035746253200301192894536015434359475779280475524369377602730530885483363215367895296859355015823900011669054608817819320297299308069322941038665065241618264477293680372043764093469416416827199080947877881707564368848508510120884120995193559423227393019867762932904995365548691517313858467125837503886388767425847263668829461512022764460615989487285873884303458752256621579449269055449747423108791763847898502790404627188194386657653712429488615151324024654584079068438886888904857983539741697718386081205217602261115757319087604246440423156675055472056527735695349266543366895750567954603877403943183669016571879956750608504908404607583328143704014414626847171145652750048314306403660360023602014035060141004858323669337701190996595362982562562889764966677468371985600599725475681991665874947665679022669213312204461726930690750273970206480981812279531261614325685998525073754332287809753613380000732287923904739838620513524145268507072)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [347239639306539949277339963181004590046127715489802681,222460947379181793110845892,14136461712377621386028579234291789921200286665157218289475129948842355175,14814213986670047644423680758364609647685839044378393548502653451761662778324269263358,295005055755220156603394559]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 751797762973194021930274186304162045183529803945568184162186546627816135767765137177937171935031133626639060296874868873917171238329490645162588069329630206385913575022594926232150296695067580347571255090145092072557781840012572422530850238529083308565591966230730054997836327310287512858312557226439630012398669661394469101192342081875984592749585067005223070573485091200222198119901418888526057588621848962611184244152029882193497821710746751103556613033749380354082700317466910853236432408828007455971848852257910857114854582618278556768063254565568876158434204798798791016529647268484316817992309463398457189515085284185621080313161528215818713063057590138132634968125259344511596323904375855487278220394472195566234467686312216730372101167736347328949167719570544487575311208694853473848777789414347806053395318642147278539561754278648490325339079056017686321548448390882703949390097565007294743830954354644828424272097611044499181962597112971032777537330130254910465483564900978422788633846081247243133441226989025774739411631024419402143630619299264310699073652936431637470556623679225142968898639055866333658195496104407124653863897513452607779437961637340218555927026484288302989826188245005406298423819837929693956287963788484820595055031815503001906936396876267354184037920825083883261283259581119294862116811466671566035940207294370596768338993785682594559940301246710039014638166083759278139996258310516975929623131566707674276800597858599038764624915289383068941713327867035036608826361692580442264811256999360927084792620955661233598504961901363889112492225741044429859399769961536260822810400153618395932414309239468913561635748375300376834039529736626457254259172506255277330009642665978335715334024371868590204383759031560416415748455328157972430832285662095692100666349245020523335499769875513619898628565767819683480685209927935320498512841311331859147330347965343909306764939684219033257361952846006254438783022016148020552333488950995820508050059850629278160606594002155679110111000324485144885046180958640350280557293200766907904542752185859834162657391800551584280774731347693593120320557608289760388936031325193795319517882441228049438459443130107717843827145211587704331799555512386637560384076597051588520393915904296099805753952741638394720155997528725570414677349152692067994753728881157774180147062792462006342788900970457409799207063388057063273578491858495728353369060309210451026009956146891179126638644737260045983511522942905662400091839733827908877936982140146248639684458640697298285047909117024902560857004726590191632539927980538941631336142004446558700668651018300292209235134943875171200481502147320150498725497367739576408372077817689338328956402041272685842947128408944283131964044190206335103019664835281595947956664184960229592750349849203971482062918651191185)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [25512986039737401665354506721954384878805838853042488134462040,880090065169713117196035980776781875425255837808235626397763688955851830778642532815835097781,3451286242650447399474423058915826242341905874027568578197244579834553,421286932808151038562806136517450831986735996601880820167599581934,383166272867754751204488775826051539629055644671798127,2965799845563150842038977314333282562793598080984252307084098287561667,12810881522011451870045213798871112734605535370631710482279225563539893198,23302857735627088903032881467374751367361246851046711249988561,2965799845563150791153874495063912522852478970493090720268268027374574,24295832334853331281132539863518969896811257825908955862129068883262958591]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47493484113141547914050476285802969082120429481572194183186066577772509385190781965104084263475174724081480420369849247713042824841155686344189396214782418843555671572412012070257119051886365262723273908831321113103852978969771427649480677002368418127144863979282161009307766497970959524577317635476549009320461266590021359542011479512403594055231200478258256483520138049042166557390071993885759321714031022164744479040739864020636216234754029903013304840510504539418693829203973430714527321184591875424764138915165093526247118331591880335429725690580665990135027047875439148530441634685565444614077573910938543553850107037659982189995449144874670293014028870921624943484160107476893700371822848058452785269182489648426064838588266460682951890062518122666844567965284848962912453936186677047187299461982893763018777117074356656395441129864624489606863712404451466250503614635433000585523574994642440930221900690675032040099134388377250739959293717632778002362567890963918377548396272767680827569363096432060674552936614822531981813570826250847501757618938056199617165291864345234804867248609189226413040956331210264414788467617892056277067191653821808004401205898418958167915660455866764794991834503328611565103080098473492753181906988291568173774369118570544811102566038383199726594938724593077650334926754520592432611291060677799427346683852783527012304316480887201714712977379642615372682281153522167897458673792130136261707065979807765887736662248450933931711178394227838895563196978630739665997227152119846108456302987526814919766963371925365896261522198206248049461005684725383084777436483855142280513026854898986097740164964934463592561460580078701763530770520493997867894425861005984293467037419958691764375953423464577176210008575993904829409050010756886011476975584254422999741709261659071606150695910484859685312188369803625920478167306297422151922981154446974928344878509339208913686480140650775567732628615494461885850428057794438318388481388759342078689969826237127247946924009927160469954536541451041877746284428442875960438255197752534399912616793671478998024665717569297484888070091871229740578424346677057486096319209976308457034775654832739247279720738022191144044567301099769032075600874424664974585953830503021555563268543374755683350868877231013158449614171865485236657770108817745189367359053059428762070455824301572859947118210099943295450721679807328924501464662642917668609846794747024182590698072685485065655293201927997490684633073237651663299479989949824024885870203942209440076739087089777250222691486568740826009355510254441252723899114561814343208192751587022123499866273872667159455321668718233023885292173338456424050968606883949352705987794550685268436694755733313599415903916007919338668045865690984990238474934624592436419423933516267000094037013805888374)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [374186806807993683675045336213842696756289595127754017,2942738679563627131874598416127546685134702007759349083510,2942738678101813175220558654499572044082727532876505148889,5296663810262553619724239965434995366544997419112416800248,421295974066155085287649933211874461386754155275949160919789628927]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 458447715340943853805644190476404622943549956684898344325830678665667245858293936944199530748447879712534864249261335920939218442263410724567282693760963607110357879521072388430985963560463267642769466730863956205553579623356876130809765969618446859306672032088679360635412834371136144912476024255618221149311845362838301435038105695139674007175387388955194605866203002073498648171982525255187461579822820434656168446994484082647864835288831664348289045474373212061584520002862107142356374775086656592012230055229934164198492086040599984487710003713716053872284565199291382207413248578068550947092322309650501704556926016889173759298678542846991737150555798175872749818059943886490891569827665080805790052521447196622985629062256349709414346487676167717877787589938315317271003343014944845836092257324267290136740707644294331503836935494574745434602091072460737954184178956533110359958361625021897810358895289495870903839999278629567809799573636995502682630108121875860177816036502157387985073671253950713233369268292936217916811525250455642270560679180767367231869017657633332538916866073867757441801602151426976427721658677450945689607304982900454054243358360542033480214091531044170602675799027486028577516271257996052647821018974425909599264036571703179410162829246179252280776717898994115214575570906940008053472671741756846235764137525592129035304520914793404841736033762266545457895043583366521113817583486253403210816052551147136580343314305051899377790109141846169909616187784317403406865181861199516652227308795625530607152630754487821786554120164661267649176180586712201742959771597297052997095062073394610439618790396950731039385246696011829952863293988898053867295519705207874692573859139087999236390281296593658696304981886442372638859342287343029186499396025932558318674942130021346871478262866057407535747381336116297750626375430781585595226036862035460451526127076142761137948294195005043331736023945079034917041482631341527259492904538167263091649263410214609758826787609252554117279064499205363281057365499893790930255772087206037290618800423162611962421850593539897368450819113492141842874184751741301215311377995595154319498003943115984595192183842813388159117033690328892504861577760636011146663470730828125713917826219826851150309701317919937189246329420518453685173454378566316849415270709323206389676399937300961022073553378120370467447306416968639813657173801681095474485488074954013316263080020583621608520153014632375961903862156993577322624809974116390172308214902255853006969914900241212972284583808345502495124015822140398351463664387057175216642361705824040324352037737129586065331637585142597715203709403852493772604336519420237963174746913458298684181286867173866308215534451129736662128021536255414316958504)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [5174273838200270373781620907500454632967761648]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 241 s47 28160 (Replay.Compact.unpack 241 28160 4251395547568153109353999311149737649037481301951879663955909333776248423345911142818237644749378283797127527877287776161213480738329273528137824508638311271529199566416988536522496198924800098221413574589212192245945873640796704952003733892277872791457916947697911884828959418472600871613154734712719255696925953582670991176835438212247956161266232408897387742308461473340088601984992196840049694095265434990881550826201312025851866174846253210512902374868738111644530793231857043758394714609367163445321401202488942514727577239199229110179675635616573887889800823639392839881488389932672436699568094713535546045511613239566103765564216198388100297773766556997213265940656977412359263493518884271829274212664853225097089256370268699742215493596932084584999372353992164522954881394942530897485258490466437973895316531941434144034081818372097666604352664318626102105370676558032865440950921102493802096478471365662084018118747208021296957597732533790187223840935034206496157123950483848407294228802226002773611258469050018028835602501410417853863022098326571509246178697591054000250702069148606245974569196003523020597998177350614271298866091261517867953181391350607454029270284361657426664191691966177716660017403446473507122461968427855661399642750687388743147375674430968978816050923760670246161839728848582530982622677834271348773857401172)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83076754727003027155132005576343552 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28400
  rw [show get s48 28400 = 83076754727003027155132005576343552 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have bit2 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 2 = false := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 10 = false := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (83076754727003027155132005576343552 : Nat).testBit i → i=19 ∨ i=20 ∨ i=31 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=59 ∨ i=60 ∨ i=85 ∨ i=92 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83076754727003027155132005576343552 : Nat) < 2^k := lt_of_lt_of_le (show (83076754727003027155132005576343552 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83076754727003027155132005576343552 : Nat).testBit i.val → i.val=19 ∨ i.val=20 ∨ i.val=31 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=59 ∨ i.val=60 ∨ i.val=85 ∨ i.val=92 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
