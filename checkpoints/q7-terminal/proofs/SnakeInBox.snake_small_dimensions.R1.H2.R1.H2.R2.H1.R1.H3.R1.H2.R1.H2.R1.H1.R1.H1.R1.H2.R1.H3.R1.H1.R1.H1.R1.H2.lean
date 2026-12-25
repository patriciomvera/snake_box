import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,332092513292301,340888606314510,340889143185423,393665701318672,464034445496337,393666775060498,464035519238163,2911758290802637288882579902484,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,389272487235612,406864673280029,371679226531870,512417789546527,406866820894752,389272486318113,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,384874976874539,525613539889196,420060422705197,525617834987566,525613538971695,406868431835184,420063108370481,406868430917682,543208410681395,420062571368500,402469310664757,420062570450998,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,239714206650431,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,521227842523205,486039173369926,521223545458759,208928418009160,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,455251237245007,525626425970768,490437756817489,525622128906322,490441517404243,486042933760084,552014168559701,486042931925078,490440980271191,552014705430616,490440978436185,261713567125594,512434434576475,525629111111772,543221297156189,512434433658974,508035313406047,525628573192288,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,33021399144,31409672297,31408623722,33021464683,31947067500,31946543213,31945494638,33020809327,33020285040,33019236465,26577834098,26576785523,22281818228,3664450022650534889795930886261,66311590006,67385331831,65774129272,65773604985,65772556410,67385397371,66311000188,66310475901,66309427326,67384742015,67384217728,67383169153,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538817880297623,279308438048920,266113760596121,279307900129434,279307899080859,560817778692252,547623101763741,547623101239454,547623100190879,560817241297056,560817240772769,560817239724194,543220759761059,279309511921828,274910928015525,274910927491238,274910926442663,279308972953768,560818852565161,556420268658858,556420268134571,556420267085996,560818315169965,560818314645678,560818313597103,552017925607600,3723878398533908750322635641010,398064284766392,398065358508222,468440545136836,30506893365331175986269552153202888,454574999821002989960433866,468433028944080,3723878398533656513547049144529,3763492480381300689685440237778,36011917996005155180758,28883389355891336869634975299932375,345287726633181,111413072094,102286266591,36750057930947762262243,113023029476,102285611237,86176993511,468434102685933,111950074094,102285480175,3496097431895766654288593293552,111412809969,28884102420234740509192335382581509,32470161148251430588679,308312981921943310526550280,42789360164889935380605792299981113098251710593610454708261168,295005647095979992025796913,696981373615926283982748220930853237166387,3525793483219698919142050631990,1938453072505124126963317885607733932200247,250568889313218673551303019961871634747,3723878398533872666546276143441,3723878398533872686337485443410,101210689875,33207976841616005435734,4100212171066779974075084869977,2828570663971066203,112486027630,101211738479,3733781915305948501027127824752,11151728447728343269381988608708802159084147068,28558900489821163078034899139006845,28558900489821163059899554081837438,3477198968457204095,20284875877634163164006128634532229,3763492480381300689685441286534,110875087240,94768959881,696976719776319439693567222224401157886349,3723986006510153318634271969683,27747505070471363116819264557584789,27747901236672704834013159349850518,3763492480381300689674971222423,409051883999640,3763562598521722343127789736345,252568979091303194586183087567119716762,16949764273098238051742470418896503136633885087,350532849834154884256208829357959402858303086244703345276965884413,5223346499117536678998996032327586234446600041810941809151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 8156770997901155643016607788796453444377107803831957494127764849074708679270511943807981380109171796433518106162635953141804792811464710075527043293032325047207388487378364278078602215400505192400396195229565213209339719300916900686345349279405346171332655280652921244053496773929435095403206947847194581082814872669425980144623176051033089920732799203647695980424587789337352238264036624596649082235303001371141287373191789848786839233446239525598370157861449743408934555978178776157384208863544965123631121113112338215050356148216860002319852998101317211239423793881707675150459243290185388677995866839007188729367491934740420647122117502677372370010277349285561114905158062798215084243968262899746470734919523235735088913143000808769400166803840755413597735136376060944949095616019972336613758907359315098772074050770575415463363690686131850873487540246026852576012150767806444325364429580613898204976611177310884624765810310379855911234945109231102331079183136093051725221825058943650010142614764276601836622829174411131342936785490384900770519945770982380823266633302383160944021352902876853248268252445453128473884416868111693874830518611787149594259010396116030990700607759790821032315226328454789715934548964871603601682491255185088682477458608772041232282869840526446924310791394846287838962542982075445921358982949552929779275083041370326062979125589108111241300601256922803693028968309306775156518405683498980928029506660308839557424378585451485280303231086677579317756277456957930389760755623248450006849985423050864037223142719458674051098243595781503119359693272263154430909006200669126307524517799133656409409766093914851021436143740323851309705003567975563419124731611081864240658542863158588071967265061188635180621189376252817555976971065972857825747242574563091595251328104830397690222827674110291152263937410489010475227754715353342572164940855146626163042941373420776471092164146849730656570708912351881951199021323643169948160644514041180142563030960177091540401197120484782547883076959436025742784446448914757143233977626904303197107001191480362456509842143992509243000867553976492344949723434075788172883793312201143400635430914208843488491829453776566842579447287530037401035041273369073113113875095675612261668809353789511753551418552267175656821201803504232551657052520176132530078781527484018137170255057330207853749501119866288384980740549742494929625200053185476265639960526518196333243907911124451203002603942260812826510936747830526993644845248236515535609236743173864781499169464547464634997594813810804330858138941110829922439853159172448849749902759389019975910334460330521386772502191495575377156985719135756873725934142827091496474797544460195440378266670144571712598084468400262209701081783951434758344417299758992558338025438460967628189023414606696321572793693533476040716614412345489130614486480326994673396495633931559245148854395323606065815816199277480724048515670094546131416658618774655460707594314831138703683823135653948064698583767079778588416898219444451212689206005827581316522887020969611380007265822862298600064836045458941976291601520377200521636325236904993957911998624791655552264800080740789333057460550647590408450007668208420025490704162821517176642172338397617548119768068433088705044891124783697242605732237141090612769494786585837999104153153425943904524844623756394181542846665390557261283428977217705496169152474239787443971065498837822284165476049300134798507811881144795695194161660469602118941361962756301043032429616587188355726525025922022693483851804797662496462263517021835900732694201846154298646542190185098121988659565349916718726325785169287580320759202737141314339874201171078592282980182947318992898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [5223346499117536678998996032327586233708658205870795624969,32470107067667943395851,3909597323735077395,3723985993964926163634930586133,3909592900726428187,111412285980,696981372966780231897218115857675073884701,696982703574168056091517481936670884893217,11151728447728343269381986394721140575955849765,1911606726309908463647973577255,42789360236729683924893633046981225062423565459036173021221538,3763492480381300689683561157283,162183665868291610893845926274540933817,5223331519821880265242261633210814516344918997304179528462,10705577402895226992347561985749063910454366992,2228558062140731386156382589754,309521907741522755330184014,3763492480381354750475570647887,85080571636512317136627024050283909969,2466237714718169757560147809106,257530126738967899341624149,2535602259293131206185735328598,42789630000853533793219478891716983663805588465995592439436136,2468265072335000426,5223331519090638715844908758972964758745103512328401949591,3855294611787322264,28558900489820572764194748761084825,301055737060873274921718683,2828570663970149278,37339615071783410504610,3109858921857354220447923508134,3369037809532736423,3410844679555865415138381173752281458099554781399226589625433753195480,416362875137610355536993259919380346760682141755151953527214740464,2179001770663443881926211048434,2179001770368223919152820294644,1377629194593242752040223010466242175210495]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 274121833720380052630291325987695186347658018490909474970067162783332853293739790490602403693398884169788753974472304059910221487503250808597129894527384062066914315849800945594782136959325249893193707331307389509826021976812759116164828801561552502299197432465683366542305262045701872585291784469208633256824873416703359688284243976932262884311979864489196830736616187243517713188670379033622131845973665351357269090020780723166880283516489589889218198635998725692912579771285829970393695944918980698539715434871922618266024384348962696368869957505447690429495720964907792620372414118424794015344072664464025369100731258160964570279579750497875409369837220112209462152299398115551089418706358702844496658875607312300040266748928453077176652520475044549010611576547194494619731068316429119772681216870143461706192288010043029937544100214920897704744859132587143855986331554702338674110845896451329628359427385634061664384714977336927268701980093653355742168555806185352541653902669378130702292295001815485892480546081850604386351022075629391635394166485581428967468798071118114804466879392042954427026234735191779220998721459259115944547597038888776060753729617525847372933238434291228199825700008268013485692021870551499349165829266519497816090802739846912786084933933199834682522332541174140279814070108818577183203429402143213301819703849904915605279345759641446238480244750990346562128435572213744402819164048492243650498674934908075552451559066989068473809387602527793305840125621815787061744474471431333499089816885640328601209701619551587960661934329824465806076273117748877759518160461079358858410936465391186916485819245654906474917626934017691419578517551077822782133444866355731227497250706004540361909956643042407313368324687181664331974178631604683255075811463359198911914654349314131774810477151771737736889924063800528799453658778213965211046461535611021557871075880563714941302479826148072486870199449966706209228608224442158144297401391144322347293473926345907742491630937437820934307897729567139188030874336995237718881849622479124286612881241879632043837278956696588541378011087484252065116676319116788404198340816266414890785118032437110607069447145430484006100257740956540224784003622308244633496911844419529806356745061132719354356140736475400665800706782571745922788734679434196578262804861575304110690343060134164795694204490294526380991615799329109203953082111015748340292489352080411444267756686064095278889107227102568686167443872823919453652985098086571376916024949432762482608754781408196742441438601404646441650095872936624067330619866582396747109475126355628944804722960700056808729935218696813089842656473863477616129613272310528570850272013354642369172511843899019652607948903968661507059161318938609966597899104375789302227169357114548774166937623687454560298200430841940910563551956548308495881185450427534862362815260930637926290606767669240517128405725171223740753577121692803155904501)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [637613710826493975890795938240531744686153377906267242,3603145811899356267,25962752096817538851023880478266477,295005647204097169408267377,11285489340842026963568482974810723960429843692,33207976830610420045039,30992789678531565498054730271528178,39195907318,29517817253581004346615,29517817271173190391032,29517817271175069603065,30108185121534821668090,3134852824983639292,3711313577287062782,3711348761659151616,3711348765417248002,26861305980577678693635,31583672463447323907332,31584104822205959607557,31584104822205691008262,27451601799733551109383,32173968282603196323080,32174472690159508329737,33650104160455031428362,33649960036470056162571,33650104151658132018444,43388579648772437710094,4143711926126646544,3351060798986622226,4215751927441757460,4215778315720824086,4215778316257695000,129756600833305,116561923380506,129757137704219,129756062913820,402469848454429,411265941476638,398071264023839,411266478347552,411265403557153,27452034198080779261218,33650680691584670012707,33650536567599693698340,33650680691583862576421,3855534333513405735,4143764709665117481,4143782301851161899,4143782303461774637,48701314078768254817583,4215848693592888625,191337842971954,186939257492787,472847183615284,481643276637493,468448598136118,481643813508407,472846644647224,481642737669433,32174977212080062010682,508035851195707,516832481088828,4215875087778288958,20771713134087215073809799312282945,2047375332365407694500056957029581749097795,3109936301521524854325854934340,4486062474086585669,30992789678531565876379095108883782,409780054101425289357420254657293197749889718538160708276448269659,93547479530522019664624067250888598668719336363359,3763488852275532137509664200032,2069153403604909313644324564816465576990049,2535609513438380711120368276834,2476177509891185314930331719016,2535609505025602480425011156330,2386981745581888718978416481647,101211411824,49017005383795962827627386633147289698786553610229929981252993,111411238275,102284432772,146230333483212245243601832639456515462,5709469946223156043013043959928746906203985304,22717170371062338806867943487706521,26947383682535592898312337913000313148822581520397860824059008929202443722,37581195476221215469774470787995926089979669045796925573639950682460152820514905593422114930208716807804165920255]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1766427539737543074345297613780393875930689307607209037387562254924105385398719915229069087296530361130132376712739408338156208898674646605165070098195432368551193436076657380613588924436283934475243297657936362891035149258898595766295341759660316973206271597905980923600642719268734931087892024672541814279116878469843575325204675052707408468213645749314305233994136400483464888230045753925651450178746891134955341854570231363824519125036733011673544002607886298693373043946680228156389887573617062158887324904231058020856679243906989995214126361579167045912008898713488096350027316898490530520940809634278163972892866078076557486924115375812053437224247442988752857573100786029088015984734149989432487088507453420994852667868442980459995659555046094224867228636656023482647351092181920100045676083343002228451500470283040536641760677326057738454092033121255933692403671948596569581917348026887166982902656541428956367236310710611139117972817383708108766541795705014913541930058208853424886620718287466492866461788905705526517818875564566225098965888212344528925858031806239420374255028685219547154311206203453942814529427751963778386178789700614171100508315036917162532207302905570150686058296081400092002487820055111484372161394217005804700812034793127495389755303285737772144397474243728294419946268133010143292223764744728534179300235145358077454343726432271594482750156408259925986127715446733685707498679696704298317410893118755478528712524592169667046557027004636870745716169038105797907932295991668624080957590925949992080716636220762787261008829787052982874624293477472283836293433636454253948829008025745307792645629480608051710976311918779853210807719497280194634593234065763081012297660952101925166055275460018899647318626003538889395038248207850573805650040565870116383444863119915980764972213741936427031471239993059953367040523219250220430181370816149954828832480695872975066477470080908554644141532551879733662466310459577050205966236056434115334634549649646106302009915393368051901340012875979589319999346521454698727847613927817220544136991115640505476370740796045403962340200894735624895956493892381280636821336926820938726428611310461801736561161522077203529633585710448286523088553073607749645472907112565098551296681457636069956391249054449477866087672290265749760418898195867566599926178960601511669499445208913939963547962134860958343963835342787169169049609537358603858169668566702976642561454358761764646593101292776277846320908270031494639396707833894698919858401805676733439733116936110467432872832136996216999410972852949059232590358348960943830019490720528075350512982204168269867708531077190649142470251528727920433007080010894804515699240577698550292628853429496315974565438716080538087493893933744387877827390254834857238099346945521225754681182559899327138960714096202112880719975098607628162379522533060892662428885654171053144830108205328119652298650308322154308021472826634612896167273741751716120262306766063598680659643259031740117824650489374627737022818217218504128857296118170416902827129337697446075043730)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1053715655224404656260171102906525287379524951521138201,212794558696984766614902298,401547308005922918532522605742806398050437164636696308441003169367,37635699906033354151513,92082574939,32027385062549857801842,2416692306082340262381890442867,49017005371816762159305233112638508333071782974599570286810844,301058098604396090381244125,1393966071681323238699775541481266995042020,2466271564641497293737410828006,20771713129250330392972684065052394,4169522296563682141103287572204,3773381483992414502928971339502,3050424501049752422387882792687,2466271564641623431916009690864,419653684047074223209553838654693453721373265296306100997473834748,301058098604371898172446461,2535609513438380746304740890366,28558900489821458297997672529565452,301058541002038669656856433,7847140514837791645316033302692898682260385391293930411897,1938453072505124126963317885607733932496762,28558900489821458297997672529565563,3763492480381030438512956446589,459410703171527897864083327,3763492480381300654490598872960,2069121502376488532259658396730630276781953,30506893365320403033687306220083158,3169357424292756897252252850135,8631972789051608322764595488724853165201670619470664570842,10385851615283155049269660640614367,393640733710305,249912470448704741061580530212209956835,401551526414499422580472608514268075094108806265189118443575154677,28272990839434265081322893602584887193248862318887860473094423132107085823]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 19194338189510330543467397548935106198044873380157980392758960347231881305390080314868179918646379180532005840260547242996582872147658129438937193173400899576733126946994565430303128414306923133764427518931324542251028347400914573659029628335347581204854175461186629689288963407946395705352876036908031809194309956938146974917781855148877611771235642252620277238667660082413413680878228134790608461779364448438423991483533654427514271058462519088239324731948467904308338290616303040201104212692661900325671000017554288362546120314069400515028070903987773616243171847508092245166845249723655174551830129550058171768954031876800491467471862016679786378072375099639185688668693148870312845975991064220383035235084359973571606475709187871058228341441226466647756380854268652477095347764290597651191973671503281024748141959361473496453050828892743793277050766591156338141850894669559524142739951135459826567119888818104334076453026502676563583651671737993658033247778397515644038794227901179583706819345799086297164120180724559336121976348428841501001206885063134320440610067708237168146382872767803830774819642238005648550885959317649433927377355216831510562523896659483389201407990152625576667073501386952151742149166103259799604795261758538200143855176114605861200480877593165386646846448665830465582202949787993791650789788272745792877057041816595699242798026909180895618876298085267913719238941138321840378392382535117417619864623675837798963966890072238278593867173858327528539649614569048316665287421038968423954503652348441900255510650708124114714022488661704746075699771479928716641548896724117804889954593677056417442257930897061291045405428865401667643099378604170127121855485491636333436177530286903927586800235382052815499406871042648900164150061396274402806629770451506584335952806517855556136476522158374692335383881487128766923628495630695006167224411307630633125569699728203027771421905894525955102043158644494030466150206856997752148942749207272112562214014867383491921620205187797111835934844334115782004651247374958534127962427708478122153392800820477817585835947439332539030792363132586652188248112586898316598575652213698798672884788309520751566387013375735489338787086460118217638474862988674415100299087354115030430364659976878105510945481560556203962627275182198577877183114769458603651916441754006437220737139108789183490496202576449544595896991225734638021294618595293407122799620015961375668697579234045158656950558867759685319236228790565675612616877077578053496633694271759973351925536671722374541864011602866525802027715436520421304759197125565661449166170967145736614067459951003699046480867543927110545393014389431329093640697489619209619871406923777390382531405060888540251547950514588562756784957228837909171142177996124384083467224987016946247560926159313312168897098290809704276664910654510551259308786994418947465964480836697821004486936061)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [30506893365320402961618717065877584,745383749050159555478813810957275983949677660618397796,19554352559233979247999911381571686,547623098325098,4060598090105047969224826230894,3981650504696469754,275160580959274943604685319674409392380,295005647258146966304594218,2476113429001218344078231378220,251482546378110312668207405,28558900526089675608296515823442222,272039746142385536235870525,113023686974,3496097431305398786334775843135,26615735857470217368373908220725567459778474271611784911420824641648695617,468448596138306,2416686261453242209024809802051,278080538119499985328544069,2386998669362771676685198956870,2846466286233033031,8608964318364792093695503382267157236914362705,36750256177291491481938,46773717312046046712997605638513705534516770937176,309522645467146318597036380,3793203032468739777818262509918,1709724840527343379986451813412339027089765,1137534236876143166746162554587711680593435369649477999,85080165988320243955554520523034368368,696982703574227489305465317472948042209656,2109658994280714175353414523261,1388496958548881500465190639003944322734465,20771653702083816029053481523878274,730407739898835033813342467221029647351199444205410753,2109658994280588074563848149442,77833704934866114232696258289941956480918420625878,2069121502376488532262019579972065099389400,3050424501049698372590720621017,733411126521987719570601106382350935963865843367516650,1251216771364976938559632833167245903290452462579522036,20284846161028591721209543445682681,3763492480381300654490599135738,4248716608564269051576838265340,2109686799574709409410655754751]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 18909337787043822667531204842611316557090299410852688493101955204415225195451249947709378390991054999836172026031817946814228525659657618608925356072900463591491470177309086937252727701280108980288131022833039661349738611878329612303224487554628262253795610583636053142600899016141703525730806258638838605293534333910872781720272186833289485381070873638201088999913570993016266756858113934204655880531639057743219315653649439583023966367789181452790917196278754130074333086021218596603606530487433475174413668423296417027937917169597996467609016635553102190999291041255791330689832443126164088484643947848373686004909227490840344796350090429285480679852847720057814910652596157895909258314130456688577238572385329832090240143504317414936347938474900669898207712745425564115993769956370695856960368029316259662785735825005716449518158461307487057828582414875978658427190945199282139242915955591364681079861925785972238793988802302944588236148595743795807966937964631298710661674232326349888819833982363631075782138533143333333288769403083883144611795077419066517569963260067139927663178817897622122503500893537550309428614037897668677677999213916986298420294384328035619710647176396535611297632522209041840124352113472422902893717293305126212847049633247040948847392919066569416854293211128158232104131004359283525735957734086292084960256739889391460187260695876533407358541519892043965711490876227368838135272958188283349036818050453264287494046725587562612994381096802974584467715488495691116525072356575042071450113996444683219567307016906051115914752430232705785924043899402092781761419375952913388145319518139178391987467313824130679265242934221006160443378576858110523187619321054416388929803120370540520537031426299093433465532104261216077199877780375361477574747244516528048263408625791473656305951655272376835957983630526117424902864748789091016404585530232476227111346830223974831444055379405936311591406947269337764764914733806188296657369117512895241054305998347322929378321356681930080024208848734914921743789928382728482925726013838504406847185136873030488017253896615803041967491121083606909062485576888894696733009605651241487301281405818068451421148685247631777380816999486310600616913877308706178045980611854476885994306607923945670835738905911517934705173931877967984478429673890992154548033392037421326466571435156613071359108615808527911250168851617161479766374605980633748162896873955206043725774859776639276827042333962243105984642716101719696206329583356212152529142942068096048366192081414176775066810217485801609893088195146994958724448006268350663386588062143922070099664765649317790313094816711015062390395681233455660684955654054356702957635067265649625192788702241343265435652402741737435373935391494256894509826302127546917591070481630937939655211253676359459513388018710369450499896984613012560220290204246104057526820915329069378857149797587085420638086502247337882511885554646307052029)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3405101791461775873,22717170371062338806881139237853698,4233764126655847087,4630230433353636528,77833704934874751942712094710427032894081289788232,297428516934245611226209097,3302943990736402203067935376760104524517211508753601832700218593352543,295010370129103360006691681,3733781915305984529824146791266,44196019524696080702415056690032286708775170746324540124142460,20771713134087215127826616226356093,166173703189637101787670385428721015681,309521907705489559727774594,48414403605216717802740477055629698919193816138379639149665191,209168371443811052172975018,396610794333890454909751182702071276347974697591242184663274986490,110339333115,3119755196439147967406891867133,110874172414,20690533973234595540424794495196159]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 261188561796419070981601473491785223634557880288422019579451192967192761487670838116161434509983059872914918370145495345588191096486517525426552947850061562195302335369578156085618630026340400023640214587702302653773310788316471308303239437279654887756610017663863964937565750760618827921841604166728509655814992637871926432972078923694696354461279639743585431868025737806878244857194697131464423702604838984976789329369627006698879933500825212458405090553114845940527244389767703982981255416862233884305462584611363587025672977021894476564616061688299916234800313137020197630907460488781559705650228984118350979658596316602759484361932378767720487889315923659828571621502308194027630851707056062580095413584798139864411152844778479772664614967892264999191912008185237613470975402977968906751164796012551310845428976139845516279402689054873040400702663550325218643220434039266247491265692220723277481853314862665735856365836702308213675799621381190829812849510601065035117008143436726478724755268555099782305885960103593310403507020378572699935181506923733608053721687315722623441060641812508337221216706932208473624173019890319897630428145272272861345581829436068866959649719523741065147693318496005090467135352569091969823174604184124229397142170476926131095825906386249960561831778809617669812953650838982278475940519975804553251189189706723134634061607811419621462860857597802475820884247605853269524518765119685209790069047651375775876044424597697575557899709560199859093123735107097197264061808698877035718180873600678871820417287174321266074360066039593418400391583426590786287742532373305399565733539195882939277283235275940331425075926989944454851186057716564375835012442164343069200760737365273201461972723502651428538265318422358569799086968999394393734688276862033283261248416696378585888651369444731718409809264536507936773825613424781529444943594977889252308266379551254408025824090571271186424060444002034175847579766551054515509662925229827401329989809190434515888882514652250414690010500079800705731707210077486508516415714975657726682180662746119742388459476266553518703015538457808934868374812717010149940269903737962552004395719202233481066533745019556722960488027185057326915499600224355063979419127094487707834780119360551582736490686028259385672010749024950735464738897403195831504138919472279564456151412941068993444511845728717444381003597045100957061533426899625303828925021519582616664595357211365731120901665088641854868093734860197699229537292015947966580306674828727320389662150123720779016526297498427154838725241690558299151316456821897821007999906310752630828844557744129036019096034364037068660499283895819261997013849612360395872552566761834530567827948379884156204268766516073065141422683263253057260350671500190912179888668901393332)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [48414403605211237171600486169686435101071130077055929402629211,2386957563523451315283724344412,2535609509748563508814213520477,696979375635865440794415236090391373356126,257528946435689700214283362,102284237923,396610794333890455640680456359680177438911963815638996507559566517,2337513710559841927693408279738,658572012045118344520138930444592972897959958054509765,403191405119189720957173050583397256578794697593352501660851215560,114634300617,3249035627183230618594765005005878366541859886011420690670613544148234,309522350427347328759078155,20771663611649202150032199376641292,26947666773497544256763881651334513263345593711887613195710691131578228035,26947666773498147839363544252686644442246408058071771144316905363534880153,121361502017395757624436182876582380725653854577843741993605299760644324245563902781922769,112487013842,115168026067,101209382356,30586745297279186931372672736828885,4532493103835884288211026215449893782557207072379950773316968014922871377060972615226358093676879270919314943]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 231778451964571180530945710877320810199885074226788031720949730228599861447612367499757802760164373338721076433354468694538486981495994137122988248791100126466826816686622184798514861458718614500384860901683622553849055170271071021430628351022968611357473505486093943997656458746873488090414802632232399071409843112141127754394005480961121314663970896554602388363898837450173168578762636187757614910452865966220382502035999520119993444714573202007752196066214242153506346657507890290316528810228065261706061668949050147280751779699137782670298607946126786623067297751420495886446582803452828014592120894870161032030969407894196730740525351514165388015233705332972730866298405904418211179142310213294792257880932641600559599423598740478946266817248927728638698156478250195192802608782512215881635968666878264482049436032438664682956700529257081180887200225213018168442758141655404873985242036768175091083208790628650889024591019708243978116881470322138343215219843633154151445031732087922498626671276536769644790859651438747446229812883237639463916196431341745497625512886784258893974634128278128653937518124544222757848863154329973621450893647856662419955054684239789560549822692471708474515511324493604822621164692697991757833333923553983483059905448029600976909148311106556175929158791341962083737574586009169274630176405273340487754801738239349390204629787821401244623945424912291763501185159845915731635977044421280384561093053268013381600993310248562546825222993048015144414701473559550514326577479056911975955012167463980962878135625023604411702913871191739789499902624813122611681118953441295074320494811216174888644456306237299419202337416531390648396568339437481099329887645332601298633155100461583975235507479137328001043231662406754284844732993627365979539992891737510307020968067071376651254360838748831126472251936835551170868803383226059966561490954223423453442704089822958047428043521842575385955998534957263126627439519775574928354183291699013589373128053913388553666722203896408944446440295286752944434114818985891253866249331490520244764101254674653121599638067676248124438614516259337644700687508911204306545187389297866302060685125194044394109859130365684741863103389834599744755821194056645615214473143010472787264467256071045748179889869041808425836275625833318192215774994047283392626128274899513329812559795491868484856623233994139226842244329171134940970337772661254276392742117761787520882664412235500901773126881544433653646525848878887934186832381964300453435602943752280204848511731715527594909689002769253465323013819247718478832185866342289348475586707276681638951997009112222120269390449005588100353858011738261906618082628458427169164756323936563770487713444827489575630431215487068345042752488889097435223014025225354203438854980708205069444635225874029485627482)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [114632465931,309517775202462680950513165,2535609512109710710468713062096,37783526058004213341978,114095857436,85080409416844732296273599627350253344,5909961377589262350044231522977404927897685301558547947467,5983584021641503139047865064466731082447026153819725242327,13417861475545468434481373371011111302834097739934800724495877154773795735321375416310,35356879412289750960059001780714553044291434930475725803757566,301055294393100497091502079]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 4787737893273111363443945560824236234949838236506118730663616485051417339506010499248794684119279901888961756134996683342216362246497189151733847999028787057994456332414180841328460271609609913677667503558655374928693187140978561207143600361331639032762497601771091567359604261512670250324348997041996380281687053441795503535810143443997746017587831567058715270014355956063599819734801667189557880048341611084892098074471553651407200736500706020123499943144270918639633418018048967196725970663507685464527486651621610873630748332077868724166546038954648250733096390993661040186538075694517656608172207020331029309952665630687548068664740434304970004730173826915472690389732578135541708897837645365716775571511976122990447324295688647514697753943662377532657786910961472378275204464224221239682269143958812396027333607982559668394644556013409985914103393066363276707187048961408940075357188441620645398093446094212897032508394219800167002480598886399057484154809803248537879170081722111223468843981178090335753876247208799041322619226688405777996232311717821092936538196455446656320722002545685505755109754662947082268493448196409616401297881228058723817138220779097189980573489895655940134696832856698166567523092506296447186081756888217574248679350145706409007061724345081294016242680303930263681491831626753639625813229130043822346914568016954951875011439234116899137659958232644740801708249505762222154517606482879379216475002709787651564236363984863151904447934944224346567717499876869282775010544072034906263994691802236427717827754888815525519235870481989353353540745880183898243889582759114416389290829810033536115931172964698743571625512452199298654643780021104041270507400820324288697834493522271172716750474802890464893221521055485182778671646157666192468819293380388160755829160890424881936379304230278584263942845731513014900304130853334284356914912917584747307311794745530652839101715145840156491002334804020220576715881396954222240818434757407783687462860055885175872144815558562764287924556958129923478089372480458174373811033455772512714223758221675226011887410934579731056952859974781180373352788203737521848210895733108538498658600689647607328131076575155495522199354821688483089120098506540896796941599103892338848664391282423202611169384617291925945544213249239381182084788949469967513817029764777467163882745051974392065280967733180641233317182097069223977661467799936154592612025276638605224956137388453289340616514408722380307230874876689665435830223951238566520877114035764753796502437815022907730148201458099569029685870843480651553764765332242208240300553377337248346134299892887419677653294395227379371564630010395731259281627105623795836882249062210553923630205561909743122488338421126499245179021096325234720)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [3733781919438559667069225148481,3525797111177821447951516573807,2047223800130499289174286087117821508853878,721428272813239687151490363098177763936608765386269006,169494257635361510844028435956245078351,170161711675713076072135289223885758830,33588908374265346747397268000874866,277818063226805817298431785350772957562,20771415992205140432098727211344257,5909940418193567703818133567943348446224562400258169610721,3773381491076774974126438883810,396611798670227979885426096443593061730905370445041821388993307127,51428221616809125222383443930294319206430379190196848768426492,3248480405686066364599568474623]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 48343892116703597104668629561724239729671885074929755491572162772480120165932085631964701985458635557961450268726003941699030897253171736241753853987790413137429073217610250787969846051564938211811204106835695489776180200094306500284463510219487137961637209786387574065045407572667532315602056907929754046669317738291820353806306013921636688274272448079547413444304995593433157805936040773818836716765327834786783257188854509654301447715906302299712101444090986741567892781973166897912791305414612382264533019050865811371933709828757869820848774787441957193677843038520874083287535785811267704898664111176837534498520929427426772636830559473670837811136025860101031121007237339746235489737497831872096135815005836772876017618776529181192546102607647971945572450701741178928850396884233020781184662172518942662191156277670045481899586951047809859266071003826538996476837225911046314700415765247171917355898619316509547132069875168847316477640825294710055064069700004839432254009906513076424087981173275613041320617929692921491028977561956871157429175883025906366899402941445126547006503893037541397385484249171700557758158469664249468059810132631953311675065161244407073574460787840817693878091727810260929695998405076348165600427389966493767323072748877198879340910242210325672346386153953785729519409000164321353903066083014260978059120480814374017742969961952591676065899420946474976144507416077672253408282307496660872209181285494486525484373209152806292955427381914569224159120210101846234321335192209595391474278812783057222242747457106039033429553926452109561235551569933572491240131163349144000598440537547870957728059906203726223433899849235959125415338322676310826329348183877532782866721593518451215390839638489085801282811817328360521167674170659224548193752849155090298249928574566176714791641381632482746232849775103192009465209467709778998040120815629994677843612114231400204511883092625095327175179519825639570989728170558675880656616948486385843451868862157584693620640735199708567092694711106067965801572220414496553536451394197867614087608189297409958222789604196367157079400091095642042339740132503376923716903220836616176140212501291559205506564196249929846499565638285538767809191323431902256545357954275262606585926914103196391106528343300321761912493282734678254058415439839644647697692398714169154469228317806148790414709134027196372524967737631008943111929729065900809488830151172504405397014923216450100590771455682181387180069503364477032574663972374923207893483517523836306552426005004326612870945686885203814374090081540946531158007953448860820847031805522677106468013883716448161039468804303495538278011869099705362752386976225681317412376288426541482222278337221227402326109925256402968864094739975870693611108009014733112479741)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [26612432974071876165585884099518979,101211873805,3535711512562530955135843836430,2416692303573204730794384957968,721428273705269495092715288759606494842543225625485973,20771693319789193640304440762835608,721428272099555931828126398518185068175750831924683429,3289510104186711990310385078834397617897917978782527968685195793113784,25962752021863400147132921242690244,2535592584787088904005767176915,261155133526665655663469269,95841592189,237277583079404843588110059891242181507,113021461380,102284043141,309522350427347328489661324,3783299521305122741461758976909,3783298311640982981925326922638,50021856567966111888431661617704661482604957956181256720458751]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 14705352167313130009958138991253101406095735952510334945090144855943414781985354411690821137201069243856620726493792016319351816517375055816177579008804324441753203514665209229998705649801736823561371752101645839832244707180745349739696715906962423883299945272195064465249981097154878052282391546280583730773070208373909082830173315905476183502683976791381139110679476651440512347078370785621297034220787338711781116080580585993970907282429726128284746944643190168580048720512091490372640711405291257549315419384749753623948129457232902653030457283373802306531151270288030295492201331007055505950394856609999583353531923281084685125887694072444252933516627107092404752390017574220593875026870046262768534362411249441597985976245115632341955759283521405611484173574472637091619232054511861177686321888910712937469884267180864482770503708131396321129269310039151679584179461660401269359595022068808993446099571837084443308006193216414697903795953325776132713769051175475867866836335446669558855280174696528892599901062160079690400378384189904879008085569575797814255592470459120041456213420366122929201298462641851762860993753054103516017755036969092333975530512275204906107231748506087343880212744618312968535827644009421654509063964322834520080758523235809405577453218340282335653433070011155585482748134035225271820387677807336355384049199498846043247944259874306940151904917518295289229743871796765736743579287337464304619466872405261579602840808770358040666062263706963605696549421104157304079792848486263351237014460105044894587868003205557519547163157149214748056701788215274049943582362555028356323424697732190447809378007045594258488654247520608458650609778633215530639068366673683819263137650363276747095047937218696264011994566209217106704595527011142231617384080050164377604564820232160217127644702577510724813779602559281082743162783657462389896573007072454265789668166026289722609101536816925193787450020505980055447315306801453583870181812443496625157261313705200551508484554964635694783181711828287674488256394363028554304264269112650473597582287406942092227190149526316648423200981755907979067394191693565881386673013510838690967187770955852165155041589037248543618022768780590748058135196861600884876903845865346024066674551858136015581133648258212111162481637762959662259789526525796248550056300538748324648264945057501660541064037940121625202547490261519067495258911784100298867537178360046620009251099378011726524911523892319917444662981462084312402050632517481061886825723316188054083808082774326794616311830529080133879755198183600671938149031866898996622294605030964685055619973172802835085494294806797924327139902979315948602718717772557328489111825974040714355297893500756423511136097638790898008121187928081620520078925954504904383496415422074231963432821931204286205)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2047375331797450693488095628601432407680004,111949292552,88064974621527822411324700753862284075964020925574,168167139277537778100984269539244156139,5395021903308623558915648278930579941756402895748848002385,6106120806819382440166751946462774005942545893626269509005,70525884537775496818356689277560648221316087457171,167502200840368185860295686196086318511,2900663432448320945,167502200840368185860079440819627009461,6179680592780945105359312621793386893582370625599260173821,3459142776155317759]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 27180712773634008228907404832024395768788765650196535674347868576067168668105043602417634051145209612693474554476470885929003845175886307662758424625495054774581507692842566736360812005852055076538183905349782589959639675983681090371266965840749546130429048297710978870485974408755249098320316682169412917382127937352197570839089527867425030207416787500680300506075151488270368953415837983305175646288108504675514222090507857655638874243782255405709071438072793445613531719434415408163967371264837263071966283762432108266967268042934248388504779752511813271718395730196225935322664344796025767377028372301625016261731819296540931738568221442500651103383476351340313243977864322826134219310411343952524527259336479744395140867987041257765259650695463500821302256574609415010529432941018919725508920042779704218640205892280065504926804484080408640489151425842567096821581981293443431797861388654002245853689629384506482860492638363671578194980214017612950117227367291323432472673255282752550866067291985953813891777836459080381941548483627713312998226103255998297144376348921390725235727731000671020155181345694378235172074290649487011811410456183682482456367492650811788099472768700202064429960187709136852725280216644141574226116361164913180060140541797932322799604769030763789545655492735831705900199155368732121285545471652698993829381162002341323336013588523173334224286487710690085527632117743102962533551124821437301538952167120477059680556092941887320820202774370973087555788513586518681013588885412273634296434290245653355570638630493872995173566536690936113473480192621746785667925680843319230222662678491961327252374662106335036510530404149919004335128796851022423806070735174181165139719112073020780709689842484565958277160420507557546851349359184618019092919448696468651467044800981119157333635019247139298336702508095878199022536442852030454606566391251160171541446564922007151187831842658346516063496356095561683438203820860718237052553573890085912545479293582097074943491663188085467132773950760169731788654114077808356490805348885809422041215245052378153294978719881167514807703661238832044931280159635164299168505127898773497142899259001577296458530907159150541092531892971846856730651254891708993985642124746294222806620852351202723644024721596955242316970848806291831921270891122530203197787977017117041828969344716367675342237424836175636637841097514275615882749915276523527546773434187977022783581859023035256614832095951045769796260382823285910535088912934175164367214995643972370450856224390795168509895794771646119336159930074406131069020138260115891061518927688583951613373046753640949918810723068454211804069958285622866012086860306152736069324670216465370213497967060460013350085897767638331728678383229281191850640134530927289701885)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37339615071783410509313,9500972340921589552689582706232141694085211770,302259202013680962824382076,308312096280054001072416383,1911588588438081488895001273985,3289488711220905627332144425474009941067362731025486864903693090268807,2060145019929785945975986464393,2139403405146746744934171715211,301051014243997462827771532,30993433484732839216586597278000786,3621230590160053907,31732021037371931010708,36750112053307322607254,2179001774795568617424694126231,308312834257920928134243993,30506001942105612290022095569299098,3763488853161065929439659828893,301051014243997454774675102,3451282953449309720309755490303375199681221547068714476993656597882534,110876403367,92084545193,113022510762,309522645737434884141360811,110338549420,3909566521305736877,3441099793833666222,3909566521306523311,94768899760,3333000191993849523,4558164037853521588,86177916598,115169994423,91546625720,111948768953,101211350714,309521021829358088429119163,2900667845796964028,279293744178296237845063364,111947720390,116243080903,3441099793833469641,543216461883082,305890702523649436389353164,413470488450011326327760591,3783299521305050677269577541328,538817878435537,309522645665377284733544146,538809288500947,3367343204000553657863777167061,4053725690921363158,101210302167,4053699314453063384,2139419128709628192471013140187,3733769825604958437173826889436,2466237717226872897385677891298,2828601454055204580,2079929089491877701312470165223,278081423725371495029712618,3060342529211794655077980972779,393664624469740,3367337155829644656380692014829,372358007887384040822154991,411048357058066173695502065,3477168178373076722,3477168178370848499,4630195248981485300,115170387702,3981650504697390839,3723869932510838033847187842809,3060335275214119078536250468091,4053699299419367164,305885389230775280165594879,3733781915305984538622387300096,309521760131528172884666113,2386991418316611182935186614022,30505942512520507894589773817063180,547622561392397,305894982708713084797331217,85078462236202976420017857306657695506,30505942512520507606339600282035987,4053730104537196314,2525703575124884535462131935004,36601799413621196597022,295009779743183624014014239,309521021829358072054556450,116241770275,3377206820907361338047855208229,30993433484724132335303426693506854,4269795122701575976,308309292032646041167406890,393664624666411,20771713123204816301605542233122605,2139417920078073660926666221359,85075865770822368599975559560033871664,696978714916476474264982386933970236352308,268405146561409287078225717,327668424648503,2337496786336146917072230197052,111409932093,91545708350,3387273555357886358417650165567,305885979526554850129717056,2535602258555117275268959971137,3763488851832684163550658045763,30505982130228542017157719531497286,3783299521305176830838654838599,2228519375481486008107172144974,658861771611135318039917327314737299072853,309522350427347330101258070,3050424504443899282153278154583,658851136975565636971691910924628455466851,2466271568036058535243105216359,116242687848,301054408678979835053254506,113020544875,20528274693979708235415436524562285,3763492480381246611295070234478,301058836167914263832045423,301051014117890070554486640,301051013685478532941752178,229719520333741153487628147,77050193780,20284875799048671740443613452085123,2228553230422868340097043965841,35274264416836689209234,3188933404172625811,2535602259293131225977212675988,2466273990020489103136084240277,3733733552221550857218802984854,696978715159736631650144885105955707692951,295010370147111160102135715,2505891698350282099383929153444,2188929472002876404135522215846,114094942119,658849143133859179823835915022408790714283,28558900526089675608296515823445932,28558890615315806407566541582215085,4323598591941191598,37783417958417406109616,696978715159825771800767841024046118479793,301054408534926234663266227,2466248598445738116050577991605,4630248034129553334,3855518929074497465,3367302095947641991225313732539,115707258814,15659842680596105442085650321680325,3723878398533872664338930378694,22717170371062338806881139238250439,4017683700299802568,2139420337929748923379275769803,3260977809439729614,309521760131561166825891792,2505891698054629703074910250965,261158970269176840963729366,2476164204180790063686679865303,2060181287704392399250813888474,3763492480381354750471275685851,2535573240645719407059767666652,305894982168248144163710941,229723652836803212342011870,2228553230421985696149980948451,696981374102783336584288512231770889922533,2505848169197843091267099699175,4630261234711537640,3405119383649789929,15659604969511309263837104999999468,696978712888096815043700384670390925535213,85080409377229438570808282338099341295,3387150241382492785279350122480,4486062470865823729,551988664084467,3387186512698874105117072893940,305886717450398385488668662,3405132584231774199,34399838300349620723728113476446203,4630248025539618812,301054408372735060392060925,2047364698541441415170712255066095569479679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 4734552731838723981263963420156920588324702863886034850465734281619825016995848951023765548430379390953033281454661577516029288145067440887294740098268690592403974072709882738849913064340116535778796958705103258191303580919877166774492241464644878584242662336940670093711804026427091436755386158456441769125852360921073952598041030918734845349353296719233168638795446543313904625848637982135105661765824081239284263514986285161878446529597046322219046582959701579286139211097435499340872073211938112421627913881977059317083043305494611725452245216049744626203726632356898454126711495472023288523696773395731023564628133506176205266740432344250861477187846811191933228326242599143649266016533527905374527031075551304882518970481082660188483295019847085953905729494872937954546024803042888110660913687826657222537338789540071328867998485660741824180765924121058511799447824471591585213269301876082802739817434827378587382746073485790061845023944629771574254399710869170317316622962444901291300741293997600288982405874412470649611052054284415113753320235156694484578668096270018327188970763331448244799274431596064768712468093007240432611445443769505137588356563513261890039399709376926460868996502319688414616778077561532207738268390708631670253758162969319665749880062220105104605208967761634886344103209089698908063614681211023410678681495884246192869591076396143374788533060400612624954561337802277085994049285228729686573824215474079293784222551122212483851002541473632202003600872569920328403232975493664024647340016822888517995551892004010444364538572531195305167328600117492104541514395417882083513584471175434044353227666205832956775944128597733246959569296410020068530211960629993431815208737042431235394473568814253553582657326856764686953066376182649904174546098866039627572825223167775073146710164389620447825932743607727243347602210845533988234622863886498718426198421288151788925535730643731487273164862717966492282187423543652329776682372617741376636804312557238443289894871316287431410687145703875650566735610134738913059159789921191452848716507543287814809619947148526356679916610390352321039779876611235936270961858400341267250838656220178609920436897370895621960904174816101301738518341173542988249023188455435427155093405762305202592595249979621081609190851562614277160820245849053613391342326755355626446959883155800410584270292439158638043798727494115977105169212826446477451007458533633456944930185151416590987933556142510251598641428425620435229959078666862509133881647806512698271464236099224328076632126265310651023978291454669079552630327083839246747840700884547132562479954451693991994414318762513558568233954156290962887020559686614330964627363535758977547056437513008535668272139166152167816431744671876937598498982151367793996598353414882045194056087880933446640248002137183817905619720931189925662247280870275746458418880499098841566452816750192118428119614735305771544180026838532784357721664998289636335612260948223085034505996570369014237954708123107417721356682983116155733200460705748965773939058336004742657026198069287815583808840492296579328423167251912828415332528603365772139664306594135191984206186288035756171949927529082103578207366073142215591252179568481435618408772440805467739111720509374681356833538718782400487502323280701936736532292177209928036385742018841063332779800978573609639636807216826593987035177706336546633647263921829502724682694716807653655942761847571253498434782758832996228512696105369266891811409882005480)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [205376111140952779020607747143664019461,85080409565408419409273415886410098695,3723878398533872664343494797320,3723869935315049426208776005642,111411505164,3773395996563116707419159275533,16815404409903687393688016553646282997443995669,464033369696278,3367343204000643734258934491160,2466237714718043645774659856409,301058541290275644221696027,3783299521305050677263940036636,461828554846755164491032605,305894982708768070848751646,3060342538067312797524101572639,3763492480380868238557358762018,464033369761827,261150115777978264850507813,227301668694507496554768422,168831915574386437210405419417130969129,305890112173789270858410029,253902021276796855387793454,1851340786573205404646491160347910930573360,2228553227175755047148752349234,2505885651211994240328923129912,212689218214041012613627259220384557114,92083497020,4630248007016654909,3109856503562993133419739555902,212694573364364616623779947950799595587,3377240671420984715371491240005,4485992089236023366,2466271568036058467073384294472,301058098586432271553439818,165507141783267514213567019254441715791,165506411458017094789034281427580102738,30992789678532008598214867998976084,29517763210385475905621,301050276302176912354682967,80427705743796209186721612236208449624,4630230441943574617,2525669720921750189614031710298,3981527350535792733,1203342803647942690460396748613150670858343,696962762638974782829834699979537490389098,5709649634588562268607797672161985380414728303,168167706273830821572112055185643939958,508976661703661302822217848,277818063068330149456789276096889235579,305894244658814945802496125,241813648884704646470445183,2069121502376488532259658396730630276262018,23762162853617411598470,3723878398533908695342758242439,308313424697861878548539528,309522645521213707139393674,2535607095586705494855033202846,1388512246455685037051962110923372974057717,309521317409670403855231222,85080734133502650473727616095751121145,27666474501114692461457323891501313,3369037809536084226,9817686608908242480069699531581703,295011108088938316237154569,309518217924320462598318347,1709682968385013881637836440909524742514958,170161711527160271948743985524848077073,3909592909584804114,85080409446555291025315261403993483540,32470161148255189772566,37783490024808610933016,33208156686498232379676,4053593749522491677,4053593714894317854,2535607091159018465829089356066,4486128434318420260,7002983949792916042071396805444200691269216551,295011108088938300935809325,9318321265368873911149021615724841558600435135439221467448,30992789678531565876357098164431161,2387020436816935488611519834427,4323721752278640956,257530865419563517665388873,291385068013400438760286538,10304702164991478401066422056659277,2535609509748473419240485955919,3367337155829698741366789122384,2535609509748473419229479872850,37635573774458804382036,20203587728492718965585551045699925,1393966072005891313583303992896390014183770,251480184870609704674928987,37635663831053085714780,20771713134087215055784415351220575,227318677565578017557153854616320649570,302259497341747723753040227,2476109802223597352983478249828,4558137662456605029,305893801954709855540521319,28162535918188273711334195550930434428589877404004186855369089724193745273,11374757678450801153619956985511128278720358818,1053683866360211352771967644257314650049991423959247274,1393966072005891313579614427823081800903088,301058541002001273374517681,35274444571820121532862,305890847160848200053205441,82955774402,58490900147502390790198005455852808644,3367453216250228667713392880069,275170723114814719611573815743854815689,8544987157869528675365916660644281839910539090329053451609340421322915911974149327737428663478775,687882778328295288323362443095873238042883693767468963880695015935]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 36362195882191107433538739177231215826030520829155168516387971181683658436176310233091376882732217786838224122095728972053512590622053597331202646401148934722892779542649273339332815321444381823998766665656310503904026564256171270450296198461859137276267100541160980663078139026829854602015093181773389197557899312642279290843429633691938270013533918216373964246752649860697195113972315387057279451317834961983653222861160713707751281968814024447118744063952661408243038487233172395997944705230536994593051513987246555543583849088436395828912048162844331452627431736454440450126348050460629443964045543273928823359761582649968410674633423649048129129049684251465812239971283795576712375484396503799069453072718975420165447825413411913760088853470164399068681477742266503508909411856729516261445136993724891974391718844234712859119092729046741806026371855276799144650899448438883078680273653590329524614021593804901840151916969514408089276344498824448629377533529263291260679760831530091813466246307224252476012300852291881438444891591543296962190114785992734457752803178525295412593110951931906477258684804012160673918416989471033061023461429743927518645732753035428202900246382892107972967456354892473818995362767991874403009943652174517038804149965750835003080166078608351119889028437892437601038642509866212350939723597637452577245991220227723601890205075611040602107398267555653325558422042008887888416989780383641025886521335519536431069265829670107169983443113466187514183337716202315891426877199406787083272745162141003112774385335605426966455021297360101664769632438830270071326094798749987810552550749175036785706002029063514503814314431200614258674150734565948644390840056665693039566781530101295381450906538176984427764836068025027634263090545112316737126074436337654310703566939897371683750589141383871007291919335082123146750781339645545399490626780439301014055877207307919205629085536939622311975263722664453253819681012709188821877499976640315236457537682598978318264545101606568484739475701777324150138828850042395599938532528742852413804150212076626840674641391917183698858034863735055444031948049665139004699817698931778206196493257888650786816505303880003778353062865659690036548922290395596985726401080530443842503143518242495016106777566982496906906937559241840790829275824153829485678872762016224428560425900441930274993301704668110708288167024243864077680777397174403244743590560362562465115299993888918770850099914933076421153614062799418682532746416378352329978557684807610875768609558786271046990674016255208926403883915653423015261571357338541625316644982569149750007612722329701052823067159165622411116812430532180344006623891102456434405652319053719788272318925642102811441085847685427570123193059998782423280987368994870573513634988067380666164195793594116386843656242467304030788813185716991862806663650156230784213336588181127715836817125070087167211801159454705467156612440880033749863875556542791369930970047970902068265660764942088295352261369440564994005655208068163870239788091829826330279548102604580574563040839194623050087778142898416938067262990709798344450652338587873580482419527658138286210668994019145225027830989941445755196)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6277847120962875655219191857390331363529418504176117885544,3723869934872273547238477408875,696975387951878086046353748768245974444702,6253339161641029494331303869874604005678258469954650974995,102822357784,15165884363526664913933218418854405305583414050,3367308141019678125708655864611,114096778130,30993433484724132335303425351330759,28558890615315806407443396011273160,418008982787120673364828962175339198085774217794325619310129392639]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 8744010243885493256424626929502463158850850543367627111799186127578786221928319016131430198135714877893698365648346284332079491901268039869105631198891491073018940477493098601596565426761120006232609950024976585988201931057663401702789070739466513281154729584674303243829807503561242904179366604276712015284598262181900485846524459818398665135617879763822628016349163206665460115780760547876743207632997081389190631646510989581539019858621874623511644576838457478535790866989700199457698249618665207342081777188669507265009141892322188492149021701119395145010382939920409006350732543414701412461817867967975589921819687385416505823553185821870379468604463855561926856680039046148742390366333989203037618263581756661315661655785355215822031840233624700782738724282763329012978800934717091094257508798639504787085859319550989385296273767177379797649858862277288277611474273957726335556448374711451519639393198713838225464336540337298943517932248823808970975743336835612013581284348187443889654777121080593165091763865909089023444976999118343865940075512013889770638081244963689049909675846815523717453093813516190150936837373830297323073310035836547077406230221262177135742134910931391715445352286177694711360997484448102240906936542314946404798820186653976043934668562741298671520178087548283335231019499631117282074134096483227169942897881696607098565708573064766004580955745992020024765951886928929577137856980102015520509995205045916321848377950943412840923681211313000708013455243859725346924965682467284117374390301424812278480656249729094212771429715713166491085113668237446551213824973594637641382371161739855370000292519859372162266360092244277686681348699416545984724323238771314384788306219099446620307267294553899374888093406751988064643793473838086395331195820285841702581816145061735732114223229113149291841320604110234600282889773315669783127212203625525842194412238958847508039662372282943091911213853201004599127762195145753924712735696251750379697736396051452192696081438935882655551876717722829878756893152515941114605535433584903861455142891769480100721065715404189837428452330916532841460766998265703131128303458213398551476742546343819944109150863133464884533709254095974280108542766424704953642312003569926925856453841667203987327038791111100079441364823421035280783811831337191551736442250995427149898440405009854467557047852634301826376554196581007007563311942342741651932618706112214895168816374196963307985056256814068057748100774983150078734481456906355895358489387537859017088681146442076116750623074327850639101219777564890562563768018417777543011783510431950127105382537470104126784576988202171283640320805212335738747821289038167663396606916772009082361945000259824044486449224138533345542299035679821947476141077845633607128838788174907643660141411899460003987955998311270235894107346429)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [50825227534338657466789805772169820159307923396334019582700544,20528145920411066880804085843930116,416360263961185537582527505693234785951534339954228927443841428500,3729330174547209247,416360263961305275123295342574791647891587911410392543771239230618,472846642588868,225993748123297664182642430146966596811,4269801720039976141,1916598574063458259509621684160089956560083,4558164054496521428,20771653705711036570010122649644248,4486062439458417885,15165900697084577683212991300057834766845226232,416360263961185530274840885833274623792073103927052956137184406906,20528264790460131840080213330144637,1030858083050222072260990309265398859072424177453653602504594451792990480098718204796338810367]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 24379920469041070911743752559676105549881330518182923177589018900536759061662500017611288757025755323561986545230582929560968706879579073399179743288068679827414871819614397681861925059053778103321742310277553317210281184854384238532999843970874253294878773626745598716227014986387955790234791358265343024837800013092378019312469317359177339087782934724893128532994196100599801450363853928369704611177615085530172864443900771684724731605002063759542834771989499339867323614043808471879971268843773681353724696924997081580064081031270782416747850933346826762738768769770802430110114420705048359094046068708825357930732021484868069009950264026059672942755953350197951270198450897610034568679085710234313953754802537021432280245626333330336516414550853811735375155402891801313360688451787915011991823411306638434164325213542636143412343704744674891385796991866827088812830438551890126099919866696851614484144947773400112206706503115294232720782247728132483644104311301198710382572306496352558560615668112763200332775604411890101448576874236415457237770757825947198142339035909532753331359660384508591666196099608570587951066353579975351123000851489394696516200208295175034109787701923043539846270659889616256256051784573925159782364054401091644200615605894419271220791257688379636807382716841192604896224775606567328700061022663225927046731619505241721204562831698568210725580041207091641482941969932986237817118536884703780647002757374772120208544504388526844713842896096607051427923002603131491469063853131941045090358844905527324852848398424554262843206989299333038152952965222393610703615116519149697199604561192880725779472255018363747001679770981030268172997602542780594567552474279832659801627700997112247427315894378022735351414923117273806756492666420826174583616844574361716500236593403925229655338906819768765343942240192830812273503115758246740699921376281520135962413552058310579495018883696133894091044975481828018269636066820979757394190071721224367069496687361372837322109061353500113991434673676846891861275474673266045565562131489063545958878372070109439259851264812305575469938368996633117427966593202344181512079698159918107066349771169197507638909844195645126110190498158899185148451192415375140193809903815449376879912984687074216557006140418495217869849403121715220702900039119142122955722006320869984141058611637498271252286169983873761274659219522584754733736647821816080811830853703558986408018482802476713457373543025560032104352588197932837767755096568719626934199585418730260314737726357932979976627115621098743582173729014904548780799563325930452627599091864312118273580375696515803004784037187073227475212705054420509743784226741253318244349420307429280804396524614803886037884535281975690380465841701820325350117988164748673511923278403219091527276507388603374597758131221110323916605533260)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2476109802223759482598521220617,302259497341730100159819355,22717170354137377332263135310556764,301058983327531287866420830,1393964741804221002479084519859043618008675,115706867304,3387157494051966750919270116969,3152895787706756715,302259497341747719458074220,416360263961185530274617704154058754620061669158213990336546057839,58441194949686898077296,512428528086643,5709682301696516845443603174216382146270604926,163513948826715592325604758328233832067,2535609513438380744113234325127,35274372424054317788808,30992789678531565876357098969738890,85080409446566175637804836508893458059,4594223630059449997,4269832506096922254,231612120114239079951443528754820681563398976312458175374272856001303276007055,27747218134252147846801,3387150244924393752633693908627,265991427100954327112658581,308311653612226236653710998,19797890041791246993900453969014425,1159749439944866434804511601547010137239195,2594321892443205276,2079954478262363281442927652509,3723877190198438995841274097310,261155133526670056931208863,2535609513438380717723344645793,3477168185889271458,162847711364407220967812672305310903981,696981374102783347463882910898697907351217,2179007819424666690570567659186,3050428136091370625695794998963,502932032605588156948688564,85080409278156758284847949072724274870,85080409446555289696609179166680166071,2525689064472805861821340200633,2864621454982065850,2535609509748563508813944893127,1388501613280131897312077593726989168684747,85080734133502651802055275002784919245,1159749439944866434804511601547010137239247,85080409327713050205361769213288132306,4165731414562314461569007929563445704452134987751480120115295261667103,3437809557915309924412874638707230875920903174297566490218360824508257,2535609513438380735317409574769,1388520224582592419022426092566204054908808,4558137662456606602,6253339164198836114071115380899224870644248703112393404406,265995560126508718927523833,51227354433116865446617581178463190801466737046947458196320253,9501266314978248854698189667762311195102130175]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1367360078772653734240072917056638238570637474076754190830753045517484925205482814165398322625789528999563399638303974225884014148797109168419346496963592197997042950484888732698456832205136871728626565700970503084139556649639519777472512436660917230328717501248435354573459096824151600729949182305015290493138849666295368957130964255887275347705639499461087230196285731083212881595345033996758020989632225129002815295772371284711552076664376831456231776155722489324485437607563686101788163659650437568085781796404622039229464392247721419648245495860610533162684102212361440846785217382278049193515608166867923008426082971319721614150868384168741182496906121318313390479741557581768460876125721997262256889883071899966631620735193871299497785502286019553789612689861054644399259819786801679712696093375218799140212130356347637050426053686426339616993715146010446823003380787107754884087660483606190825484175918469335905376566047664990408238742242230254155456283385554006536986020293519619828743199564526668132251145185334643860234375302302958452462899267820266317455851184790267446705771008737839284233617223879981908241824520752823477213881322263517713849410842691678899522219207406954861465296597458105345465619697256709547146617099459507267831801538867173824542544214428229611789729487273139440745725595064487135815757479179536688380356432231916888661894209097083233505977006433147313293151483298152633066595003781089666215036015430137446499805613345383884980732958997354495477507776800145425489552943253610962748705752080792675010220301697294542759241542410256660885240694855095517767084448926339643535710219119991439465749397883415463226982032870110035647937634608474190656163491963792220889949868187009056491689541123178862151688430452624256198626998044904364553306994204621176468759946469811978954206937547687407517345314459619347196968894710314002803329019159451273377188370403719426945226409809301848535586647512895768689751865251447724626449591932776992347695394078960689639562239438381472785649810345770372677370479306081667990490284232682555295556365329772734529818055422810435312756268522450678226504254297322347381578524870160346381094769694306371642119298970541804293052821674914465051648917988033185306336173852824566868708287034411362801190967613373974299554875851839468980175948631292603296743933851702061477155987178680716458479543571195051766861004787312166591145032051000900599378870142023551993561353430420206916753695034729611235397922866432511104276991912118974804765951266106960168301081705607220327952171551559564884473713357155911634919358675668220108678472014955697434455225551682185338703498213324938823629452764027235163499913531950274337772345823705232610124372248937998370608312247722065401410695577806584301592555972032760996158750494601531187365573641707871664657824227950864175801144092852205183965307936509261360835448994580797135452293690187525715272413335461662471121547327437474207269504937727023389195917299329372289311662683296120051049945372669)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [308313424697795897379827773,2535607095586705459666366148776,20771713134086034446171294494175402,3377255186353266526451082473644,2535609513881156660471224086704,35274444560822589337778,560817236553907,3603145814046978228,3723878398533872664346716025013,309520579431803472500273335,37635916076618324095170,37635916048028336599237,763347065094763341944606235275544925360573861679706313,3260969004756775114,37635663806857926160588,37635807867068273144013,6277865081356184566142751337950961747344009166211897372887,20771713134083672740419935598293212,2228553225847157128276899803357,231612340889211071657107522516541197310342766322491670857302834343503930700038,2228553225847193157073919127816,152007589652457156501589629229416287683902421381395,1388501613280131897320932553352704697348378,311036722156962288911472616467671687117816825955001876688986026286,2535592584787088904004961874223,20771713135295107641551540827730227,10201056660954555071555005802014200553407575329062788149569,85080409327709419738482046385229803842,5983536130425501571306703452513178181321433996895309115717,120583742864049633559964012174037150090784964030901,275160580959274943604685319674408874434,137392573279148135108542838493700581331660932133327,169494825839859850747184156176257069525,231612340889211071657009430809938266473775941868319434495483264996322358964712,231609027754390383883229005527684819139527313207709237193618413841205999284722,618778415671796079595199560344261642403468870058177756305193185791]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1334496971549611089736050581824476434881702380404368454745017057300916947910025020935096961037477092211989424214842870826287829773609472725021874152711262389352246073775293185147978865483544175276289205153833526632872137471758382211935042502302860626095689717113005459159055517440354497795988978228919232460739031513817861487134941140561183471155679547768712343605652161094855708332899714729218699323121544942929696963533143539833655564861838433397590952078305349709795905764889225381280917507009217523343414690782390013412991172991522074868714794965377802154088919902188093902729379289030833916524712671796438300722622243489837489121308149214138394223716941642432039155467085726309241815064916234851054176183289598681232456801040661367797753562139236850829122527278745110077916074575074752596883681025034406054382189477320948301507437522242415644961367955181990374732498375504831044327530941663547876837643435683597856365033124959418431571312537480142763774760050122349518866174729091085619456544149007790552471291729861255807206769474432872998862643958901146482162682989860863659011540868825440226582583303289429834283038600822916605886938725858958813330868815299107980297939883201475416890243336141459947736368677926734232119985171044870067473174504938096466247980785089405521100669192648831610137909036241692181524222898897215499693349648968391067809441663530148104004723411849011343341157591436217738825560266732177904042943022755471454058932444066625102430138852629351138680243835934985389006378643725044877151035630195533841562066036919299417852810187136763080652977231684116958562717095123361759279086672537253357733910891632218885098162411458982794106427402127914967778860437643411754984946445640388614169628713381677573416433683109264267675022487068653342606562807526448079019933423025853328337834280822450639342733667422772133016314878241853831129197989576181863575398700084302355024503984538733490822379799548116606695223521579668040486125979321953213033230280187345605922876038344933705079743222236253050441454693041918940070329792010080221411663987053160286262202348068217537068856772097371240360536312732780497084662185497089865195042321486207267863567738253991335225853619832703098879611506883471989602619643683578023052861421122423050773089220088922091771826714502468084317172282786664698628611543161692136175218277382814012349046353877950145725124750342414476974474455450196502195249626035934979667923291463668127280001879269573313841129041535181583976438540712620801821024671575079302440330629979497274955769323367951086997238178069645951830994811803248197623048598810999653368479367174128329626032509238565394032864870969173940654015394402265171781561172048735434647171860559564811509316429291812481911713027005580491911173505331800559096909185459312985598529820483461523136468570208702758127648921750623599094466379435632437449492002145418380835378082065696158381998491373631545819013)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421300393807925632531270097755485191635576932887401989167796302369,20771713103860527412232169717477932,20771713129248412454085742837117486,1388519558021275104940007416586412659159629,2525686645587860659281306333776,2525686645587860679074663117393,1393966071437825365387176421834016080835264,3377386961038708142478320349918,308311358410295443220345588,27585225991437814779633172836823797,27585225991437814761618774327341814,170161873994446093104884662605880505083,5709671416650001093298491197036747552300446513,10151792288128241692079687796299741449536945937026879730495,26611551472499923318391359467467585,1388501613280013020013737127064648930702152,3451292826074526796670710773717289168311851877707539018153000721560535,35569538438201992590296,1897368297337668824164875452446803349137245732313443099365815358962630825534403583]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 24974603745296774729843691111588765370184701062651700849250425866600726427687918701728801394482546399244620105073153677546953639298618145123940996873475414437665879429247074953376146877792213512327057605611335404637065189346593926641591633210277008942126670758906149032341173334385041630976267684499578025869048252086759104588227725055704425268481099927383880001546410792698352814872889562441102631771394615710510272727078576183121508157278206463080097651248802174013375603376456896280231406543338788978454632472963206534342157366061454328522273837561222250198101132075757540327966178744754310906784788471080184013073915836269951039226535748786563316469185027861702281748888614659135505498173645367282782476043613873488453770359482529128012256442993516902220826388292597788836842688473562730743034090233240197138357061391195175076313991423504551505750683964218390947104840113813135674034971118837645217973109899390812638386901122088260706949858570224689123409829575674080204888620776066928836105193283004130802891423424305354344840005276221586235029123635983734913330831212274939299738316134399364188158038178709340255075557065136372826132590969870526686103725202349872677351174909713212327262600610307771102083272422901137611545290278733205729774691897177341647273432197927498344669433402260446672495967045706591638694596588943400206433773789865094082717978258885989580266732530528616280331832589295126714619157962554977530431454233833942825746726928087934492580313126474173016132728769047677636177244090959721473629710564530826957176259459154344027296223911051088895038189902770008287579343652233509994006964913942973430251600858077394550400495929641979617063394393280694846713688115786034361176153178152632137134177264653578137559454339343807555831329028540591513648138509837009739171693062901835265229510707614983021098984508513884254671203369413219655209266046213283606401922195536973242248082280337069373506687995722331712470529308419511059651582318273104925013727252280032859083827202107924194221494059919394224839739568552772456889112838599271882832867485361831458639603889849484535284944881715420980627222979552105540723552245249694752349677182962164314084984256392123463798870467337896007932832221838097592059509541875910567425440688802707780794703638462225466472448757162122793318848365678595372093743914185638771133095034805253366524729048453447661319776960771497729320723180643713539628002525237249748363182577750646248923753765366484618198170307783088553932716024379715815273449732326668143221216785324966555089892572122988941836012886069345647534812807924839794778729964905034567099338399049101077942719165330174727629833647301129616323596856867893092027410176797053726500216525463913233258516004062161071021234076388056309999622687748712195460797235047664978899220799691062523251009258662158405000)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [37635880019229707383810,5709671415985387214280922161650049456648631322,3333000207026238492,20771713126829232270789476226216993,20771713134085296324112199046673472,4594197233455871058,4053593748449145939,20771713134087657903736380098131029,309522645683371894986716323,6253255348171199155426061618891072164127484717834789598393,1524614555018073502150802130059445236610247,696981371668616879535610481117577068819663,691156110216947069070723303301805933723240528795999489843836826843,421300393807925632531269645854519826740796429851084317485313930600,2535609512847940792173610349937,421300393807925632531269645854517798460213518437343195541264774517,51428270737492955533918449945786929273473059971119878987462021,421300393807925632531269928975431198850099055053596703010763421064,3773381483992360453135567304086,3451292826074526781696164775047528776972620385180700815070750143264187,5871929901315408634414897578559342153251600774497388867799053383540283447370837579123904310484895649086682602,207408864050639615211455884063901877445486355743557597741551345821144324174812696925582847]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 70959148618448698896814176179655086198805052513653319487785241494225955052839011939948781602828865784414996357990288600159149258189967074669048135114769097617664995421334362218935950355078851605863935396414291041827672251653892005794581285520099686768201364512365333784079782831393458324415348067601046951466472443636715309699136460789654025927409052558959277020727038564099961950541058230646934122558553088700194543780800145747616053238801332722870628864906516161827585580466230288817226189194707503450826981276297551244972079654111269225394333782099348562168544851447028447572949935230857957140597231117666234486732942839768961361302842398070156351395314219236617466216126971883488548047145798991204008323135757407203984840066710736434333050785286219884554449078844396722883260696120054681483882974344680105151123369983514304706413855420705597872072671078907373627361636199381036461777026205122521771073540827133283149743331876800469667243295497648218406006408626770167611389751676981601555530768058584802155847310053634056791606390531919768325744078885622110496445842787052337385022595860021043775821498264976453084345075764416278191729737281430577813238113880729884190592198587359563899671916233779037348266638152414389091889562785514475615300173015434395971808036238962483187274084573162728552231913055661090007850303592554326638657015963384038812961638225193197852471692205470197889292863273631475269082747718120061748516472876181688695618696716216201613462460031790784583751262417200635727865433350633229157333879101766095108169052157889752803765571404233932121426498720405073913168642627213029266317038198361730142574400536579581973205290712069348301353635628582403240337985627072046576757542506182156091270962926227265450763875018599707336223324244531402171785429258723044396723951037588070321122801764363978279723779814503265343275178896051862735628723889744084506095060796999171908955890721719279188465599738509417192567973661752908669423990561596513613859455705372212029453500694518592852916213943957919992967374005479622266825957547333268636267457859604151034277715169922701228579976208758987566577280708492023186199117613568652409731829785014259879206672632844858658470025415980871284348746284426341202067542533323962667447149728306000455927714591560233018731291002332866413156496365481310578340129597444373908744434657083378705888536984624467628868872466083993654744102022246670603359341383783716494805332033787624286854468837348224155317136460717059328316129132594523502423972600827339821498856517113069010901382788415346413399253991289024621953575313606998188906446825164689878162203498132676950276769501863262067562868130741549373910265506192077561157810365289737401037652419388990411120036331851981894155305517257154424901831375081342856310695253482320393302505945464531489117582093049323512019883239110968917966619026563165309531990016700)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [170161873717110042143558576968635266645,308311358410288846150579798,170161873717110042143486514976281900639,3333061792829814368,51428270728506546939852251691225317194850283012370995549419109,1372178020602404684703291496495071542392428,37635699906023689303662,51428270671633305778852503580469578730036635496695779096639400,22717160465124173262914251029002158,28883300214535773545686455465162681,9318321263176219998173639959469907978578020518730019813307,1524614555018756861981729211601640303343549,1043089252487465327399911246179318238498872755470074340945722634066462458238119600514820323308,3367337157157936372267916507117,33207904783986798934000,696981371668606973595673671415043409426418,1897368294466218809728243180205090788900235006317731651945211972837228160683194361,18510843670216043858414685982537680799326058495]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3031780507716240850931032305004513193187536800702005746932747646761475124473073243283104785721093662164673386642868921658683166470778009008626179342718884236018300527285458753582583005553153616518807767260519795377901032446898985672407396900003647238676261325513571309144720132220143142097655172364134193716332195226582991687531042049574070966536239330989791844519863608790196741651208511988562646409065017830704807136289976439901565759248020643227484705128528319957466006743383317993021580501175034514180198336607567333720897311569370459998301924425239609321783199634584460952835010414147472389726778403698662375488831611801394703894894637296922874065869609093450356858176816360081910632512571664042347854091515518403950766185771533941306069589691952056167989108338552782762915580700411143456542815089877203843132258836614612884376569437401228721794824963706016264151149278774893607891939647684482512526520716946881305715106902798537325837468917222855190551064548669555826089765059933930639382825269965417607640287104550146758844501192072904626878008423599594918427294828388456752232794126713109691824256064858326655493874624906728113377926162379273559559730154764630361697611743508145855073329154194615141681354680234671984295178421075269027779284934634063236197446423324238497778110014384355000702892781806046206614852513261480937014180338928515526459073030814417135407030651788267078030826345774199200908290822350858817306299058714916947973849028558727111751565853745926719696303837200097577829127783419553946164341017802987362100851555916055273851153992819798008666461792857673270434889425218574760499086100897836523563665246800898778031578785534037656938089550013761603768112410951950077648178493469195890171035559804944236401659309282151630341344108399904507284956550528918252678724031554350694890645899570461162817107179141945185808196240724575458629884346603678090845204285571765020856278009087008733237997482692248730418049089177798032758399211419537674725725070008527698982162791204296089312551807401324653407888286626417620077931322861656195909308850410715894662373318737385576836353246736816516480586363813367302192976960876975647025930282272339226874205661872191026007575459742626684312446838769293822213666200234333869377611747265597081212922288764223066175523625261505409574343467298916241890532100279131461862624238995902392674586818846981089299688882504801222528795861973570408743636718169317252718654560496206777736139772567071975176987681038957227216387861080257164034438258811346931887076075368224833917862344911826019501600335172474151328027188210426425390409068197793404750790595397365702771294242225837361111251458453252618690634243605785946542876394260348171020933342092254903854972231324480828445540650013195800537789423643480951590722533373597896712616837833520376662896808416581621393983209783161631461322914149303005)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [309521760077484973330577514,6277865072220862521779411153160230519148977956428085573925,46382768811424355523375555630470929045957684953786071610627938937719208243,51226667812255005660814800546665362786275253362319156497201483,696981374021653712680776631060793294469452,28883389355891336869634971273410903,308309292032646025866492261,3621195402294606184,327668424522141,261151591571659518334744990,265991279527001735822719392,16949764251165813772858667514796628730787543461,51226986598269193394595762841517528536601691850042714329037295,6253255345616961400826268137675141017859821268242539330038,8920995060786270910326969413928036294664665598,3763569851633701967362051160575]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 609945156037827457191263795312363092500674921356518488153202714560465273211145172333250993859924099626095180525974718894306426755561587313614843664996209826737148027827429981706132124071893219948896537785512758566961991122001355376538132100298799591906729619487789518130879373336215142768754426410627327597000952984721242104521436147844722985155530536537400982676906162428018547736369412116936805811981963522267925529310970453248327075747657277994304118201508756830749993057392387975337067812927563291345261452100080410337283650686992736465410725241713515442462757908263213448368168170354718409364102382979839711804976704383489227328305693601148482091834831980976501349709457922171841878529529359530380565839872908863616701540030747335955506927565958438721737092288845259501135800035920843727920546272048674445504642057120729144152719168015984362605291789068460519421069439606000990758978127656853367110970655397179099084714654437037370139051762564728997222168049865253054691177014452838500451246986698988133028075351178376513940158731827933133451311688334901862998447189330860504425926463256130395237350324490707088316237234812122200508334844218608107183318041633466545625576025916962263047952177239546783564221950642699475648321109496275634607398539513600412267826510313297686588292499611195487230726944259177081048133010168418588313899595254547166094166489324224317260617534334531844306203791611795689986070969062248963143323231548411892284353341509545996726293581442710842117450509240349066839477969843505445808458942400439939749216344544859771384853055846848745591564465629765073708162428495056225894193041190838097843816265918483287856773987598525288837988423797817634615984788185436216391652299167143860250375961787727031931409798572031010740657662553636239959169022291173965319496522429976778265699164672396645968165252729945206285046644760363973956501836535063799758099488590400830494695034987521176834127128219384040367902098888181457598592140891038443251430036512136825739428149394524122014983292159928001798905486431605844346900610610800961931732179342313194078330740870009047085953016264906138172190110420619012306108372835337313684086552916491909949372485611737160207616498272265532482268627108461684508612220870172407851187400348365320911282477658662642523837462151869029953918448077535422446497983015390602904381285358008507961357127035287784695950896479241970644415630460367873492073298623635089062687368621245116871452727759142633325278271310467456677937964879610794820913353162673843436448239265708992685638450402309090300369501536908879769187191863880022810186126098284514318029391072222526714688180973597952516679945384182805925799590426918736397742663706815213710856207276686843342840138630725407395704419418032231250633860282800034875050634861715319367951562687898643844448513429373)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [36602664210315654478382,3050424501049752422387882277424,265987294813891301225675314,13738544065498457930364320006780606677332408983,332092512811675,272040188702045547884985057,10385792154261403776670171677899491,763336834181757943621729952564103046622511964051061571,3723878398533872701730648800069,35569466310229545761606,35434117959,464029343234888,464016995138377,36011575443127452580684,295006827147071980487457614,3909313615108520785,3909335605877947220,3909313611885722455,3909388382436473690,3909388382434507613,3909388385120893792,481642735680353,3909335605878340452,4017487970317319014,4017421996933462889,2720464469087763308,543190959209326,3909313615106947952,3909335605876374387,30108635386924524419958,327677014588280,5932548180265393282217340923308795358790400891,538792912632701,464029343169406,309521022117658833593449343,538793987554176,4197618765567114115,3332927621004278660,3333035391398329222,3909388381899209607,3909388382436080521,3909388378676411275,295010370038993982719671180,261158675986180504375540621,309521317409705596817259406,253900693057180352771144591,3404994012745972626,551988125055892,309521021829217316309449623,309521021829358071515528088,393660598139801,2792522055609629595,3404848873453009821,3404862071351163808,3404848875600493475,3404994012746759077,26861179837974454254504,26861179837989486640044,26861179837989486836655,340889142705072,2792563859868564401,2720464469087959987,2720363298985622454,297428516934245598341315511,3188794843964259257,1822441184408178196353467169724,3404994014356585407,4629973125887441858,3404994014357371845,4629964329794419656,4629973128034925514,2900529283439934413,2900529283439541200,2900529283439999955,4630107279459367892,2900458905568951255,1584749446703605406305039694811,2900458905031949278,3332927624225504224,3332804475701967841,3404862067592543203,3188689285478366181,3404862069740026856,3333066162691521514,2416674169685748197033971170285,3333066177724300271,3333066162690604017,3332927624226421748,401540879395264003252302340157705843723161809791651455600008215546,26612115992504192394536138495114236,3441027209422126077,4630248007552482303]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1187814787397267328726182944745801622537095356381250343996512157181805251304749676597947966047758901414701272573271294644305589963756569529216441093803320107725908378410450985389300312913497187987130759287426478823520121881457310779972045099107828116680521562838959881302944506399912997912016253206562620506424230124903003261287800906230619459767981938823058408833346297464294240555189663222192006404181256636660437849956284956424470171191428415938350386853712703930751992204442275468491210668375153626029933500118896692175384313401185027516910346848143803929303638743753958032623423192384148804058900141630319629920945654850129320517133315894422703000503401775261986353586518381062931409374352713292643300583675530875616130495009128232621854564848775840708661946756790114074147611220389117550629653917456065826713702478565293063084583510927692860036045431515400469981333687792535876562921703794042988176469268668163119534427853155369401493728980907318025788453444223228176176778136324698525591234602090218616969561134056589723378860708122700652619244282567719016415035767381399144830723767749617007190367037214476222553625099617011616287523670933525782275226781782404101495160369261123512141764194241995864767222448500166436453071708188137373556350802633774075378669378495298509837000484971134145881033176533954690267669130980114298408593282111980261634238231546045895956680779171822489134118355780145291921411787865551529923707234221073059867271137339347479123806385200620143782262557262080195784564967098730571290883006762707734263553203146425686846745005413520683808612034053055502316983717490075241672189948115416832090264398608335985231868301464246428972724291171663215353358879179577547109468192552064490927758740063027191707207945835954957797378062238691224385175856567129435891737607279743104530037380697041650476134646760481464689926985061891116849875254351915864335618314035847280145046527059368850503535252436902434752437531286096890647851107700046730921732183063732297773176579654590310675336485899511576751404964413728608206502340349941537226942642956600602885526454762109594995894826451901744442556147607436532779690402799050897405200904130491636321399786259510005527466239721852861942202330075267785633853901640676141707778214535900220535656833002316919677892908163742837097320381565408311912873130769346373404531501144620999966046591457984776118723807880270436911468168749757937194655334166421927629302867342387997930654478026408506063931571157410499827310007665567543914995320242038863913640532895083135224439459319262393695626406567929156559842593716667222572030076465114397299390415136967568918139315556989605958133396101059920553491592411931937618502838932332523697067835458554390615247337244470133682125090141505417790642254033515914390136739423332376672338425265412895027344901497979066311653771569040383502429965138477488405329967589221394685303756528367901283968509145761362148740689260880937599684960505263080370748867736594323554483521878852771210109785262852063500627822328981169732906746569233082772883550121572076248812754232800007659252795811383467870415781195407776966299195630482512577956482391751031003133)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4629977526081436672,3404862071350639619,3404994014357568518,3404862071351426057,2900529274313128972,2900384138241260559,2900458905568820241,2900529274312997908,4017487970315484183,2792522048093436954,3441091004450421787,4017551756753845276,2720464454055377951,2792359320372526114,1862040760768021310176846822438,3441027207811513383,3440890868369669162,4629977527156751405,4629977527157013551,4629977526083009586,4629977526082485301,4629977527155178552,4629977527156227131,4629977523933953085,4629977523935001663,4017487967631129665,543192569822274,543192570936387,551988661926981,543220756855878,3441027209423043657,222465965343991384744148042,295005647204097173703244875,27747218096864454392908,295005056800169633320156237,37783111678449780800590,309521317409705588227325007,229723652944902799149251664,20771604159083880686265386021043283,309517479982482315373722708,309521907705524752689806421,309521907705524744099871830,309517775202462693835422807,309517775202445088764476504,309517775130387494726548569,37783219778036588035162,309521317301597208548686939,309521907741557939702283356,20771663611648759644268030440979550,309521907741557948292217951,309513052187373504032685152,309513052259448690256657505,309513052259448694551624802,309513052259431098070613091,309512757039468324679859300,3404994008987876455,3405062204747037800,3981597727599246441,4630186451814726762,3404994011135360108,27893711073366799957102,3405128185109560431,228505427822304283288058996,3404835679313476727,265987294922175630145371256,265991427100947726281358457,212794558642941571084336250,265991427100947728428842107,251482546378114711788469372,268409573888082164520533117,268409573888073368427510910,262354761052225871796812931,30108635455098540702853,267204780931709796950391944,30108635455098540309642,552017923554443,552013628587148,552013628652685,4630252431102327950,4522135253719858319,552017923619984,552017921391761,285334240503034159461448850,4269929250501966995,4269929247278513301,4269929250499738775,4305958048057801881,4233759698275679386,295012584026615990945004699,4630221644776750236,4269863279804300446,4269685155697147040,4269863279802072226,4269863276580846756,286545526587043738820197544,4269924866682535081,4630252435397295274,4269788517574786219,4269775323435252908,286549955228785302861954223,286549955228758911361662130,4269801711714319539,4305962459794521268,3188794838594632887,2540322667446680760,3188794843963342010,2179001769039697793960267758781,2468265085219912895,3765255598414249154,3765220414042160324,1584734938414475596268090965191,2900529273775865033,3765255604856700108,2139341748600321390945778547920,3693261764239572178,2900384138240998613,2900458905031687384,24794892168196845518043,24794892297952102759645,24794892297952102497503,24795396701117885365473,24795396701117885103331,24795396632935279279334,223678138114639618760293609,214005550966207424289488108,223678138114762767283829999,223678138114762767284747506,281713661005989285024939253,281713661005989281802796280,280502669871779273676963065,309520136601859309996358906,280502669871783671723474171,2540322671742041340,3693261792425688317,3693261768534932735,3981522957050461440,3981509762910928129,2540126954376936708,30107626648766975098118,135596509685301224903184765609305324810,223678138114762764062604557,26861179736819384499472,280502669871783687829601553,280501489100014571170839826,297427631382417280946879763,297428516934219210062249236,297428516826132819005357333,481642737188118,3981663689977642264,3981663682459221274,3981663679237995804,3981663689975414046,3945494130235161888,3945494157615578402,3945494137751354660,4017692487531314470,4017692479480085800,4017692487533477162,4017692479478250796,4017692487533149486,4017692476793896240,268409573888082166668016945,302259497161586142177213746,285334240503047360043433267,285332469507516692287601972,227304030166014491901705525,281713661005971689616751928,4143749286165003578,4143764709392563515,4215875087505734972,34386910944130993798464,4143764709393022273,214005550966207424288570692,214005550966207418919861575,33945342142012089974089,3134881389465746763,230931693140413786476232014,230931693140550125918076241,230931693140550127529606484,230931693140550127528688983,3711348761387056472,4215751927169662297,3711403721937435995,269622632606906276981488990,269622632606972250363510113,269622632606972247679155556,269622632606972250365345127,309520136673969689182354792,309520136673916904034286953,302267762383909433500450154,3134819809297481068,3711348761386597741,2576369085911154030,4017551754606361967,3441091002302938480,3729294959841918321,3441082206209916274,2416686261009979831313793170804,3188924607005867381,22286062947366245023097,262354761052225875018038654,262351219097215336421571971,538793986375044,3981454772028718470,3981632903649836424,4629973128036498827,4630239236962794892,3981454775249943949,3981454775251778960,538793985326481,262354761052225875019611542,32174922995128408391065,262354761052221473750302110,262354760872077488655482275,538792911584677,4414040056906136998,327677015375272,327677014457770,327661982072236,340888605834669,3981393199377563055,3981632892912418225,3981659301863243186,4630186457182518707,4630186459330002356,3981632896133643702,4017696910007614903,4017696907860131256,4630190858450255289,4630186444297616826,3909309213839211965,32025871844267962449342,3909335605341076929,3909562118963477954,3909388385120828869,3909388385120435656,3909388381897637323,464035518758348,4629946733313408463,4629973121592475089,4629977519638986196,4629964329795468759,4629964325499452890,4629973125888490973,4629973128035974622,3909335605339504096,3909335602118278626,3909388385118862821,4630177648204594662,3765255604858535401,3765464512067812843,3765460114021301741,4017688098882207214,3765460118317055472,3765460114019466738,32173914188804359437813,26861684241140236860920,4197726519855431162,4197862859297275388,4197832090420264445,4197832096861142526,4197832094176787967]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 615307295215291356599586817932192127732058983380653606347991758314229319372315602749609881460107203519619473908727622758960269276732206943367101508820525395251666329678966109539427106111683853187948065225957974375221079287058532333071885395008102292095553977884435582372646916344484954991474080101012292660676520653253669010269373722438771369581060438972336793072642171303798004845573540558449557024058630870430402785361650875354144430276299399437091836988128177273754224572274259120221086466075547071711264573944522197935827348890194110588594896669131554848331140475035487925903150614228322044575657813212406714057561348223991571789006427687423993977627654321989628140473780638029451336863091173284469599419000651164863176840473038341989757569699500368544639151970782613800272021336419810830801841937188355030328977011890446945756734719424932308794588599869881721879385491033808885809120928408036055134714896203039123415976835986963707828068319498997056885604859234430946766354633497088921097608144978537573427552405567351669962099157406692812043559700286994927959340370082728250941512593040933077271235478684943067943576874404350506953632118067078374923087434387754885226315933083836462617890321801304892804595909527485264977664946737971742305191971967219327322255442931376847266777964348582785563667184878493056740346119141773776028862466204961021476691760722714766502380330273145792608799873940007316028759089556296486733295419409609231225401936768591628776516277476034582057383049371500782967608162775173894071710224441362718703310671048883037601643978555993985407816242234206007799462102844998151055441742058131560684069337987345340855589928512916429868807776140343773604217534365621479533254090491333860112667865015490219644248472343680461033205589642743080177901430424574247919982581197339835022880474256329840972428757359950965145838416757948094354622993730442489227597211583521437781709211938843801632418366156224900042351504595683994487356601329019082102542787340902227783540731368944590302365843952825263783783943703141796494294342451041461651769758999173632576118177912532011326448824812704240461114230249233628211999508013576485648887730512264016143596861621962175337295392556227741652560557779706305742207772081355730958538179844974664728131913327326594024495370990082385068745288578123359847433905616011199966090803473471415533249215499130627035922269958694000935851007096025001929107715562308124672826454535602912668354597148207690309769637455642565761822449402669912008162050075942232705890008252525574400916789467568819786777465790735778589505843468293844153683244718914290701834923359246810443154741723871391928924925692945101605676109683014484440833633652324057912973520282026119852746741086127902622875933744480425674657942108351187156242705090247683068962003125849872552164089176421926891497505201379658360974101416930738123900490763014164417375394758401553928653323692105998825732108966040894737496592146858534838953697489773019472949311782029850413103330873669856172256634974134911682352668081917907125104038345311190452006522371164653302470299470963581380496813539530895461986302801394081003135382526694357548074014598016196527593043642258840588416722363670664059978496102248953194897449150668884596200587372496372297220663257921428967805120587072096277831113319067406630628785283369961021859492300591800150655516229735229852325453141004902643221922288836418259549925756010641270590649708625607324273592333949293227661623267039251468174670715285513256092917474856925334360865751718706206995382966887526592948835237134559059977749164559232328988488912809491526260119650355869162995225829220160534992057102817150637381036311264064105606233807169226583121435580728616735717134863976730144745889643598755291418526646644384724560023423037709478357995178503285053042655202381821)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4197814485347745280,4197862857148481026,4197862859295964676,4197726517706636806,4197726519854120456,4630212839019920905,4269924875272470026,4305953663701499403,4450068853925101068,543207871757837,543207871954446,4450033669553012239,543220755545616,4630243625345498641,543220756659730,393666774580755,3981536154948091412,310712679785004512639499801,310712679712929322119511582,269622631183768794732412450,28188912916191249415720,3909531332636327465,4630177654647832106,3909531339078778411,3332995813542215212,3333017807532867117,3333035391397412399,3333066177723907633,3333035376365026867,3333035391398723125,3333035376365944375,4630116081994841656,3909531336394423865,4630107283754335802,4630190850398174779,265991427100934532141825596,265991426992848141084933693,285334240503047353600982590,285334240394947768404557375,2476107382894164710101504376387,3333017803774770756,2900529273776127557,3333052994590621254,2900379739120746057,2900384137167257164,2900458903957945935,194651372802360575288458836,3441156977833557589,3441139385647513174,3044734649991183959,3296967015181074009,3296967002833043035,3296966987800657501,2468265085220175454,2468130931916422753,3333066177722990179,3909456565845638756,393660597943909,402469307432550,402469307629159,309520136673969680592420456,287759176700890805498822249,309519841453954130643533418,3765460118314434156,302267467199971058545213037,37783183744840985624174,3188911412866334319,2972668238117617264,3080825021809442417,3044796222642994802,3044796200899722867,3044796222643256948,4215745300034666102,2337513710559445538330243382904,4215751927169203833,288967807336567059718389370,3333066159469379196,3333035373143801469,252695900208841591641128576,3044734633616621186,3188920201175383684,3044734620731457158,3188920188288908936,3188920182920199818,3188920188289826444,3765464516362780302,3765464505623527056,3765464516363566738,3765464512065978004,4197814496086474389,4269872090124402326,4017688111767109271,4305962468384456344,4017666091199184538,4017666091201019548,4017688109082427037,4017630921591045790,4017648513778925215,4017666099254083233,4017666099254410915,4017666088514829989,4017666099252248231,4017630924275400360,4017630922664787625,3188858635233541802,144901349133823219849134191889670356654,3188933395314917040,3441156982128524977,3188933377059733170,3188933382428442292,3188924613448318645,3188933382429359799,3441152570391609017,3441152570391805627,3441152553748610749,3441152570390691519,3441152553747693249,3441152552137080515,3729418120178450117,4161763684406017735,4161781306925727432,35274102256442300448457,3441134978205761227,3441134978204647117,3441134961561648847,4305931677227499216,3441126189897170641,3441134961562566355,3441134959951036117,4305949251964780247,4305949273708510936,4305958076243984089,4305826106662469338,4305896488559984347,4305896475406647005,4305949273708052190,2139414284150363155545570819808,1584734937823747352389596233444,2436561007091750084027724611304,278081128469113808173678315,297427630913880183925653229,288960574339203587943448305,1862017788374426322114429468404,309521021829217317921046263,2139411874859382312565744090873,2535586537648440792181857599228,2188929472002606168336065117950,227302258882196275537264385,279293744088092273029693187,20284826289905448847676945359847173,222468621639056402794037000,227299897410698060177751820,227304324917506126621851407,1881862307326966142293371600664,253896560878381844193492763,295012731402221048802197278,2416720103701300881718806069025,309521022027578026697703203,295011993460532464421453605,297429992673582371053256488,178940503226575527728791340,215210638998255837792583472,222468621639056406016048947,2139341748600753815682359770935,2139339328978659500904604516155,214000090081355298722168638,261148049256180663871881026,1584749446704686358186202906438,143569605772624238988365413941470871370,280502668286327467560157006,23761730499256014094159,166828499292906827820227497280958906192,261150115507762287208283985,143567333845580147722294597092966448984,2139339328387931393361793924957,24352170440183073259359,212689055726960237283932125161918971745,2060181287704068120257170521955,261158970233207414619783014,227305210361248067991781225,14929438187508089520926071361912684,2179035627817570763241108291439,2535596211121753634608466640754,162840815077736049401258238481679171443,646567599135507554912798162498113843416580013330906998,390028974789371981982905713521498164283085778445394850641869389688,6277724370165843471061116714369653680199899152738939453331,1214212565989171554516800363926843030126485,1393942805972002060325963785051956774322077,28041321078955369512865,287757109908769475543449508,20771623968550035493797628031811494,2535598631334360073257549316008,2535603468218824695829374123945,20771663611648611601989458031820715,261146573588835516111667120,193440528647535644902178741,170161468177813165923924059079623655353,288967954964510066754928570,1393954106114065040293544507804626042175422,15165900695090572202071140444275536405828616129,2367204931050850553443844571074,35273904049691459272643,20771544684762912596447036462612424,32910720952708175347657,19229913211965446164157943740514253,2139382852079269301783479730129,1039988658739559828047716912249919278890965,2476109802223452991498623008728,309517774391616823043768283,2079954477524385385892320919518,231611788749496740767922564107174304020751665599809055775593569026169752895456,20771663609228546569633141534506978,2535603468218752640433017274339,6277850110828690433699075037393116337434977442547296255976,34536322565486465269738,34536232504485276041196,11419342826653051267887532238575831983011676149,297429992673586770173771768,2347304792507642404501835005950,291386099787896915166937087]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 12728737722330167573589609619954958352675745926938668205280069979622066728946009008150341257525664256536139652965267435709471584678028791569936759732348529463508933290533000262750643768463617752296616800122112440855188638757628689015206514818108652808524685669235755023669503664288549389477784131283233086419944823610866699155212864281340590357904375033005611700163084525703672804083559877262641133113503948948091795107149687382735953734159907695275787676752936284575653798864310667095909727342564534944808867236994693085869910993760553755874208682487112235758312717293593733937244889090912572063051673865711561272908785344318033828861754565945170759001838375596133154194487433525921927585652359146285180173944118900053217823854737669146615385806987783602106022295669478260171800003440153159548647002299432413447020764556163006691208731227349927918079889571979391971162337982105974981280105653852825859704448097174083202998330058291521076874236036721361403358010112419102994649355720534146885525000859632911172127105329253787316609586118902976329870499121239998136905851330809965321803450051649986653767495187558367069679606264750730747691695075216594919253267402111122653083150658170480792567570007950395651937949747145525552812650709004160037962767257594826357192124966338648980387281580732209361937508557470379483099961131578961239405382059806701186703618841678864693774950521927880491749766778425992013016209301324931152797756112094125472252645077994810130491518133193172617215888176935982855340292152466859777683280656561814216746220482139199642987769741484924466844236851296266549788132216136450469474455442968424591432416517799229909546933648097551535297475080732813673368039181435898698424673867026773737954816677756691752092122003865273732795406882734567714279578851803378214977071294445680859316901351244406264932705671831689838890174724191503636571497029539544857594526925987953503447172734709853038160967138266755197110292006438173785534185233304204130869195607643387303579186739067878851282329132462619560284400280401312270319886915808981366053594437117695314557171541849790784815230141984387703358344196051337034541330120287934309656191651153844736135744169547799692723185768973886206251479813960039078745012210494313863586262673881828522805759246543129290162856913172675951952276287841925264013574781793353666754962931057858477673085598535492830218734830078598976957218175844602873633092003899596025771339013207006298415423201664085419035695598652916226811091384800450131646704773047952264699021816452710372710485122075465284968769566889949373643562825257021561212762929785310243868001906492190564349916019076504614451573555477435885090946663651764124952965930991110098675857891971745470412455365197473380859021316079946384103475706502290881181203448718651699963016305383098908705723982907831996775509736258061482339083984167163739033581746381381120475558615429339815938421061379255817321353945190137170988113744136136864596834031756621603462321764102264825919207036374812429524748538929940021643866256505576186189361889074489395722265298484519397139131566408410342990281582884579324984434231072059540168475129719881768192940507675971611342518067704274732260135060530486141632892885103762978226031050078429743698858213148410108824407959065069867582447663648170268980966881890129347804967513028463112955138838747372724407209226840597823178117301761996468128557066988699300738908922281546282822982504241768274282529338132589896360770884088895265908861966622493997473166811878106809459501835894439569807635223301237177856061267949925690382934553429796761981468899842971398442578170148956914355622397292463260670)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [286533720436622982919667712,2178967919116730649118830903300,1524572014448781887893434898007230931222533,4522067079435599878,34684058707055683256330,2535552680641041085551484878862,2179035627816958242905461047314,2535552680641041085551486451734,309520136169463166354866199,2139382852079341359376980787226,1214212565989171578701220236793348524654620,227316080436573298571631918611824427038,265991427100947724402311199,12982049528298380028404998834241575,19960030464274294592935722260119597,1709681637290838336725945496087432048492591,2535567196014765604528758210612,4449939106989621301,298632867258570470497599544,20771663582629964478425108410548282,309521021757291681923481659,2535603467923100116571523137598,2535603467923172352289665990720,35124870803259837333572,2198842661361722366229431205960,20771604179638571621174652308570187,163513948826649093879038051512514003022,309517479477901026290974803,314322507840171583240745582652528170926025788517218266994839240805,2535523666421370264075031691369,284125609867331494414270572,309521907543375366842171501,15165454163532204073131578925150573191020298352,309517479982480116350468209,4505251465628677154252946084819581174656122994,4269801719767416947,30993413601521029019040276230553716,35273453658931121897590,2535588959633141468272687071355,309516888839801699788669054,6277748302984790409886319812538769783709048204882933825665,549957456247526568839862784331198199611522,13738544065495780246155582180547462574132314244,261155133094205713235591303,646567598109646050530389331103367606692760418899312778,33945288105411483811980,549957456247526568839862784331198199611533,9411464431236170492296912973841939753723347086,332092513108111,2337443590205144230533671567504,83085188219319142924822189584050438298,233958488471912458624851263858265833652,697485954417884960794193620253702848099326953652011236,281706577618392367849554149,10385831768338971542009828029907176,19148654818123022965204587353260268,2535598631332954807236491755806,16877005108871725987103547402502494,35274372424055123100000,5713804938591313598832018259327031746499965458012135375261,3141197484412541470734864181072373922912489859286119212745491472826837,421298586002649786410749886250435574823529625899459376348360622559,170160332115287353573304142090534961636,9318339221375625963789372329560965269317515938422081634791,1952132776846868749911944624969054143008243494422015650828510258627246132985831132293995652589713439752507256927305297743228156101105,1385300352850408598648976522388438630846756920703135879989940218177182138430922193408868598271]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 5703342010975103208980466896064493082324495398630106791878308326089181669199024293416641008577023490877564455086164705915805690950062074983795513639847455646512290376340769589541456701509006429488862487774302130485149797869392441813599923306617449501337365947808877623161554930352846031655747593687535543440677786010388625067443733919944108054408473812100154846095923344041606103428969196688911003103024477253488516821637689063449312359010434829353724603604136720601879573904823966493604926630357332321557169247239448358545639964018990637792058331401632807075214947391752424796101904050249361622162633528274785233001931576032814773311296602571546588201069893757084339877095245322036394592790512297709486247891436360389031026451439614197070983659911160477221696900970081787387716437047611108546766634811296565078992557420057623182434508851767356268313732912216255185799341603795292741415972210220492228862955841954905462661985626898611267841380229031739041557674371514636011601133046802012704235181214923400198017596431139326834412751788639132198778966913397765168789847654098559753338770473964906029804659256318231153718504898702669912148378807476486360677804440046270361694201634483366708164382240803124367371363183688825045786379964612184249815611495453350345722283982570112630570243387845259367733882687675572047218825307723233070119629824328455933972069136733603799336570266533769897622783088004047082150081595644520473152535914590189216641204167347292654910403608988108815256233635763819646062081099685352122248724674565673852862890686718172666532631609603738077755523105880630051023837505666021887428385902126605654327302675906112092674076679402489313852595561711531481545993903657010102123422506623911292977329728752830166511569518897984045764519579142422812083011346265043845348568553555012181752662729952823013030634625134658972738340463301342944547231648794819563914371226269147934280419673667117450155225503581491276867617740007189467180901563642279307495548729948640954659001329648216453054927879352777547614376186468081564937848686823942439313935840977981697796872719680494443412983301071519968465479626087160861403243936156424805040627020859605027324735254355869348823505130350933400938082580495795515125032005190894980116373437794817080130846001240900115546878149070354760656927672204931782559625441449569118605818195655136444955544180888669307256591560304788537090983945021449632473574042599423983681481143449413184508531041096197515533787490411079870372482351821225490662276580988505574329314066356716093303642954725695464662360304792039104672418225399750111306541423629671004323099529642828438243862803826339221373917053379139048259655202792451977746261869258424202511097266166022435344010296546892267590746978291619264287518399227215081894786599995785815735588449720711883438679435416605606952129591217595555169379109379650443446101399131886757746812961810428177959198929770957835488810508500680048712010221829897462112235162071553975335888502510973060634051270176495524223433196594669026484233048914106013980669)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [3723878399419406515654096601669,46807490056940041001631893580082485895960665112175642543768179,2297877871589615669211180843636,28558900509164714133691718383452829,24407338781228873671429809022324144751841563776782121674463430986011624134,6277724386609967177909765338104595199871036449278501864284,28272518972893664643790365797799716905046227616609935947508994513969103739,27747831922914379166236754385322878,555400644403646428804307893589302266053507,28558900489821163078004112812983172,69792412859413776463785304488833702594541625557901,275159607195621907837771331519640650641,28558900489821163078004112812983186,1203363411144443282389293368076417704149912,227302996751809671010337690,8631781203356565153937626084782490309680453157890682307502,309517479045548845933937584,3723878398829110705291095983025,44194057669977331385908030876963334432347423683127906430206927,661556031496775177603317082190643787467554855410615253,38368907259538491637068418292226619998204437830665282402239454,2535530924107241687664913040352,231608585611218963462640734488946201433965515906866725409469485666144984024044,218877217007465114055600728099501800573689552299104611768893817846,1043056922712703372088007823856373808594595878618208793631656211052329100318903283054084146175]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 45743468434280938106073688723783109299129990725554513912212647090376788740537216957911510458026642485542951029019112004046181825834464669851659143779890814531962325191636186120362266547383234468600427679108647241678509258829733526962734260758293700881374899272291975126922630829608533039318232550349406129416025117309213468847360941376625520870993441177756528466575380121831071174682060444389601483670266877870177771645496969646425536845268259133336969245736659856787289322793417983594136245554344450563076264899884928137410087383059379109205635463538386102765983338560577863487671222122239699500762210226919500376937559766265549803808091503326145012944708476767464251625868940801384777419701617751060114795472197119007150406955106145871615973599519395817972328733340094832164479647596923226086830977594475661561246847234646628783633929870579604839801587938556831568654513844550788305232598791365421922141719777359240892188415872965442737920716436076452585626320526911265507654649667950280346559507416872569797076326280479524511384815903381494480804034495404704788436161972104567551429952803009706933524790369977562868277602044856261087484903466822343855315897531849521425675469296833714828129038756423631836076999747395162708769410659176438946880010786463077082645249306340513942113131042454842530066431282570424643390444820424874949746019855342756358477185322222602717960777562681827764839837162511905426700299241622798280477157664047023303747363891120060766401053550622444845344473423837057144149154939956574221692769730104899567113661605654254696118049676817230043767890354656604030120029686172430683183995747282009075938668114475809868174049467004600350373503171245926112278256190252571453917404692949984170142220095456318196486759143896197824707726783084092797619279889034787997941459802580051113221484111078892532964159220769014047854076263815016949765395006615055023667267839400578986871171972151176899928331588372391486547246912213880107660603537090880644296909346946130606994561725210294352242230627008600999128598379158981148892951452416916513345802342259226339380135680762496579013270096189450247510427747905207255518250673702440067565749093254809005321149259700151994143143731644745405801082078207122358301208899335349324574268899858665957509706015480045290161095741904481970723402558989290352312049543608704554590329159527494102044178860914889022261004080173910595740197647362999878984514182860048390777771021316153318007721162794632216845752468002449730308998186642466982101991291398734924347052507422177432968519054284784266387136223740762729281129453621156798866071333623358191212652263808545339670843764385599521885097453748447488645064234536523193918352677748073010186313929514113054031913959816907341563935800833634715016622156283674536570136920612208513847286968923204338237012507432987859588723290869924855154473015184985660)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [1257898213499792208667982185586,1393962748367885433997987246779476648936564,36907020028210853429990412179106910478418037032053,1862040760769246302469631132791,3783299521305050677263134082168,68696821881968798515293321596637903983519837504652,19148912316904749350100104012776589,148219307322186890113778419954778915982,295012730825764712262681744,20771663611646397596335467165926550,231611788776407318281915769274237528249364045796008320302341029121621605532839,253228318989209752806616308317693297837,229723652836768020453737646,227304325025605711818474671,1916577303657048633845954260660472230331568,139582773647307166123072249124260756808947792233653,215211524946524076824806582,2535528504486444589916928033975,2535528504485831964019036931256,128623563362609897829503705203651732124662151824572,2179001770810855669714056529085,2179001769039679858728206484670,267203747914057069894878400,696981374183962498649080618253984299861193,178940502614072778361292107,227304325025605710206944589,186182250858887068709832017,3138925049019740281174293971723267744385670732428274681202,26718483910854732847984616857359801733567643464979148637324726,5068680623119031551028404910322836454539519352228798141467955317818810,3370297782673924841792048771984094567623361887334820106176613447222737,8385973188634579250854657005270217816098096596,15497622997295672317423080592262614,18743006656268116523824427928143321,307860943725283049265298686813613793254421135197223862501427931457984459416427386555050400401356417274225630506501619,49217136873819863171295144276836913188366155010245645990217208,539773306946500151938776181719062761383443850056154157228828968447]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 61733228661000667498066624979155458515502719682401682120291434170402873723514851559674310450282385068021956410493543502540827624929749193636472523477418215273538455539577318830160249563581110682413055789127676761614066293204246065735037456079661281012404299307401949325566451151923415355961499249120748488496984744441343028888807461144258766185388201724755433985198162814930638142765997808909056697270961385598688424489952799275986647758951155574979933264814829134957368094006683823943651913457808498652215222252969913865045991052979393715341601278665143905430068067990429360172182879010940816365546209021366608118311174019991727744782701987511708695283855695522033822030426620156426812142152624189389867444688285634652701919972862888354740239083379241262070410861076474012757563071145646696466511188496129336933452446888463055333650307973101025849929914600332133206836878059523618454301382135178822823306918919288250259634325365606084871519082291811235163411604104553560341881155924130622662560671169670641001055894247260454473776940958202619760163429262543109027122598564278828359603646073333110084972848553869277467969626001952379697716147368956884588612239021630383564905827205588982008356170898521686675504325240484430751487789695451014694582306466712791776247329656918339727549561517575090308521606233072866634472622334652421200241777545490439753547890688204938047278214556447798306465945738209456484830950042703829532365470743280025614237541760073484758455920303519848192621765170661848647599363122379380284856036364374744358247591082689604651224223194282559843467988170693494368443026754359211676098893384275013206576674526802325625585639416599478592707883490348760876237786623972453484425928605488744438898919802278726678480391359397848024802730824854339067000114542386750832401973060472185669665335686454963757124522142964346083088335281865910575431479931165090971227762923292735929776671079059522191229180257374998738169461253599174105631664566757699477989211680505883570335546030832408629162163442776408216584598782434545633480114712868149827088272608478411556846228895732419582904382217838098230395553469770980245180949901383032796834590845973355190477335792110427069742859360766201195378418523836020335482663520768813719168939152820118588936937436883360070139534768198327612335962854267414239999369277954668489012789297741431794872768401977702262962669494971948197381432974930381227409314671959782169347834639405203822575354345505580146911855684406154229234468017166870729596040562676565654307279820050043874511902543931342314137570752704066433822361525875112720385367603454549747894994441413268308443577044287625207708055160215269433340297021657480858456828861677777857948437882969939182497087778176682235216309326217475588098850536817702511867755885213419121971165025792521703607159969037138881708871354327689831275758434384681403225546220536163854346043513728211863725469608)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [215211524946524076824610395,3763492480381300654490599147101,4305947072536495710,295000774993570393043650177,2149291208982562845188321855108,45676431418056344871009500449925340396292898670292,15701118573203650442364221067878255382579693272,2535586537500866839592181188313,2416686253778423729694073833179,696978714916476474264982386881187235284700,56272318288705391027986215487118392288798409607007,4209121874843481996410426247016,5002556376946000352811540720803510617968274504895884707696,85080896402660028639841881043818792819,4021687377888567887247133126268158130418461718284862080981,3525789856442185996880531572695,419078656654103103649416071212509112311543720965687266,1366659066207492733503746379583384257021924,26947248841662433427034153641656397252612286202622993520620385458610554864,114633656305,3496079295499336870282952591347,113022584820,102822037493,696982703330590948569117677810396588460027,2436519902286258062873483036669,2079918205321659540444266940415]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 263832115076923190145463777238788575344393194556468322973141817382810366588996033780521208842099236913550026436801906535393323281847611496501712970409297775066682649839231778248262626199176634015963467316078061201272234679853909403992153963624971579680413332180926264335358578928103250983296256345004302249812884395008671095382659131561761830777534652704650913556095730032337336356191924482017665675171881420035175334666010704931047454770944661944226299095789839782125493017890092903035889208073467567407261078377826230217917252015264435789969477873295030856000451064435341398607561383240250682653621590277883637012744301133629803935570528338794941443316397709002818924577052539983633427328908052879768901042282276052621146102169925467881890864720427281985946746319344406450225108082116147292882409603143205559541709375943094241670152562706837966341050621551934751350903129742990892846899355870421892273975637590740601767497179194618042869772876509362972314731482054507021137447431943217705576624048191236344411934186449155030818188772384242137393941526039881121493610037806609960027776942832034193541034473537018680767008121871124340280354733195999406312758604449709847269148310917944676397234078955073658755713525504142288124428010162842552796001182979134105913829941198822775033420571330143041891814574249116230056425548660177721898488164550232864951064506597129696412820763630502992750626552533326042025512055666657734420564169063611025854825820149775022944151313090513146201097895741452162246021180318318176645765603188700089911722314014255542263925663284626351865962893554019320043310064831067537387075700769063582204711536214872373030042620834362896958819902276261222397789720785876028462790712114175858750540115943939344014106120426649065594075363380490596282032151682543444289911424847011957388361609666798048315894080354471641493987988623623804570442251905920412463293126040484656548686946444239161990405758207166665825770762943996513809602146125372729500773728232587485174105431234960020496037302137013555793719729213813953584020629901528068063452298719023389077806830869564463923476026300284554822965848439362176185824965356483316231096149587722087438458249513744705442492952875061482353638590609026640362186301508566171206619068464166834309075897235122183464657627691194107283754687941798528429800264145170658681830165672760271410548293131530603018986765686067422091933406571086198300448425121911372569996306643014387178081155266082698157734758614767438828505004632748816451391303419681991961440335887585123199231693034257523710615168185001008565795941534895034182387175666888734181481761394147077302341586159257135830213186857380273043814892520727695694777133564393543366683449678064318802905530995017223401433179481007601152708734157510146390551558374899074709945698675795547839366457744754105053840)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [297427631382437072156182552,2079918205322091903617055213807,1214212565989171578701367990889923564488962,4505251465628677144349427541496032045006702883,143571390723706983691033610798794295590,5419275427980516241341764097527576885356445045662830676268,2476107376105762890976389384493,2476175091301586310109243394350,166173459780890634394043350048433981747,303463109778391991545776478,15253649722360938671041627298875746,3733781915305984538622388881775,288967364398536516628859284,278081128271184132114958741,60430077809175994837967037263689225279241980127726786432815894242949040948291476514710296521693841919]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 37615373348722384359238956411180112412255896191154783807482292130108338145655106207581664408230871083468333887339503121264453497130121203011604128312603841140175420903025981266677428960623956236740664452457020262711859756125354560022506194576346240202617976964334841573456183011555597155976740643523245807794562343238141030703169731004352327700019019203540549400935428257040283955228907109434612316127524084317108910192903270356800597715758997667266546865439793931119605277646922015801839269794070202836787625300290918933430168452549062932869435457987860505726423079968510893022129793894585164560517893278050959173629966469400856387906744675608601364033155123492141078316428382475846119213018353613450565547680906921945400346448046450985602557812229871014229842753726752015565560756164357845875703298480677272465156233583578812010258458029061170156801991477567936529695236539232439678243096740914542766000858953096514061752062509392598479068266694589953774019119798023869799040068365295581450823721332501599700622800651232215504947028912742996107379676296043723266936181357635834504917253432531985289267035458687987383237296256198919689111568016789037900909953550811738478528166843140510137260462322492026716255062435117571893385911366069366868002629373767162364943915358427391190040662165050726221319347040951705031933949857489782088323484975433472621225515028352887423169192496390412692295091445799990708318521045464201891985866654370996907786495340481079399037455483396087442074058274642554747580588120060493028557015235000189441710291112409533707016069860770694181641057913323731016969019621611797299561457889598923726464538005739404103395860252948811988195160806572963066390504232214640268639280048012621609045831323357836399432796987887717570193243104190686506025521075773929158972356778054876010108531125699558035768386229146328536988837451853695808138585476750837139830452363650979511849097408402084785262176811116558688946681622031500160236220286923837225376997598316776432104362676788162283650396895610193863813917694426136541873639424046557921345678434772932389253262410606541442813694452406202150317993530040689141628918279900379153994403330495214354048883628183955974153067079553514538963540311156619791578564024028748950673115770479171880997789701495078135804246395002687536751269139588716622086131154882617876066405199179839847026919341530760889920792552840966248904375601150105571336406567316054951518501064327403006037933994350447164415415831888681970686855623199997643174204149555477565346296186271689408966947629189788703755427637123106341345937632357922557146683657675936347873304164340476452751974251809138452370902098008813986843613398784758678123668001329577250154841806575737610555982122162929803877824291788286733556915264885925117102521733791196942564915248942658765467837773589126910)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20365975771641299059039754670262825,170160980676984584779034500592588048941,2535598632218290407782499502640,3397062224620361103849827093046,822207279377142393703076369439114132212284,79292173507505839827206616954188084152587726375486,297427631166138928536865343,5419275420672606467043121673246194305920320133026040892152,4149692291362706362119788448540,20771049441046023515519247469792031,2535562346734827625166914177936,261155131941134673973365651,5419275427615140832005714973399309040468349128333163351010,696982703249649489134168797501668012837867,93907189864481980011145250216502552550551405448172,66719024324081929854763723338877527648978378404072859688756280186878124412200279294167635921402874877,422930027792131323759737439698433247475997607394950779396124331007]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 47833005288259985278560635088406030716807833058698118803476045262788519407830674836584906850219518755189776477731251332640643282031168279464621569846769907203738073881140923733676399646640646726477299918361431118069960660366544202412668749720336770132533983811952329369082564134323711590244281293732635912126672027749264136188291016226434170908082954936703467707143514132775743386880940586036177338393652839746851828684159457919301244618332423926185637657577810329717899191867241327814578018451781998287204537577622770208159541856360394054365825401928133431150471254510995966178922749420193294958983318168686466649757079671648627732421235650527075188549624829515787420679501993697079360788236928806054317728847816692477923114050526996892674759666841013387212762766233886790716838246133791855869383518320053134308800153795414272830690103670680310829526702313067572204031695958723516670307789845412967668099671543689942844143673637772199291299381032221354191060472994715340993107223783943203747092749650566108432328958568834584119522205237576142565299213887412206000055860641073564209367929595568543232850477797793077465076862146964266316032112345309502186220772777878842117314007530234670810500103118292296064713661634516437940656183607304718425105297616702127988657101973627784148368777512386890134466706093715804449186148107427670741696120153182538169922737052168557648644782438942920623852058963788183651851794359343689680096674920552871741489725936518339144227239658821524333722046385662321481608612973514039726663912871376641175288884324272094401700753245085819730020001063250341575508960702600227414115580521700936219911663560464034425902821902360620129570810885587956564111686393751290973200224136019358807580264363484561497343493352702471236006793657845169546955733641387092548538964324592597741716621433393376372159159569087843721336941908933001818273034858944320313683754853063300203580150142888377709187035637808407226073532328514177992264323061552873849128967282122991696350712249385002183422957667907505612996012518650653735488138669135412728371389374933539940214804962197452998016205487813801566426491606968026370066398701959041439359607414151301728151397386418846454880101647775631013135626646943500841633689885390770315940162574979413585829571660208541617307185606509335246106873566594648153437160476501015640689743836476006497826057875291940642594725467866223598024615273454271178714690499541815402028060947499177224208072459726435298795752435702533577319908915153020343802512122896826995367651648357990235895712241969909926422408609254851360700004451581644325469963305771128399885263934414282115197621810722425934739756119226617598854494118354207324512074636665933663253017108289364114643065277978105685317746312227241593755280578063020369271842644345110241027462755257151329907068196967620708246856286010628951167280520)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [263574018381736817709796380,250273620558495683493514303,20771524928510009045533165497109601,26122913731888301886628,2179001770810855476200010042538,2416724941175538743136236752096,45311056008723619141428862634403362948566724758812,227297536119247087384546625,395143280257683154815965019562824309797128449475268019,207357881931445658733041848402062486818070762534561934489323949551,282921259344760264836664816,126289641589672970918804983718467096063]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 35148211278015407266238465114652516883873938867967362113488017063613623701809252260090184227539456750193633439699652062835146963118493089889571960968200453408431558191361768715509981525632194380394051249177698920088173106332491485646440265328535862027789711086340825137099545335109973434055126984330545058136897863991182319496431606993827613889152235375406534494671240566820564605068830115823174709247963640842977875293990301470071400708093250437353012315179996949312446653465610209859218040636546776065446276913507505643262481622506869261891914463538546583092703893293297313622414772543784677974808075369928341348470150428623465718159903316325023653503702024346789005275261897006484587858519075530630018326376760445010105516372620405634877453652551477324501571435383543106717228132361835089655537189832418824977830450264281758394617749311916980935736941254454963605143669388113120215585886676059963841330051655211938797317022438643756486759479957919882490381891464898747357456243039796297148906089130739521717032820499672493274959760448563734079944433005503251024021559167885961499025001001258864730927942823854808782920699442141947595147620969103932682868577295457434747597551113365589215660937382496397720048137440897015857520220960973101366647790107532301450737479380438478684927974459925524513047456859324055230555755869108794443167979627798978786062276371796534065907951858889135915147684965878843262261238316718734462040041575374591295545232765692100443574228477952860259002591547964821569656198360827340059743302951101741431554752788062500760485009834159760984901442410719659314943054296586929393232249883860712667902572397194760136321313873502508289991559616664222990647121494127030831795190512951648247775360989635714028424776482724936839035381564454949026826436789433690030216322390446599692925814847855622541415092968120198441460794311408076964153642836259551022496537352756549766655294632091047926949222014693395551108236359973483870607987811915189990882366820679225704454915879269265958448946680428654998278665168995428177155794924014864080707162249100355774049136181794366973934881141935804318587218242239907210610815920838853126483271703262596453662169723361649753647994474323293385988595439558581006389157313795199078367149753474175897004907480782094725775277073086444720002464539910302675001140507568495610665998324977557939978152101107950021914392576471314162331598396827465656669441893908199954048689311552225186885679886620882817895195480720194700880396721489849223318206393925268389074557991628029583434997047334636554668676167171297859988256953369034477980094904353190385353664658815682668188503492002605553897531764497877036694581594182259667672662392570905631257909104784119660919279294571526844951182036205111729200548166841159084111904073126840652488583842175584249981720494753391075016930849652273044)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [843988009397500809115655217564417222594105,297431911243254758980144698,32142022397899472886190542563714095000593171950882778702794323,1465880602580131108274844880470,2535530924109241540995827781207,128619281042344424000567982643467833382310622547545,15416493375809273989673173392969384,84416120135610191061536125089752272825,696981374021416007640461382470852866133948,36907020028210853429960695571764003785605846257597,549957456247526568839862784331198199615422,362208704986884499693335503568317201089295984674590661,10151630637640440797016545766229997216504959058599654051788,646565771232577587561880428178046552989839391946559452,1881855053772030354344215728095,34676153208468201490157022056217974655604740515364004127252372798120153073,76333480751880814428497512890705878376209954989952658003513343]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 35285760524861137145194286861159502864450719775120663993154312177255590724292685634903859149546511592741657306261689760623478470884703267988479463780213838749982359572660414240880914269020764530889482867934550624354787554558812132808315079993878027259038159647629218407043645115803301611753862945117097769984652663007304353726590044742069709374781728948583631444738068793332087650766015215659174640983935259866343177769562596002032025465961411541724874217036853414530496293065879310703628511323405851172954557767655451420948217177819513039044717831640428943356528755960366724493416472045293565722116624604298492742795356666686638704020209455591645701169841115795520537413896006749794632083320600128973425998537011567533658337110906946687027304628342584319475068448430188480145303443233354543095866753459660965894018638859932119688440946864531925430632328739882765887740015585807336594882599916558195921556712456654624572725208242399257432058993576924410473954414783583911823609562564014636297463744508538824182774119622921824058500593743336995137203781235161015149122929261745272571321238250883147771888532715767015301633620088300725809486632229295576436306310116179542928746421541361138647213768306746574364487308633664885121748541440623152654777970908594046616185724246746498758156845532562334399035378869116581746134404812790010931737172410233221289440891435439438140570953272505908905358548962742847706351020695925168784132898911009085414705332784279499380835804688043336438837039575257078281921474750740523658022080493482260226957988976070628158563715692212601929803540804370174838400695292556223597927857859873470693922721035604313899113012849286265331205511560895890424606868563311090537656625767337471749075294646972165694379262452134914446079660929221996440872181711654546154776278406064978254901484699828534616842114286241538851677637874460574406228981493864980956430661013263716949539797026913622418712065678989800709808424134247855189696952934038744697494907410912156764088261095812064705589695166293915378962533492050025841679999944315720549535773692901549724844735539099141348007260821126706952062191043342895850249943379552541255640866485375546916752657008509928207208022046041986382584868485579375486940305632295015288360706326994435279299020324892742377596771008917261790682184466995431465149436090747592881705609718962458327569231045944326697764678527269774604880383463143362119576146414209047943428824267922491840165961872856002628740400283494570596617101700818425934317149394091164185778338777042624370425268527464301859723349769279917147926005870969753061720012608636153127502768524569890423722696790310745843040149784003468705652732725168219293823872393466983163619801684272244953000538982123518848312733460276918755301241017210517372585511195326846163087450795214022100931224545693590721362029955733057400)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3089870225935220967773870794423117791930363483580902527062,2188925842863928054217504739417,1862077030608663110708699844699,295009779274655323624329308,261155132914114527249059935,3163444984615905686194728025157937960067255065175694889145,170158709047117440191325819968521392316,3783299521305122719465619837117,4505251465628677114632820198589339232815927493,696981373615767788967370575634322064134343,233955243335930953367348563517127807179,33913100087572523981766689873875149,85080733846266708632088552369308717270,1862084287411306759111644631256,3138925049019740281190909646228746932480827272634571542748,1862084287410189730055487115486,2060145019929407421476946596063,1881862310573683169057360007393,81488440516912331826547758967668107009205654573286,146231631844632595875175642670782009592,282921554708838226303340850,19229903306032594525466783772103055,337353344267333423562557465888261562762714677323467969256269336995,135591316833769383654717208512143348147,80427056746302973590760540080161870271,20771366435910121099558135450718658,69999933916446071141836007817255401940070641910137618676869193860074120568599859076669344887647818239]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 73666534386784388929224066543027229538855628562011613644732587537782317126195034090888222884293484849271740721511782025820240509083477946536450420099831556627128044319676878272629414787926847545667515468317419840514631659196846949967128659651116428006494399662858347475434316883509057002362406601128920756791073148904487676107987442916831490578904627594940267543798882456384239132126626038005900148368355812756173640294256723170395490666665938499192824803984978078946187044140786044325393694400030974092894367045408797730674547733070867858023058310583659954615426641055042333062496505704994869103614472506621520081193460275106680368829006030264127218129364768235651954799526648042890488397191650110934397379031571845742533129500972228810451897949139251615273411495048199409324345777538352557617089206860496552999625327664533346215651929984415111471183541520633862085688327104172830244361926164414136035354365298011840780674194288513921064661890149545840786034205134663219383020428919355915687546261112630047162992873148865278596674033977872887389404962498488740851778449939964292211531039460753077742282228037795703399134989470572051199675158092762573531340244351526413760238557792054146188614463292112557055030783338423615993066375340629879692077412087551797576809074548616251679270998291963298101604258275924089542005917156664438764947152610869593669896950627539445698545993884476222277723307301547458028790809631913191587394620568462641884249304920559661294275863464985692820567394065648202044626894869914687646295130653162707801369372034938558842358109160217772582825130383985911461393839671939947796001295540728801213687761159570130306713476285327319515551035687065614505350710102033493645545764723623821092314705064362266711620275172653502895547133523820058412333033872857200161117597695781817815306011638059520257801744047895360747460837225184405783067807435878723446414107351934149021020600333589049558202931190876082849462899765200956873826269177210676243872293403655814354187224492217069305757189624553408321388170073928644917577785511947790595573478501045059819191520179899564149020727246942659155663050107585554922547238605502952094084172310612181923996251223499752799126445558854361797998159046919006756411187351271557159526724246561562963566170107198787391349551730720416316924512208798259407128609824092388848806373381213362154040845499220249854039198165948018988842408293622173505240481049974584962198019156400574635099624440702921901197748037905080538698076665612844761726467853931655166864766208046129015084614089096208135682970656413310112233124515494154909644157568110529896230279450882331595752725623149425381233018228520664073253908660876625325546583319860703369429063396110571880273566486493048930501627426351851630838323974678538795361629418312755155103523510624221407484166297199951448640069363566482350463937678349080184066518493019312157143334276396040062)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [24910016486184920788783464004709241253824868584097269804487185,3387273556539072474077889090081,36453720791757076976171,27748544975168081707646068865159725,20770772142470139824442782507389743,170156112898653109205799771462936974140,2367161405736433252528250475326,766334008129285576809480287614196562318130034286056264,20289946997321874497958489466885162019117805525032075442836396,30506011840789780536712614140761006,20771505126306263556753721259873220,209003386194512755153116541413003595438085333977926071367764595706,18012364437589522808855196717831164,309521317247553995839919102,2535569612687488692886820508671]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1029424730594704400323760296002397698208108103120486385195991089467887154777987769212933692290975962341810024749116872255349504180712502481260329407447096706779779730422647555486475437985328008498404381755555987684759203841887306553740859418806216445238412334974100256493729988362141688615321730994025519342281303960742591285007725826431030350853192832323311189026001456280038378390454188804491356086946867364401732852871085277110598367653869630932604562453177555701806035146141611040975968521261785964985879160231239588753293112801244633689741804044756778713377437063622262064987532568553048304094385028305754476291196361370473935192920919504433591400000397462925084924543191898395513297933026196619817598284634639639616031986188870510647017693725786598994098388232955221788568779871861681393886528921452865484502896671321931452804099691775037766897394114866220545907151292811145843548811300340494282498584708229652040024769787264369291377813814940721963521193835815697590359015365848385003715172790210251450379259247053031140391243568562907173282359854042037655611253938020119136751685801739842887720710611142347933867190879942313066625170078899826155812508949171129020744448895204557995959445208794625025512383899254071935005991550441232274601584971966027767361071211144649229023794236755683319131047097699061801562380040350189224566556297869826972546635432293373983083521652740826238512955916520582692707507524681363968199518902947107614107300556879960112988447454349487362123730527357990607350423136257136896530960091072396063703537535737246485116531851577332451775760943318985125965443457322145784772169749136674526511428640138714150115221935067153329184428793799114861082710844321984006101398016199816742474553178473736371215266190709783116310819263255086071247490687906972632845802821701933963698819120400647664785717011157277288494481744243089734590192880491284486747277133549280428654626585295600885063839052486895413606593169645823425145209942045535125792519574285449176269006029787029024165783407546756635021892122989822987851014446333625543657639128639504452247133695680279212569811804608969348092306248159690569033131520703285283564714036164407607238425150861545931299021920508930355524847358182402687391075263546500111396802697528157314908837210800998330691978340865324286806538368784173941125538403084576750200616731553727415512219659389258228452984428528751433142383276574052838811694834115836100575061956004340431229099941061910708917113050266358490346987545056404177355522812250329814991266791194719543223940622446979053571158862461347954900577094628967256404697827672890096975152282275590521352710731173202966789840677978791938593221774322140428752105633989430903194250755357342944794307865864654668641170227090782748950781422393939070146846969682200241952875053588901225398899501419485598532577)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1393963412008169172878099115097922611336194,3060294170850303987673142154243,4197832094177285186,309521907597321788165477450,3168001092075796836018831978014572937866010588514678235394401775735941,1677034467512700373543152785162905922917592,27586226269962689858565979925828874,236611995357477056886263443175060723054,1938403226779879984111465297202994679829872,67600115796479182461827101977022157983367157962106,2476800170571517883051573421220914730722180463980857316759,227305210901653616742782365,383427673205476335316677527131948821533937603394800398172189939130,11017831339306624757986869236072532311820621274,2297761800542049828148806178268,309521317193286483294442974,28558900489821163023976310447592927,3451278014120676079113121056426590934773326114328492171294185601521132,206907108144722334514896044147953576688882402627971444704369086875343313063204510077867519]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2313532595232023128019149542814554792317878534733982964670415032208834852833366709915656558112707139946773035919350946381579350797816476096883651751556227336161538035156148250757335667748158751057574158465231505828372679408010002808886552865876429294012766540174872011873856524368238162628369432971309067444820512477513743342169137583635120863967332256031864373897338368553528266337631418293588081696939375206536853287224445766873190560094561950610837142441914238633217504621093171742322181438289663091041480192091145065726638367395544863636038701328461043364846985174034825481634688630792676323258355175836921622899447812082368980514982047312720705852615036531983209047137645128176728226581972114650270755153153421677742431600537780728651422292763857217762762769090861718847985139733562294157281980809610936822523820960518549100631669499840794904808836644122230153756817523812126741300988400812510065971679713482185595414307996155872701218633663655255280639942324479945711677845704938057833950055691311264486544756076259744224427825136360141483798881014134783257968761582334435178964730784992206823052991331259635307076040257136309836883136639547366785230847079837595468488664626787881638029146194214705649488838133265772791998530610056800269980741767633550876741593366735366425505636632128244659581057410678769926818511197832922188121181682597332469780230551246577055602914565460766541847590481241410895867800922661845038372026635428819609766147480599565676402131667506271262587302411871334335997424113119976092684335392128775844166288826663555240379831359075593664252151747190576279524237460272183982920237741176101410614506067507642371379260243254266871475613839275419148550971533143641409204846758305585704865908029215957741348764192161870920629383832723417024448190683409998348968903538054293413436300407195337910101045769137312656773732090040391558211651510991181102757251375298491689509388776586916141244968041467682284388378398211207528974164811664721705024426785495715084151630909933708847364550388873926261124022421740120489648164622936897195216013991359774163039289565689662021025010271866315734867758862239049223988184267515278533113544717509532809892104980644187491566748389478698981757872615166787809447770402561146741055287685956185764290424172775566866477574611374564300945735150708235148824601182192672100639747198746837101464710188015356771863675680876107046646918525856270701793940683223780773392580617442695195065700920217694190581472049816669408717983803855886357315794699098153287523517826692293533232751157903620493467475573193150309967604449813175988787091984180195321560817020927882382783040747477924253671359961236244491491888303219075449334479462782785124288761487455118101390839650461229365976344062149687223299613538768276543469174656635465815410176875861133494277447918999208919211167671047634232385621992661270149098307504)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28272842459327308444248645919019905227522774591810381894169169030109845012,28272923431328421174494949331876460912842657515292246318986392836827108916,197480836727441372557142573905626534699328675052459867302072473245,85080896432399607344208680686349735638,170161467454786049934808116672653580012,20771663597138697861373962836727553,170160413383582299936507903893625001733,34536322565486463112967,166214442161336308091060235494797244784745400957200336952282896215,20771663597139435731136911218792280,170159196122080137613480484889288038235,411048357058066169668949853,3763492480676610742041685415774,1862147413749195516107245573081217633113959,11195671072365865904995880461569725013209110437,178940502614059584221763495,1712162321723579674364123375445564961063182913185706980316698066343851,14814036148113713952927792676561513175519716993098867210283369220917824258717780596735]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 55125133420936963441519671392087966643579142684126763544887205174139566484933292897131961930714462771431759783892157022909067369873951487507627359076263154082082970801892902506404983685487746726640973610962113438486999598289911590125086409762182910424476975747183912101870461916666862962385098269189342105147882476954106027142725645992217750155315682007547489892873988240664125513868137986791043419969314176547550675898189963270607191627059384060672708506753987620680662254014350379028545035843909696143371986496519519365422333575122431526829916729602400400689000018368003282297301214804278278017551978272249252992928762396484773045059787104689176362632884671312543644180942676123020748583580607779489054464806229720629148422733661854833245097603361137707924072839080053343219014619930469498832187697338092891391941248765473800634557558103569440058995131846879206363605722054178691680436411499709984246316753508637901842229286385967422743554372059865789566537621606923067662854409836886725444627897777644994468159967602115808559839097791632737775002370137622294788660987115055520079919800200149300313139452862292728159217081720808920947039077109147486412041273410340883499729188370889649118305693163700924854230908184327582293414410152576517742430956208599138537036613698628492428119835905063654647700163681522485842670066053886779859715776850151664344586345987825544280219768659781993693411987265779279564562182963102547164973450699891652651359180738787734045627417639453110908997183029319846523593497714402371824220347394807675493236057892770981450019741138273521918756210763161219306771223232621518609340581824200438492100180994319391566951138207375821037639751124657391398400541815650565913069162775403758294192846723013440784952154846798613114701284837401380628800106865620771918404915163095394648815256267364394264909482664493159719661921566074810322132212989650675289733118802598190779123438793955945829780476457420877098441228525694160578627994147610565524701095087984209285428688647211455231791150921565984320947718507371541115635956562097844028260309873310347338959672200425374660574555659075701218326997275387844961115433212056813504340628164240924724595101039633510774904053886935007866562805842017445876012614728052978136969437121223612600892007128197439780323955175522273211609023096415837983256038785502218597909509923368522996233203362326549221724263862083395156000704337047501692349468934745906805222548245758322937937180582201310923762374885138358604890585167202490719438283151082017386203405582815320316562576986525618616911967978281610767422021551073342915331672088029047294501392461822590423053339781733629693477484999695755719310826299382113388880825824437672836697710006575722031787813548268227469934653753120612193953841334815919267884979620751519825530531191512140491754493457802640801168858959962850288251576188)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535598632220308038011507202300,696978715322273232442685178436080498792702,3387157494051966757516339894527,4215745322583251200,1181544793663738137769156596524914416605447,144231542195280534396027303168565631241,265987294922151439010519307,28964152526570973050110250131806476,2476148492572930182280358287629,2179035620733156281831045224719,2178972751277585727135343859984,1393962748367875472442148667154574142265621,122355966513232317889618808638255663951001980705447733306803756481853161563999246111103280,309521317301526822622419249,79291638120817755065834043360287882895715547535674,20771544757308350255089959535925565,5174360963117194666684139170815886702287149375,10142403245063541571758180453603653,421298585316004947517265709956485352971524501490313917385969097036,28558900489821162807697973338233165,19482031696802539788622,2416724948111604731999782230352,1366659066207492733503746379576787187259729,5394947053961360612090429616358578137536849678641788475731,5709671412660775642841675329738924394325793108,2535586541190810320817108834645,208698694095025348174894472289541937494,2476788187718478326155166006858949871438101996984068528472,1257898213499503969488221264225,2535569614457565370476894116194,658570182937877378986816580942228696264553105737734503,2967213710887182570051414771524205370416035480440781953425,1584742191379025358923307440594,205712377079858360215767046154140179456549644652477944188296092145,2967213709425546992133715120626817253338492615186878847474,2060145019929353439854069307892,193445989334196404470045175,1399324178616224712863964938618876446923261,170160494374564183968124072030720252415]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2388862727874347923807488603943705435218134708792751451454439830510851234871869346482222465439552053753573960905263561774764633537720638235466309777137628308302715542610216388932030950910847287419656175584777410557738828978334815532072009858884679914733145881061113255894589618417146409580319231571341064888087429164878771918946476651874867772142326341848386183212540289013127489378598764427513934280728643826845910949345187541211772735906683018926081858706213409270606761169458673474794884417003475027062017798727870362581383276375523163580349480817590236816508955630147091249838951028469372806507085962990318912123501128155319236473026019032013136360108595298468340412074369022920701585448289195080217976210146673258583292664442981563991584664420035329233269697064751035007757993488241242301479481489632581168263886127599150508929893273163252043253058261893307414443278560500650809877155277820157274637926434264127844942099696985990273655777483153279866346455877813159056221552530700795208069759205747632302183308049820837328587823059188475909822054775654704783820241459881407043376413675427788610702528280481428638637247265341797652573943352314514255115773002860959062499027910598736538230222225820566984497724827191054040186691709456240239792526965070876965646233081985758784482074408229830083613040391884578073546036545644571018532846542216660541236128616136809332963130876564842386026946423234654773463229071595787810038988041458625072954776067473590944431206336411302580630171478797537512251959625143298967981203708632378403220374214833697014613562952728933348698273569952533161528332495742239428719983414950268591593777489193538692921287932615277097191438984440211306812225026980850069430779217495599297842014916668052511286490260382454938337982618779706473723227281036012684401829225479066425353546900722687157173512677413198968203206168542475995999820275665445949084179077510094803201383002069722896571004441013683413844162246062367587129546560674262575940314322739057892888979449863966212233903658445056726021598903098920312598133350624298578609454325481946695337008886609033855585567993440362540011400256575692362363451743530794411877443191811860557010178594364108380810802302336930165757108383521929682880971630938311663162470523442285820645262815790092579091206745368363346708556306538227324047873933225971273950074568766383848183413835118018157259903375701635349085875876090546108062491101356645300731060499200014225202961813176485661351517992584863056184147800471034374453347117550168625269178460753819598700492910018256036709462987824737858853363446916954377380525596140542380443829909505954746331720446812343720476140589308156233335814553863825105378494625777001451557764368518717252647173082019145411415037312717907896526668388505542363630915301377604330605716362371866742434314798232307113524372112476788086634440671567340795875997921163323113493878822884699638989046496150938048797728255729690101741124)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1393934830117289168279579051821067371829761,2967213709425547106471249186641609661734141694982647994990,3783443383182509027734415432434,421298585315837330817483503362602408765429936423355617794480265975,3367337155829680722554127014709,2535528504486714880661361875766,34388009956585592347573,1034580697397532608596266224913880321645498,3783299521305050683860203854779,3065293424039848820027992292338565016391706528302383094717,37782931523471180520383,1822441188097977417226865105856,18824235340775347997534425465772999,265995558306801545015483338,295005647204031174551428043,295005056259517751550958540,309521021180690184077532110,5174360963117194696409209141979780315047680977,2139382853850444818098602662868,3763491271455481050865130691541,265982276867214867973430233,2179028370720229602599917738981,2831084029463771651956614141835790152202875698301195927871769949759369222034152429,1630548940558150569867558730305983507668232805607261678567881056404736048095681535]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 404332793111690703189647051395885033565189743673278973201658859803800591564592683106080509207263392403844652900430075735313722697913830263353243951399122873635070547808250533663528216753706326035159958878451636897165002771757858134377894152633095196195462152300974041597669016624573186343410539597558432026390662921691478026075321097561257485464471502410341985234316236713907281128004623388057305331475470938034189699947421371206318048338424781905166467052319204139880305739902172966125666395198520164992852162133211267981932265980473099051489571872369023954583731261069031386011156820028773764441022480937706914851524945503829372662868288518590173377772284985107382491145418027045620514651399661046651808902829120778416036713380621471380693033806975384862299391448384584140617198164980719522468401627037966256710213905200327821909765878723036203779356705865393475512478891322757785231386849613222988233792265317045334780750505877817605415456007876565703113592393759270996690510885300233586315426361148186759740474756974441096759571229216946937435015464732734995332232787075448739182078503311599249543113607032584493284813344453397231761077512719144543674532395692254684952603822085952586526461757934692932510751584047013431905215691648067903146929757362138715518163868513054550563860857024727414432671430443031171290565322146851229702032023200098971363469323849716485398007854930429648032117186292725934777266818451035979604077489253568451946243986072268662467781494620332615589961437256918054806615530656449918849134012128005831473480003549531371934821425486164370232213160569535014413660804127588699748335204450526179777942862826349763176452102603398129260011595373149859801629789285065115820126797380632800125859917815634521305741898655047585640268317518673392735930328119404302665348651343409529905257218755766588712465817484528466450278887207353047849584198832106391573328498171070437475001323654382263775810743297077910601425739459325520303864010944618780819941299397305714381427472558067673122957833199167163081521462061145938135480446421091346021857148054915805618047733397014881219223338838278390015555985176258960258836695682142432199284720145585117078692700638005342946397330191148838438161160461323353949418719232698374352146282395898943644358587949209154493431637000613258273006315111781152040279490244850108899051277904911853903651848512207410912349106020008207047328102371448129582845770108122053233136388927831185005299316365826390886465992637461823375329762452230835013370819604630327943541067676113390911982546664379785403486383903725868682730445993227690831358719447714126850015772375927821303830880044430156458220868516210538932850580325158773120011345743737384430411794614033275929849678927108356388434225753469270609747140415894097829078818760019829739623578690998379955789366634418940105081390682876661520981113817701051397449084292687039888172)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [309519841453951931620285458,18596551996449538071575,5174322840856977451371709639765039052998990943,28272842354010396608051048389480595502293417417741230185435348856214248609,85080896363045947382709650666342571171,24795396738501280455844,1862084285050087471287615642789,357111451480933377348397710836126988922056922151451059064492645614,34536232504480978459888,2535567194687464722361937255666,32468539656637070859509,15254035992299359008612283017780522,19481311094466365250859,357098796353409316094024210948751811917068886354315388086227950937,58588696765509108260187,287123064924724095604334960205500669320,345581152806284550983657371289801639507908019957869573973374438669043651698084,236621812202202102685812492783981354408,357098796353409319382581322685601561792123539113915858957850238391,2925361571267481609270481161860781305541522516988186215655899910495678,3289470593193558167449044740648005899699224808186129588828456887115238,1043086765628375525620405092443592759348848323841092093346233817912851958944282908020223532535,4697636207559088469034048605494890321649297633711889570943024526829255338570759823066495579974942026656931327]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 53610638655078800976866992886307350398014350853262167270855129216540733621986446294315887541903883218785253927455315783184304117802593591533288113299644272871617398720591850658701300786220620572445016165697178920635523535568266356758917668353944540129460899085224661634877814385872097167274557987857313914328045573418580062520479365071373210494364740052536457244788101996886920339186532999345736151485670085150994153487983431606943670673245714952657321866948367077210197492796251339657211172522525829572354076928443206290395964326038750773730293794683424925009234584668737877802572961641513044139660005833103380018986757635872412194487480781023436734898644354600768695598470130201573617132924862564501044584205758365428413771374456456162229974951363463837900085632147137507165734579138524686844871796893419869281144209893542217092939369601522354820487037754046044168214910835343255961812350362653309296204126112150098223978757155625402878234192326221056112491848078182257216534089982786999385547278012217650090410197705355479024978841752220994220575969406948387266514861122996656939676184612831192942743506772887649459462026152866124120574334908338218112936058747140041254057423319080019787997916412104187382631023377332684738089512212182005412560439839632658296736334016325302789859461176673225588651862961972798475519743261051687696456259462779716907703188377487725586066182140313423015516563976295246196874192639064079425788347603858669815803284049454727598752955558288984221209007556752997621405136949572528157799085281259200150143754072812254503020405086196247475570061575196796974991659827263499312801360507824952447916939911193825062889995054410465511507310812872649151936621176473800910332728311070359925398563896878288394508722802952403713966309090587619779970106943521787732523199125322259104086824534067201035015919683640066135851684101870566342235588426949959876306922750602933912845604597886261395549789865811317857860431622018952794837584511031130536163761236240549390750286698738951333558887583724878401351329101403074898713331953282953927995969768499729009978725392210369220031028823203959098174457280415193617107505092078126721036300973312857678601296224079207307839339635260251645331523775510375266027838385720248448770624574044853199438018337271245574862537482910124057591445460586914408017058014366459315290231716533211162235862406150981596729980480408002698447108566780554785504112684294172890691553582872410053634782520071417256789804514360518434506796583007477490458315883327695862542465463411654196153267515512462748249405706680651028230179929792785987610808641208399927549916524835547301892238771934069103916396937226841477858280445170131192512974757271731681308941679476398220720248487544105056955222069281885547144443384094939567052880200623432169767884922504092709661908604967117785411655692186820191713114557447327640237783054457335653)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [658865095573719212306296994030896693796504,20771534832029731627527569276624538,170161468306633891232992272972762734235,2139382853850444941243904974608,2030448966096610019133438320402,20771505123888708074341511910154076,20771534851374907582130056791613283,170160413363811540364402269794306056036,251482546378110280455741285,84415795379343029543531409423194513262,2535528504486444453575875583855,17525824338742845138919611322621816,78926619550635449425064650664673684186272040083366,20284588605422479766244762825154472,2967213709424431933093058082600945228640107224482632556470,309521022099644417903714232,20771604159091850724716283287855033,170160981271278016495393566037111693246,302264220284781501362626508,34536322565478410051533,20289848833789774447879455475723895236129157881839173895839736,549957456572312552607247613907217249263615]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 2429352654775701261541380387085458566056861383412306796620255752282694729139820176019542636341612610189878255836160841338324901377836729174784718263816922928845471148790010669607400774402453667930839801011862698033664733557607851302173121144565566712848760589920919592447598019873391674199784332116872959891868710973033975795976471886508638360059011410584465832067000231288218215274413478346060707108780347228395062125075721405602550544301365361234457765231810271730056200513862626514216985902238818995419803522088698483862635050907327549873879384462819983260813432057805942686748637460338973131808704071553384378185007902540803013600757029827505336462406986848612108659638895300571694345098699034924289817997049674619926373957393410957936112320096022618506412748650896185034687414182466306267758216340645163361638170992104702571781114686903588096387315896488343885600198290749195511085810038591596274356531989782140897053631785293281332325306326981570463037481135103831591600851723152910438374810226141390387293448875899285356018613165934046120142776903266598126930787653560067897790157426045388365265385686530026130764870879220124128477482224699109467598107138224430488370903778661217655231293098853961275894951052934492497010176816435530125475173599181061551615101465017816245651316565443534765967158918632859195588594842667817840895344153339726777762215015938247257366529854587852050273850185795401404222052337626527415482003045613446030784255496117033592865050277874429280973155180693861670604844765592986667731030405229314684541302080511584680026728852159603815527678429317565486881094904252118120252355660651645225548247225837141904843877355521114794311259854638008546010310336108471853013478300947822810540219787387539945139748297419157643330001454839652601902738861533946748684626618836729678610793667277013348530224968318168336747011556157111597005705670190614254294222840027724397956218077267680412301328516257163991894229425887017412082660415480995878959798723982957535419769931083869244349166155583970992724253005694215310936241584488760500975416127087771364096251281934205068150457170362337527543729328420807127996973692720138846759049618129111601753472649996788221345274809316127463999619569111404448879562457339801742681533612769583752245565420689494024496529700647551071012329129571140147482537264812920749722781398108087689450225868113672394504433973811451176907437057541927159541729705670889224652676146031730948783412897791781081080141576541349549988439589347479464145503467900277031027609516317481342299385885397105701814734770182629614397957893828664022331189285686693875441904854659023734797811030291242041381752623591286578805982329089227082774121412201829073454826422663563620822388830354025719441608874031210887956331906267918590709684913237266827809151005764527142747178594701)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [302342308071103311298238037946649154228283935178743885,454574999820965605759803470,28041825482103433355349,209004189663522900333534695871597576263558371090899132494807425143,236630168396481928782963299904695984255,11419342834629717435670828586998769538481217668,302342307892675566985968728680686252819011275527348357,338263461937673307065292650612358360624450603538047110,4340533251893917148552517524615194696953075045722504159367,4340551210826036670687576411494419114638820577821592248456,565743268784975465208366656267147897290958695503093897,302342308071103311298481456573662842942112528947863690,302342308071103311298238037940603344466528079272599691,4340362642038781688269458099262562728938492490781167313036,4340329714040268350182137018927616211352735722101891686545,4305953665045815443,386162717001143963434333460455457764028312958047740052,2972677039846908053,25914941316966654734533675910197370495619702371485303995752598,31879288692395890237592,37783165745836175876249,27156814112127991046299,31878297830102413664414,34241048387993196060831,311025472217437674947276605997556802906778097001695630460080218272,291289261668002379809369507562461561299192550060053622589932298401,37783183533699854131362,261158970233192013135503523,454574852319145377717313700,3451235228192005741595001826039960208526950361731173324239976102748328,302267466641313578116735145,297431761831604795537121450,411049685295701477432811691,265991426614281858456248492,261150114426746624975331501,227304325025471571130572974,421284522401015797271437075662439079625799787587940298056637472944,411402656284819971596767075062715545141672254713409304193720246450,413471373767621662277951667,309521315283707463119888564,302342307892675566985968728680686252819011275527348405,3248549315490802066600730976438,3367459261470054914375728947383,4278467070700948196155867685048,3367459261469784698387616653498,27748544975167638985794910595899579,20771386279225018552927245278470334,236621487644023482079281198804541825215,4745241893438643968638427498473373068144227305528691724741573763260608,85080409565396324542186070927821398209,691530872677321210459296418401600739631298,80427462394501091991190860925938229443,249922448552422044208484159472370606276,126291588978356365786490441421923311813,696982701302300468184085237422217180799174,166828499292906827820281540474875928775,696981373615817339213923635121848692039880,9679046146374939158731400520604048405415125193,184557889125113169083256113077175671707409110554281060939197320442919829233866,302804980373313443600387326947712688842379331504155891837260390626,25311750997249668402248664194348909370525635376279672152776932,295005646213179884780282090,34536322565486464950508,1214211236355279976222443309724670699888883,4090253029095270880087980499189,111947931894,4248757717651027156438692487416,32765308862096431931642,30937186603768641300102674141565709971302561271088170779828476,303472260372298475667939582,411420332603306820489798036645731297930299998946340914914908561664,222464193483615634893594882,286547592640418585009414404,363697689491931661173801055407597665377489246346382152518649635078,2535582907033158461037272195336,17606389428134829904078548920492298,680641836936118580722173575125834830700811,362052183487934664920113078683120591240506383542193332256343089421,10385792185696870026214208710009103,19229903342308632714966078421950736,549954797872882535423000510619183611535633,93545249053028080751416586306079157500159229190419,2535598632218290407786259177748,10304424831359697510227923646308629,295005056259649692946293015,28558900509164714133658722028544280,2535528504485291532071268737307,1671701010163706639667585414492820265934253491511584858904397945102623,2535528504485832034396907987232,20771604154251276929176833787715876,223678138060719571755393317,35130401237668093882648038059565350,162183340676215143111669282402397380914,3451080531076321563915083334322437123413245614931495368595634830041398,33945450215193973842234,49618552503083606365075862470981830214825536919577308741361980,4129922732009881355041239884093,696982702843496172789981111226475985133889,525619979149635,20771663611648759716404789316116804,34536322565475725697350,100367099473929917360499226163857219911,28640030157249989430477396732698955,302259497341694917129953612,295010369642523277441130830,309521022099574049157308752,143572526677257799496838896751829082454,20771623995146403237001118296858968,412262447948007033103245657,26946156858497264764964173089870854607986811052086307802918462904748073307,559522975822507974100159328433941140901595751688101692879669977444,1017766366024558415000062848292606423134966480504512872,15255103678543313638742456420062008920461074793,1916614522122050365728239021614737618952554,28272842459327710742745019795517475424523364314656223148586660534000673131,93547256457698592356981539955834224057236826644847,10142403245063246333712832389964144,2198811229291168968606778941809,2297877869817215028660267409778,295012731402225464567685494,2198845085706867772596064838010,5345955096275116910142360772721727248643017370496037577084,2198847497065253061516075753853,1267796895159029499184875364737,1822429098544362923278727668098,85080734133484514815473901388221538693,1214254436833060366877486708486755272647047,4463129911874487832894739084621588969969063030464640475533,696982703574168036743981461126198185714062,230931693194456982004687247,3387273555357868333020803195280,261155133310233358740513169,1677069027765109367660732376777032851972498,5296681770657066896131698603515999132231366734200894513556,114741616453826454426903715431179524102084602814870,2535598631334360073257547162009,34156489002816344026854056889475485,289494911735162044944936700491167142931923576455946012710870991432326476063141,85080733846266708632088552369308885426,26946102900752504610451775356561497571179146920166368254634499104110666234,696981372398823239348327748524278115066367]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 22726210348057215169948728537523552411636831246680744086574185205218868577720810932750035012865742853192735839076111052014603466166859177994969245605978876684135489187779864999166389407207302514015145215295113995681285955858492205771971922824411819198714944562155487223996479405641233326833892676796047449774342955814595532089842548417348493909490983719608147156127912175133695050453130545292913864681772580426442594036554350250700886938819560793829988924516093823967028476999157536972535200973386342903107534981999374914334603026831811852812554816328477759320665101450981948453977280065032791136152971471085680035457457730268664303923924273401926202426119775533591392658645576182903119290289417868186403250446980818227485855402495141725003659914580778261728416371384732691966695571824168330220708448306087262223188626220662071469813865368057960876796530513881261371381777747095640544802158144822853767170661886414226822916224781439617716075818427108327134910062435755310746977679576315070612912768416668781323983211340383689569221887308868894200630714642880661383271183200137773379542232103922535381153932465657690362895058174096947325354505790413863777598940193370100375128791279973156730202905290960092331375216933258399624410403549505974212355664022724973560862563143659124273847379311229290306607119837662720675079287989636461598073284353355271012524409404114805931350813174992679136946231821259211197755834390047577225516563578574771117485773251704652207002633882843733286665620242791942322288019991622420895722125044441897133022550431462612561919981952363210910581338612998176808759668483952788047980190750650949796214648957547298145331840977953462337784836018437939533248373846350817386443076535030332102960819787070592510370573327626869239339573670481793828818535693113775128257708104284549302320241517942852374829822081473545812099645457802839558259680646077798787983365249314261401168858513775107908789430285204402866394574178105245179631412156935732334570320947966563405549488667498316486525261028011611425274122497101399354760531057493009279548094014144229521364136703788005734266451517521661828861818247202356482636689479607376071671375660809123725451142101572761898657682015743977999580692246275871626521401087271707621358259167165853551294252481253738571546965704641636122797103316534345810164238711262222137823587314749574631007938043961352058846097153330937144676188521333391857577341763401150851103024641894319658954172571618569276368906675342184683497237234762984040042237239906041162367798071143811854096054779847241050542164393443647252772953761950522697265320221298264795682208679726986220021640939669073688000553213369327320496697297622259059157260502244976836211350117284707767885448573436960455146838221428936745863114208061565743460272165986462577354634693130102560794941548781303043668277679327219715397369384551453715768049078406105070469559543770940952444639213904436636312107934717227824770719844466285666716098231496916753523120202815112519468088408649415547548736985426481211837532374223973081926048111358119921075386682587377685814734580275823476641332006243563587494468428934033038319432987076073047357292443293441259856634747967565819195318958535799021160403135942169177612032004253233905477477791449457172691622818986117031090616867332084974174169510092959435778789885575943840899439914717495178490772068571187714033839559400884965802505)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2416724943979443842336330506860,696954784917943419850766515666373256733295,204720340303353239779692459072307225257,20289971517243220665565824373333800580861405249922630742041386,2535552680640932999160428192579,338263461937673307065536069239372049338279197307167585,1698682352608903326551126351971518583805140260288533065108079336088451,1393960087801413921185279660305341567787923,249912469606897050685832703600873989026,18760541863593903702499571441156209746550218254436739884705507166790755678882349310892,205708359513987538199172264628773077059303553684068999155379758049,25714123041425192010536381328327025774089730675653935377277923,2535567187750840335532506899433,994182977277525094577081103943276971799993185131101018210807328431127970557574059603494593535]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1277570123816748908830505031142191348724220733397856257497103693764273586583211750278564231153624464666041288234819877709672789142898839133393347556574946620942293365087070429453309361627711575404790864357374784898202639732331210652250039581561356114602648971384698188003490855919910504350253620860324170424731247311035144125310699108938419992592174086156313941117969020435605971698885894626595425338538845824991307915941437262972415066369884833693082813796745645568122255589128525662912629748747044783528750266537079515203884410273226897924268014902203240367368953009410688716381359965436300072271419685374596185531230825007076938529076580314767823435933641533123935414885022147381035584360982331746731064342083553139606775107680941745635572712120320352187573814024018453172043815843795914809217900280839009523754957020085767299781695299211214369180368405158849038608893272839408503902275703271009051281317975308294384600796163160228170218503870163901986559054221000922594388637725995223674762424795587385058789356830836779740141883080688084319351503703770071647865400305578728919973807942657675367200949189025138400950871857583734135205289269056670707970472910341190005302972818289366534822877602556287335892602400492846152508228931885496260498612842511785917359435231100012821685925055435953187266163574225325912305738234577616024257708583594500186926988054704017678855904475986906891512875746453829736852090429031240449121520704636773743258659427500814761079931399559142765482554470726192276922599816607890365200979841409072974073055354551286739254561510325160049844696594144666782577334311822864071625145721307430505985751800989261147411583123190879292745313607285999607261394060780429452849353012719289828646155057217129401556592269197837278677532436480797449392612920919710602010571090429078704260112488840388637212362969412471093651744442935272068698456074827913595444226262357332198305582603845209025883317020243638065225166912271164879309169100343344179776635380261041455293471686854133984764082381153942192996100276062367830163845902416010767273258572359205993189826435901822135368534130621337680180989348860373779296419062109130175762786578118144771939780343885378333235929739736343326446975609152140177306277431519320423475881425640321345509397048853146709762035642096279807759371988708715208865087835739219457929741363280784963301271428801119604165497679522199355245975026557942908839210373792390478785869442575075402492445901549502570364741248249067154590590307928387393862425128325733083613926922758728773262743540058967527437286708606902339043041708902701961852093462872407490883592824043408688304464680626351483097996116741273616100476746939610256855780490293164598757727874426011930821851555718790445684864021218984024312677062151980652898682684733130396225998749039572690689916190857976899857349036330295228313978141902825)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2178967915869959563756218246197,5040518369665793692715454110888896775879976218,2476788186256798244749055419624759129694028336517593064923,362048768131493601802366701020842548042120291903769788890971792863,170083657101078987987751000789294090153669665939158300607963264071309824779770,1203384015314470209139788884858748124685823]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 189785721419105134462557844912257360724075929579156084330942366826550338078869273954714929248871883447500117795131741428006752943176751048752624075903885522508777092456109672793598578779154928370590206908264302144703984952551129595075465840330579065132804542210434744538451867649565453330373338715566538309985824345612546372115963325487814323750860210074096039885582630520697286255511169191691409556970049372993812049559850683538326649563870460575221541023994678039376972123628727385347431731702320058161100293771425236066314815560272420878897579243327538625324653466427401708273517437755483228331553756987857593283351920793636945283744661709212952559378362935578672976604812640706756293226645105709637851059140688816673826716010429890952392908718120552161818436979325747122012854478496794287249738532346162914916931337464197276429784428386785071511314640925140538005133311009620870054985948264562308429049269549040393182733402729339591025943893997018268936220314475199023468463113594960289290741224985849670234114869026769344378688412263238842309419200065864853464365810311432007603532228762244511190380088893181884258236361309541559255428911032534487970152565590106003323936881176593487864798430779405675993027001688690257877518898826967334615207159213797439632203073037117661500742152406494019579757685983464388753713405630894476781359747452362043171250491326327288085438648689685893162235040060401420808140896283667942676368000199355829814725402133234530514010061131649116901899483832217607659410552527916225585480885521102270873630262628000193629355631796676662370380558665635687852701907730183200883236383894658703773802238793808171092308058219519099208434711731592624278318331556354251613772110984331248188583375511573784423282576346135999350830953706907231378506645561135264732978985430936868025275126054383210879162553590566174093906981327855796657921500830352746066051057447535947116177423450994465185864742013628272246433973741794431239252387849304381585196838561348090065355433043544899698750974461163285219774209079452277605451407195159070813108763559483970025830299816429337414204733504125980605389867128970356481420652890570229770438826629026823795184004930078825281250657122989990847915883771977416640684308471571112245539521393260959710213051905932003891659084331072676544603373520448399997217493689754479180508332565445015985656677767052905425521944208075193791221735266642308973499142651434420579168275958545671936349608859832590572266380838576510844116681588970061337762018207742052270971279342790724740215442530893410899583248442867099440803541000634139733426501863179149668999748024673919280010704661301937951485442094342333141105703130253665747940852795730751830131086863505854567779417776606182768079160941434570187166897129199546899580738268672)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [1881862310573575060661037983335,279811905220483191107787495941193787063,24307414707614080781131649955905666815950962031801366565250812,112540800397323038106628197587060879552953973335806,3065293424039670392283680022979771780217177222434016094004,2076113374207326630730841042053896280141550781082650227622224324880249,2076124896555926509427824774182656851733047525057064989030018290444265,181356583113603409152337898,51428148107909363363587975603564004956580659978225400903657459,199041508562133637606782115812409106199803455600171709529907826125022247380984,70000234387394258938964733482032031491695276692956210663526916494647928014492970112939039375890081791]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 35384916697245580819316349162812760029934692851538614694403221398796090880175247238029812600692381905448690389625117442673847253196651835820417074247446741077967892180478700169847150244707176038520504900308470890816283969152128487397052507331354658566665286145658787292584353524427538011886362256574947950877635724716358884829872872270599571188151066643150250005353464180681160779814913097661009735921525742525525867864726022197630664837018321927851255526368464216843909578921558820306745462318780738841887616771004748899890829232499145494129024245676969224658647222578515710218417309007343703907051372695296401393961210028154368783671734516814433742979784076624430043808730069614454687919629620251346858620876020285110913652177809111591737422534576882655316372314478865724446830670564456834430910365752706038524526507720409064081104875306956747948895463987161568873655912758238509342600529655326494120367794683896911569586129111202594728792240425690972837388233273238138667627462918016156572800791131499280146873494117041699585766836733194698060069853453864847196038587981691146850103948995018601563294023323225313476599437869036739286472793207549539044189880140702266747410312234752217324342515019603778474208675639441191202768158380785123593517015882083787607971243562053419221371519514952311014098011182375141653548740271721176052108932057536591307908196868328822338474984425208927993659043899576337325271977332356399197543221065811649062970630693710294445569069793725821008714811266145672049182379546794472908189666437406001449674002449585113946712015958110294859861867387855957842426364365978628593465377473316600854649691398921712371989583074086495495811913153286563989454748518793036680878006541438468010545640747337546412872541954199138169826015738324426864595783209802465461179277357659879873503228906995456016031621068947487868390440466644878644472510212957601202210033579536977324212387106424243704404181496468718360001491865953472379914198966270650967007896499158255591950044545393910911026255006432224458706692588238092545385281133688123694989118356696055383615757313011635020154880005465987077509841673471346499233020833692338196317666241944429487492313646659380735739525153392362114072443822341736854310551101275622530930021152348535553657234498592383606836505908542231411831548762630571686257579196868210392898209707116677894383522618130388891616460285975193245538052976954485066758394628983363671039965823815986288433539180337536442746842304328189974835902473025061170646704301745822582872352829837625958353554904812858203578260875785933310085575499295581726772772500116770814970963681912062943399898585611240492497451443615413305792181825682071563111465862194353244069206070357421207299763364922208124646560228479414838758083258068754680120468228545119661895911690663306604069948994758068724395179603529888289)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2942693780770399283615012260807747045527678092659327920408,14006544980596807131831995575203800998754052379,3114333281347378835751147127848581674092976874343891364242,27610301825936468842999156661926523152629025846620806917777055951085955504,2476788186256798266529121231415559233460536600502498388466,5394686646155821456988367504248241739317660688153091402232,1862084283279506311371218119163,3457612282501337940023416861930250931223574437713018251775]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 51850928439758022953957043236410257933966223083598489041584412496132940425078386974397977022950303629731832492138766397569969461585071896528786839503689245793602336260939045671802103828094207429509405353085835811539985576085134998600467945838869034334862528936077665398559250736145246793647887037356011498627539989006559621493247530887907062986032981266065855988509218524173292490717112829408012289022230497613173314704018783593573982452883440817290819414166932038234092776195878885352684176951585541939674838144839988663643860858210684759104109810829543224041557639847426031854463408415856324441281373172664229570440418289666784822768659511699714137508694488026349944738113544255422816327779683072498521030632668900067966090653444760446691216488852213347281873554738953451751033123086521340903786650725256469768247115744613624609859501705363043276228417366834579154508706971719804257629885053347442870514975320247269275149338838190708054369460130255686223535765626400224179249910093408342039325706163404479106768097007137228479590631867299365025274494321462687255881580842823015357791510739575088703445620835666095631698606731637091288560503148656129169343204819623821738778602687549434179757160741066727657344196489443556681048599372466410130206652085490556121490309993295127351806822518769459555762783095946988591571793350635202874239860374578972865377294082630931889065221502809503048891710261282886499020938581052161764742313162453587695433179626949808497007488686150557645898126336899503250250027544723408122073049939723405043841330995243339117151947574422194787665163526622863620508133409504534495774010564961812801624854181213160525956066585512072820859715125825228241335400685493219402267714080397078904003533418858142529549297573230426065803821924430635502852511362184061603303213286599853574254716173118183423973791054972727179210507593901563589614506508818275519262404197965130051831704476092324057187243438541288669712568827396951139280764908667533063534090801655939163290429996269671818092014544180673932121020618939850397105942103866999629231451863876671496770139027117401305033163078957099953948063180104998530055098296504495912137293329303324350123754413211454051163029533111900208133889939711285651176809557392162150425231237061263306098808019043437823784285783141824231023615891326762241421682600753748534015165380456912146329627414393704132760696802985503549773366621092780325507659957540907038738134702505806128195466253472093835626376347441517722510335047813767165085587098360953833239749991828924262079407991153780272666860857994775761154495583282242994379036676780746588074413124874930582550922589988469078394695868261502291705788483393632734851975948575972368261219471570014278585186042187290218832187686103894617641404353278523425824533212887563488368953255241840202413771216951804693)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [302342307892675566985968679153412979698978066811742777,85080896432358496339493670092348058232,295005056259504555800029817,2480578403838424846362816096771865846922910061517485507291179796294441,2476788196122112740807857786480610385988425388422546746284,1725642298873853549694203831768649823370717890828476026894036742073331,13113963704408069985121132128152103800838641102638048332073499514490776147181426863103]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 32855171407948700568094373803227326941445276037970265366675289731676460934988454631062837507356502188766288106786046406197410847139720803679387389488452743539929410145337503736831409606962681497776405316191065174191263929654293112980117549860463738542751687146664287100297572311198500604948189122037992407505909362234279140387945961084282873525216959510682859558651299511400823718678149723085337893776823739688556029789743169221900143137096404594540821537229147026959560590782450478323323065196531009341148122754549630333359932485143031446284411003103980465262943652959417659993919965258514657706247486553223165704189431115460937198742486824074996812596553516942763367923872915600858307297581815841214294874478812638068041199976186509013266564555069222541203948911520593528147362866626004777787222874265615762393815193431347183912331106494214025390033284507159076599467740933227489357541723550554063233222954640016204068939097143628358937779070778334983742733238380969997200192479769899705166138770483344572221496688928448470265775944528925470868276113833706777314007383249660294692816754373357170340140528989051611539768545587958424218458300029655524914205895780830955597445088103173998337302954516443315947181213329902404557449038813071280058316855543661376975740522915548464385800351910726493265884450499155419903891104008552688586227298480759631520547648944574551213911269028501251380069133828689330644996036221704661133016330094581708322536053837646591794529085098892882603219504221457974750333951662993552453935333611841489090061622493661627865099168231620697826886131174974987256484426880766033703593803538069426948538415399468523451161032402975127488615016593030125163806060002797999893727310311110995743568920241659312228041373469425193243332157825030245775304848115522019637923837227248624037072664198389665308579403280809373458851132514169706829607470968508417302393236101334494205949066996979612531803208199978596377695080474348326972189918799657392138284317420282881951754451525336679385654246647477789150414442617262242710317239329579690473656545096648463243613432349656901375995672924870492021810162836420374997035873236268535602263168739184165424767306417116127767967067885958283265833607962906312889754372533655202185820574654252043432178588578981459238408365125057598280201349075558286117019209990660601148179455630111837994191208246124380949535420250561246415656545572145214855195779956346239946083120487968187930879563237630320293587411016433564130111012955355602437522723728796065740385904967498928815997214985133034883579106911553372362773395858034370345227237303184716037153740867117118832001681969926391582547250857077026491571278396015295584737089163574067276119066519815107155456872380758659588364003040027136058223630989364445925712922140000701212827450882876918956567633711128143030)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [696982703249649478249851419846925911845983,2159119771468162565584593775771,302342307892675566985968679153412684515039692393442529,17606716251562299090001936396479757,36011359208764097850638,208999368628695808835817461551779970487016599647765033925623573848,461828554846790351815929178,210648689884566453641554136175841640060666255572785628104280665525,24296722105250441700380528407603501374623122845948878158778078905131199932,948683696300744879168942748782989557393610889762491168830901142952149498638790110,3451182563407751489545640089405964274506898874348329424449700192972255,153543359595014648491129821264591252960,1600881733751835347894520138399489087756318674595403234350245565849556848094899696,147561833257429197462560439597172551161,705946968224037526104730823932851629476728893760015780059936550399]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2010643808774325607100519973123324513335066508427351011368409434554690823680271823769696359222073112541317142145878462410561791342892090248737015258892517403835904353416292211959975666393526653649043247867747008353811485035160458646516591688988809547687467572184651650361239870260099927289967812657567423592536795178273649892142008017189916428806980824620678471208055250385757140841967500566783640282792954177822073750565241936822470791324238965988850946552159833522667707517450415744305450489737983061150085649766445223113942753588835861474886213402883826483979199302778505110510967919936386038336304796159843023322321416389911579315719632639798108855610932480505162205044305452923285589805483850588569820453185535793174394693000309281304328006989319253845723214058642460654176042832081467882092070178684442737991098306219983511327489366167455128287305997293035145646686233161235136040945663366739531923025617057830024562867056928513612204740697504814781651568575628413620561275221940222078149746876374534496846250411699733486419273416677978594392503642430891997278877503888784557538049722773418905700391724815405930855784528994243504815894938467449496890806674596234088010059487076801597435484529080692607930824906239273135433284334714854757269118700490612945135732223742862192491461788013699128521559410211322587225339266813243035450613946894410010923257158880222672215971338987680155523958804704913076957767995437871071276199378050190475329882771924950209656176340655359243627614956799767907649019126949285293596714159658571991223012481677402751848486002787186618706467476858335405017613074867704572509078213706308025447284479889592627900344980748815650033309153434567609241057489618893229871893179652157601090399497233346053628730929745981681726498980570051885184355166996596724989991292865688201182013370876707689870530761161452165394900909843781776020713460488375780583740680290301344646621787581118718681965488939462274847728301952366420773601012284957815858423559544816233234797724604786560796419572581130107280167172141665521843634567621421265369480038266028731996142657141218757003549573495647604594093224653214960675520836097128351803395982522387062151154623994663156198128008186160654041121180005830852404495245906492184432615297406836510828602963165376387037388435113022665561755338165498156184056343425721226502889522450357288059155355408680330745376201574432747390545300842403725135457461612046158778482359835178392185820851518980763248852528100706504135282490557706946819308235163541920067866288277378251079239254428359517250974440760802871474077826790725186694169008804807856417656720418252463047040443761889575475418507915675731123185231224399964071704217740515460755947265907102091743078679016561925628066984747826049855590551366410603188058193334257024218703058950811033720302286780479831492180120340327884)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [880090065169713117195594120722652283611590413229838562146085669757899450846520185870348611099,28272936899792465096494473698638448577263675975457624020766164445897059900,13915538398145051435916943726531661094399298648687769475586142798493413017,28272087478799346138325215142501177130851476137412350040927488587340574366,166171350073457306536847184107223805706,383160792236478644712509848667356765226524994009722819,2965799841746182525491977966947097750759327745063964437400119861997524,23964548478938780187021434929544733146762668140044324065327699735662194660,24295832334852728801977561191414261711824299775352828954947823754688229367,104947735333716583819172251070373065598290516377156864591663403325675360645119]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1691481693923744933839941295829150094943045244117635698939879240372709982402702634834104794001238937056558943192910542006828861456605645574166410872942975139443469635480205017178189199640140526174302424984166420169044999435572969795071817406406775792498642519078483717432655297415770915348278165602000634528793674765744373604575838224037113451865868840685397900881090084937936164017410355416814219387218471222850201215870187548513985865342517117623250630623709064960270730839418985262139305276679341360527554775650389150417710573807010202621826129159053146769606142325385665554869410224868618655110067462168401553213436974270956432165537810345799290100861926823285999142229388396570499215008560918104188183654746514924005160627471591097049968957011116261840626792189084551242753072582966550292471295877001085388690590498141847416133154014285704310996342127046548715275881578356244192755146583324618999298325487665852234793107521563312425594314920857025963489043009047732157644770250711788829550332841447148738063281128303264799778748976086635427437932403561020534768589680754802577418164588945575810827169246162795025444636585571326511448482953586280309314570177498420919068773519355581867084820265277708580589758861331573499741743191783013368553245235043149558192616192211031421991404521300346368378586811020749227843985180501441177201969230366363297710022301200836212860132159733783214398716261196641790926850048653056699886799664689180900977120209077070721804694040600125165343178270915196374544232136996485572369690456756961376448229689358861534973260258700169551635238624186124470392393448131379742589535429524088298227198932232643091999522727851824123838922160234914189337608858213529663379650642338587877509672472785964543047096703967862153064448494737041652831577971341329335378219026445736223984968634673934224417064169038034120134300556278289896351460204282142675738989547998819273709934806450570967216453847099290120784597390788667841870140277238298311190050191734816218666658365948985568099148688370256182789192916641772026557017981130678211518466573300393488393057117073403113295789800938153877844721517060664575369229641925341546801389919983916105310377865767670422465666579051433056876968054761615434686890676153795115289548278329090324496644579940242741634377727750537671064336083984805440327746058716210454847433194372169555815004466437801704717157447652876059258926737037303313122715632706357563174697438393407674395716586416213768350849879553472050434023166016743419507536747412324060262985062055332614608901425400268643758021823292598210353638489381073250033579894769752498719425427792777382745469574174011407348057354070206016079848812377904260429766524647678537985079356509420042401404992084052851203918349158350036114036984206364307451816621774272120682088443016951996944851722191208)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1563843121136947547112348195874380953020019501320518066045799039922180,374181326176717577183066409055147922353758944465678675,2942693782233328190421345163266145068831996970570713821614,355453090928832585351191424240888484499147011748540656078958260731,2476039675817737104523457884671]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 46687317078696249603590041772784130987409785811969019678464585462800130188321517098293806647299529950290556368558664791694731171285780913755603754625513167798973358814493681633205443336202148091183299245878246311817459383044729604731737063646234242367603845823611746364087234856182040963414962303066703968585845013480500211668591120381149313068389061444860523663075627360155197274750642183641643153935382966348682129497940349067017844937891927950502011436428649564679066910369743345077663824276096514380488584813408294389792891916433746380269339382079126866595467718057149019597838364518342276327192727669908991296752125178790728703511626889284218769349377624051675057661788488087362790373855216030673895331991900533106189112651671220492984653163702566411638018949310111324487531704280672343469002826289736851752587637115615311015192633501243219748880707679718879723209379400575349824942383894012818385026184603058852077689086160554289294191434479899804071433989929494933902182311926371735712397988245739529355792748966997102918437474658732707903341711411384600219765300484598944092353248526829423421105031435878869238913886625351226690035441973391181741259367546994873183886229920949109357952128521929449900139084506890615180254459872414361594425467355247583383364878273254296185695810189102822831774873248832860024580944764149562764939314739472578084499974004288917015174178768776533038088148024668315715109622323902554789291864943060433513522552804253974932283741842640222669352096787953599207513514071636154490039918623675147747654888471624366318308613684232585038160447504027864070784763637783057530932822267798640967461083529784852301683031656601851796011430151088884171031987948857941635291784696391165932727453633397061768367989826325876683955171326942565631267683793917505286753339594901968208995689859136596683639678018846616095949867411495366982581018277497515427882657381864947216187371504150145342317299787000639177562596014408182225375632977810192504957958442772191754345859406784057057349471024369807283980568152445699447978281878258112538930631589191796745681167218144723885288208018998533934638579390230782454584546345731165019485829384656956504870522108939917808865598265699593959781932082717784887818734412170766134173854234776254082500004166393718026081079974039089059855303447751091546504683633768587960429539729270978977481752802144664533088285936207892509811035863653432820575758840088294628853775153361904019353436503065972202251588629058652873362472515157236512468830948173333744572879857891779026618315350095937670316759874048128681759025180318466242348345145484392574309675351401156549364682502185299418746306831611702401394855051841314823081413183093100901784728071986824608812379145010726436944411593378399709385468471490)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [36907020006430122923091879779469321840213463823151]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 304 s49 29184 (Replay.Compact.unpack 304 29184 75928870209265326387179844534627376098682548734694104527565436368761540293783324864099877019856995329621304014454853077890584238941130565297515292495008964180952498587774515950333306360145164202548491859873602479473267900744245220682996574341057099978285426559046337762496027932753004314115098861616975085043330791143475495641226726735888609670352494599726816643181240029808335284533340860992191548724780746328375673131191658020947425168250196581796303007561485881307721286574063451532103923620631839645924412293269580286187348231158511649334191240144432908978665605844066604804984255325029579596276261021667933824501362247128014512492150541892898344480683842001261031621660190243838031752965188892355022117070847552238847791244538000060084851481492779510664793000661752572251707119929133776552402725873463194213340071603312514176211515096675066776526483173950637361272816233006634872773795909908833224974699164485184613446279237746502975654795170067394123246785125663322374492022318944396519297029829114664672929229496605362658740325778040677953092549232654455700407161027178003801481012144199907735237474014227664723311359067510217271051890244017030760061795836688762162267043281354140621148871390885388369585972277350568193158281441118012830105628940375879518077134253755194965595225256059407551586950456690965835824084962901880441271139881951513565983251268408934157411270567957185898044935600751987102663747331200381907675071924847201020927763181457469456738530493752078780651237236692423549926170740993913665306115513454122990730664707843441092736688176844845728088296774936434866566122179179843929841828371989033)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2540252960614825937614487949312 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29487
  rw [show get s50 29487 = 2540252960614825937614487949312 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = false := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h1.mp (eq.mp u))
  have bit2 : assign z 28 = false := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h2.mp (eq.mp u))
  have bit3 : assign z 9 = true := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = false := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (2540252960614825937614487949312 : Nat).testBit i → i=12 ∨ i=19 ∨ i=26 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=92 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2540252960614825937614487949312 : Nat) < 2^k := lt_of_lt_of_le (show (2540252960614825937614487949312 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2540252960614825937614487949312 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=26 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=92 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
