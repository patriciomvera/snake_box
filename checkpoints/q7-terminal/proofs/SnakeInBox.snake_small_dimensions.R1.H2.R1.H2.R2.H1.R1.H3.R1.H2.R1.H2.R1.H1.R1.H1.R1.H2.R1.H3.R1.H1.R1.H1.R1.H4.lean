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
def a0 : List Nat := [5100441600,39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,389272487235613,406864673280030,371679226531871,512417789546528,406866820894753,512419937161250,406864672362531,512422084644900,512417788629029,389274098044966,420060960624679,389274097127464,525614076891177,420060423622698,525613539889195,420060422705196,525617834987565,525613538971694,406868431835183,420063108370480,406868430917681,543208410681394,402469310664755,420062570450996,55572860981,58794086454,63089053751,58794151992,63089119289,63089512506,459650896138300,486040249208893,521224621297726,486039175204927,521223547293760,521227842523201,486039173369922,459651433074755,490438295785540,525622667874373,490437758652486,525622130741319,455251237245000,525626425970761,490437756817482,525622128906315,490441517404236,486042933760077,552014168559694,486042931925071,525629111111760,543221297156177,512434433658962,525628574109779,508035313406036,525628573192277,525630184984662,521231601340503,521231599505496,525629647851609,525629646016602,516831405510747,31947657308,33021399133,31409672286,31408623711,33021464672,31947067489,31946543202,31945494627,33020809316,33020285029,33019236454,26577834087,26576785512,22281818217,66311589994,67385331819,65774129260,65773604973,65772556398,67385397359,66311000176,66310475889,66309427314,67384742003,67384217716,67383169141,60941766774,60940718199,56645750904,302267762492004626020765817,274910391472250,266113224183931,266113223659644,266113222611069,274909317206142,274909316681855,274909315633280,257312835670145,257312834621570,257308539654275,556419732115588,547622564827269,547622564302982,547622563254407,556418657325192,556418656276617,538822176313482,538822175264907,538817880297612,279308438048909,266113761120398,266113760596111,266113759547536,279307900129425,560817778692242,547623101763731,547623101239444,547623100190869,560817241297046,560817240772759,560817239724184,543220759761049,543216463745178,279309511921819,274910926442652,279308972953757,560818852565150,556420268658847,556420268134560,556420267085985,560818315169954,560818314645667,560818313597092,552017925607589,3723878398533908750322635640999,295011697808224143180173488,398064284766390,468440545136828,454574999821002989960433858,468433028944072,3723878398533656513547049144521,1065642236347990152514114200396318167979369070098288855,3763492480381300689685440237784,36011917996005155180764,28883389355891336869634975299932381,345287726633187,111413072100,102286266597,36750057930947762262249,113023029482,102285611243,468434102685938,111950074099,102285480180,111412809973,28884102420234740509192335382581495,32470161148251430588665,295005647095979992025796858,1938453072505124126963317885607733932200188,250568889313218673551303019961871634688,297431763849446150641553665,3723878398533872666546276143362,3723878398533872686337485443331,249909873983393047769216939650610630917,101210689798,3723878398533818651938318455047,112486027528,101211738377,3733781915305948501027127824650,28558900489821163078034899139006731,28558900489821163059899554081837324,3477198968457203981,110875087118,696976719776319439693567222224401157886227,3763492480381300689674971222292,32470107067667943395606,30506972598331164416485742591906077,3909597323735077150,3723985993964926163634930585888,111412285729,3773395996563080669823899799842,696982703574168056091517481936670884892966,4110115687248704104596461588780,309521907741522755330183469,3763492480381354750475570647342,85080571636512317136627024050283909424,2466237714718169757560147808561,257530126738967899341623604,2468265072334999862,3855294611787321655,114097164600,3603145811899355449,25962752096817538851023880478265658,295005647204097169408266555,30506011840789780536686226666983740,30506893365324092436534248543588674,30992789678531565498054730271527237,39195906377,319167042423459685991584074,24795162540335207420235,29517817253581004345676,29517817271173190390093,30107896891158669955406,30108185147923100733775,3711348761659150673,3711348765417247059,26861305980577678692692,31583672463447323906389,31584104822205959606614,31584104822205691007319,27451601799733551108440,32173968282603196322137,32174472690159777059162,33649960036470056161627,33650104151658132017500,43388579648772437709150,4143711926126645600,3351060798986621282,4215751927441756516,4215778315720823142,4215778316257694056,129756600832361,116561923379562,129756062912875,402469848453484,411265941475693,398071264022894,411266478346607,402469310534000,411265403556209,27452034198080779260274,33650536567599693697395,33650680691583862575476,3855534333513404790,4143764709665116536,4143782303461773690,4215848693592887676,191337842971005,186939257491838,472847183614335,481643276636544,468448598135169,481643813507458,472846644646275,32174977212080062009732,508035851194757,516832481087878,4215875087778288008,20771713134087215073809799312281995,2047375332365407694500056957029581749096845,4486062474086584718,30992789678531565876379095108882831,2069153403604909313644324564816465576989073,2476177509891185314930331718040,101211410841,111411237274,102284431771,37635699906033354150301,92082573727,4139811735620833014505708589472,3773381483992414502928971338147,3050424501049752422387882791332,2466271564641623431916009689509,301058541002038669656854952,3763492480381030438512956445098,459410703171527897864081836,3763492480381300654490598871469,3169357424292756897252252848559,393640733708721,1181601951116881242089172329829217628230073,30506893365320402961618717065875898,547623098323387,3773395996563116707417011786172,275160580959274943604685319674409390526,251482546378110312668205503,113023685056,3496097431305398786334775841217,468448596136386,2416716486811801317281138250181,2416686261453242209024809800134,2846466286233031111,36750256177291491480008,309522645467146318597034445,102821302734,696982703330798930958641585321491863441873,102823268819,696982703574227489305465317472948042207701,2069121502376488532262019579972065099387351,3723878398533872666537954480600,309522645683396082896179673,4233764126655844826,4630230433353634267,297428516934245611226206684,295010370129103360006689246,309521907705489559727772128,110339330529,101210493410,110874169827,20690533973234595540424794495193572,4110115682525797128192438309349,2535609509748563508814213517799,696979375635865440794415236090391373353448,102284235241,114634297834,309522350427347328759075307,115168023020,101209379309,114632462830,4228957926297193634582754234863,309517775202462680950510064,2535609512109710710468713058802,37783526058004213338612,28558900489821458225909292165796341,114095854070,112486945271,3733781919438559667069225144825,2069153403604909313643881680776333404279290,3387146614605051960193750602235,2535602257226753569969767322111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 9607287344293151277197357455332742802601918025626841100712123182414871992996994717622635260849077045497125619431321880891772546556919676706691034849041923071228456178839939735605903996789915342489511786595435828310212798747025199203708308316426067267820872783629476301128350256732001104638367227505633898968784319983267397148196082747057106047815353267473672563389280578162363147286176091113776113545257286194302161560715765104471333417892462290351931210431288923886576698322299945249547118504956587293150934543285497058089693408189459633098952922721231611242634482461021977075128357749457976371151320676961386686164690370243155700699565154036428036663141363768493959834953755353455715934554451807871204398123332122327252751885696476719521530793192091259952534794952327998624588463093612714397899148659150124234523089143137978499359598069516477372372498493047926280845098725469181334644477533236420084613605632598532231321553550334311471955327948222317945423263535013688854031039791827595600204518655213901583030414701224531317545679903344274084722645717096200907903232905014036919997021262016636875642266884035306386823030492921927904073597607077879959015722369005580553883521398526247548954741261638597611876591888967379973988483330522145319774961088115687384215586374283455163306046052587261697541916596364013882401172918431354345872960927704771205627485862541674291668979389311049683138777686353184318636345334437505483310162162594716835709059676223301876403474216757103271328896557702799252462497697667747615078524062108866873859036473439090705154429381856644137770148788845446993465596085628029242015708965487913448093505714533768637586758465440126626025458822582330024135738795575525407742017884216497993623677445544950920847530156081175416966940714794942617168945314835917896459324609905711907270179889560345412541988587828701747823932234639816615976684826981678121994396796673130912924529747714800259161862203897613193442988591207487454120391200098979682726829594998734813767956182434888027903847020530529947509387689134722410731231562733673631545370849210434238033532482059627531848471887964802232461879142805017657057127225452274353754427774883653143351561366934724082370782786250351869219591937384603270085914913952507628050861857667283825877501153323292095828429382190961244243586416946892044702587124906980380864602803091947622914905581976694823038500008685031016601290606807953667309701499538949092258630770422216164941040908568059231721359758244902054882379845968043218085366651305282569393063643715817995157908734962756975908021159607674380789184924139402066960036315386661309963035531666566091117356039838527734071002872628946110169347916970115439167456921660472071143959244909340792444921170914466312414033034498614378878389191261056389477317373546929942513213363760947348913619826695697022282966644263067251174482163012045943907342088177608641927184125699332210632644014112017474899056039503044409000789312920758327473044431034087593743752030330863427420850710348749749689352061877787016906175959936790431974233059053386678933810530002786997559112260168724718323106618549658091363355398286546563074030498165741578794952957335012672261155285989702943427842187552443368860430719771008717468274573484955265756499803286847578123053466054102691698908268994535175061856838575073245485645709013011206679159953220810498066458998141919912505230330922320027878091217574180178107529876778242352227487169704937203088843711477500840839394540816820119649085501610524657316383551093585783291852594948350987044614084990183465505344111249854846561875003694163960956295012529093544836090189862276883690066107594794717514922680036386855807947048950720482915326763948715029452498210868999530530181662358814067108211766450644522586614432785625082094096410531622868968687575468618960868117155357113357897527422229821299482538835399004644657941121656815932981129322377287312829857792225162371770203641301790435603411969772567660093125215732747524970945594472099613532706044785536528307950635872048670943126022357567660682925379281967227884102811262200982721940941023899729158381298184760018764394711205816376221788403959856337245931768347885570)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20771415992205140432098727211340290,101211869699,3535711512562530955135843832324,25962752021863400147132921242685957,2535609512109782783455913775622,261155133526665655663464967,95841587721,2535592583753909079911220318730,237277583079404843588110059891242177040,113021456913,102284038674,696981373615926288814909220071280999535128,3783299521305122741461758972441,3783298311640982981925326918170,2047375331797450693488095628601432407675420,2416724951801295813707712205343,111949287968,2254171977249703566162127338427866926682662,2466273990020326953752115188264,268413411711560619584590380,302259202013680962824376877,308312096280054001072411184,301051014243997462827766321,3621230590160048690,308312834257920928134238772,30506001942105612290022095569293877,3763488853161065929439659823672,301051014243997454774669881,110876398138,82955899451,92084539965,113022505534,91545834047,110338544193,3909566521305731650,4149686241715012907255869084228,3441099793833660997,3909566521306518086,94768894535,3333000191993844298,4558164037853516363,86177911373,115169989198,91546620495,111948763729,101211345490,309521021829358088429113939,2900667845796958804,111946928725,279293744178296237845058141,111947715166,116243075679,3441099793833464417,543216461877858,268413411711560621195203172,413470488450011326327755367,538817878430312,309522645665377284733538921,538809288495722,114634429035,102283252332,3367343204000553657863777161839,2139419128709628192471013134964,3733769825604958437173826884213,2079929089491877701312470159994,278081423725371495029707389,393664624464510,3367337155829644656380692009599,372358007887384040822149761,411048357058066173695496835,2047372673909416101696358834950747172672134,3477168178373071495,3477168178370843272,4630195248981480073,94767059594,115170382476,3723869932510838033847187837582,84567298703,3060335275214119078536250462864,116241896081,4053699299419361938,110873252499,77050319508,3733781915305984538622387294869,309521760131528172884660886,2386991418316611182935186608795,4120019207563023184390914052764,30505942512520507894589773817057950,547622561387167,305894982708713084797325987,85078462236202976420017857306657690276,30505942512520507606339600282030757,4053730104537191084,2525703575124884535462131929774,36601799413621196591792,261159709220025824889737905,295009779743183624014009010,102285087411,3377255188124370147898277368500,309521021829358072054551223,116241765048,3377206820907361338047855203002,37340551996459176792764,4269795122701570750,308309292032646041167401664,393664624661185,20771713123204816301605542233117379,85075865770822368599975559560033866437,696978714916476474264982386933970236347081,4110115690790947402684741456587,111409926860,80425352865410923026498103261363049167,309522350427347328490181328,305885979526554850129711825,58492928645972421558100986090490565331,2535602258555117275268959965908,3763492480381246631094869955285,3763488851832684163550658040534,30505982130228542017157719531492057,301054408372735064688071387,309522350427347330101252828,3525793482629349026009961337569,116242682594,301054408678979835053249252,113020539621,19797543371422103634332423969346294,20528274693979708235415436524557048,3763492480381246611295070229241,301058836167914263832040186,308313424553731295431004924,2228553230422868340097043960584,2505891698054791874441326793481,115168154378,3763492480381408740888366945035,2535602259293131225977212670732,2466273990020489103136084235021,3733733552221550857218802979598,696978715159736631650144885105955707687695,295010370147111160102130448,35569466286038946714387,2188929472002876404135522210581,3098725050708693783,28558900526089675608296515823440664,28558890615315806407566541582209817,4323598591941186330,18256347678913287934654244387066653,1125508632103991030462686182256869025419969172814435106,37783417958417406104356,4159633288820155353187686028069,301056917436033109177439014,20771544739177414800245473228100394,2505862676308218940559023149868,25962752096817538851017276966015789,2466248598445738116050577986351,3367302095947641991225313727282,2846554257901982517,15659842680596105442085650321675068,18256377389476297719883186290266943,3723878398533872664338930373440,3723982367187467326339911816001,22717170371062338806881139238245186,4017683700299797315,3260977809439724361,658865094681134689895133317838673648685900,455778612383807453159625549,2139420337929586730020476228430,309521760131561166825886544,115708171094,261158970269176840963724119,170161387157154585189711884206973064024,2476164204180790063686679860057,2060181287704392399250813883228,3763492480381354750471275680605,2535573240645719407059767661406,305894982168248144163705695,696959437215928667055878524734971201327968,696981374102783336584288512231770889917282,76513317731,538817876071268,25070296340731645169339422460744555,4630261234711532396,696978712888096815043700384670390925529965,3387150241382492785279350117230,4486062470865818479,551988664079217,3387186512698874105117072888690,305886717450398385488663412,3405132584231768949,34399838300349620723728113476440953,19960119603223666601579153784279930,4630248025539613563,301054408372735060392055676,3367340786149004507199608329085,2047364698541441415170712255066095569474430,205376111140952779020607747143664014212,2466237714718043650172706362246,35274390528624593081223,85080409565408419409273415886410093448,3723878398533872664343494792073,3723869935315049426208776000395,3773395996563116707419159270285,276875892503038181134439310,19960169131705718057456368527971218,464033369691027,3405119387944752020,32470161110855148245909,3367343204000643734258934485911,3367308140872104142332653867929,2466237714718043645774659851162,301058541290275644221690780,33945288105427861017502,3525793482629348993020049101727,1938453072505084509250413354152988680786848,3783299521305050677263940031393,2466237714718043650173511963555,305894982708768070848746404,3060342538067312797524101567397,253902021312825652406752167,3763492480380868238557358756777,464033369756586,3773395991840173693419876520875,3367337155829698736959615800239,25962742186043669650287302724785072,2228553227175755047148752343986,308309292032635029942899635,2505885651211994240328923124665,261159413819881673613480891,212689218214041012613627259220384551869,213350911158652800849216742856032129990,631625224633317973171051116414000811086792,4630248007016649673,3377240671420984715371491234763,4485992089236018124,2466271568036058467073384289230,301058098586432271553434576,29517763210385475900369,301050276302176912354677715,80427705743796209186721612236208444372,3179184782133857213492353766357,45803153812212018874504323989431710922491909462046297550885857,696981373615767782922593417160451519026147,5419550830796021552959839837841738820487604361680977531890,45677323447882897803023700617724614941841792832500,4630230441943569397,3763492480381300654496773182454,15745023091536398202709564798879574753651921917,2525669720921750189614031705086,3733767407458171298338079642623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 465415534866210817140989566744195940672359169406663986527168833935744710767950588814655425519051251642113348155197575985367914549667455828625194458015241834487014366980431656743084136971636531534065649919424798086525496318456026672720640347090118006099086345942656028970515372910967258325244117422989443908555911108953063398308930172819174444481593470598029704487684902999108294607401862695864077777037895999840791540962767073548613455512098794756766802536947074088031601733270194515202457185996326063387191549963722259253538454769099141369609605026075641360407111206743797285465289750530947829445924240050678314106138754782326865144290664469851826269699962431090627630459000514910776612592306738259314339482348105486740387573877582867290354462504437948779099313490300785909255060027628506900932299265658976844308673319348348102016883500811758010973843978710150216225253389890539635635632048900001202894042991603706428526661834661153030575620201918024929049412013322194793143686737185584319440341565804906587059082813133163475065102952659864851960277039673943254880326836336076383358329087294857945263821700497021150495466701115108805766549426539990193725519254647205255054745091233690045189035156685068196556167039101546830545738183937885328084283650858694022856463878050421810144971627133277150051559343727441735726652127439383368343818840004010480060574276726705841356345795759189237903388437543850043655424754354766244206872809787539841588766080611525786322382274388287246244401312312017379247607886471391836185845657908736291102489043836984829598592243422558062838146162590077553540054110083774336525779107987900680980870806761249119560582144865580686675489268023037501058332865007853340018499659117627160636853605159091743318858753466344521188570437592031884776352757776368528346759118837119449965233719921092538550972258037099533070059652062371687711648461680759984300817191063015111911783535040777977322795810858889302377366814370860699628673473623731591153117104153200394434840117236301587121998378971914357056487952491118009674174744437815828531420948653454199586212618623472868099926401246961651639378202082181027977280122206026012883592452930393023463087808761604254320877319459813161814925004370624297544135401346076144642930431823880764912114828966176445520624301913008941314165107221556851234819270725539267825522108346963440737810872969159829494918977363086975303041859637805810342692143430417061478116920292832796391272827348357958618580551812014251172755781694097748338900248661601578644118920405557888854953887571917183412143054819117144942856666563689763645535119407033227066060316256206291683618442733636070320869325684409030963975094441287775474113930611792369204721953574330994357109386279885247694488446905306203342644715829612626433635457205885634485200472762480600439757768886187902497265999292428812022812164580639724304093743774833843646141577923412488899940110294289285500267383066384648367775120217594470479268511154571832979907376570159516904335518916514144734046263092937579873495555358631157301568727414643502000981284044394989158003966652559395435040743627251572067646515992980923746386378498738977251747456069208418935277631292427481426411625955566051808617439239674245924099791802646043336228547994770286903526956717573752472015487252922340706381920215082414473165863867733446348396620666894517489336308163949113751378824331556508131458102483184352471031904387271278046015274271285114087348779313022528505924104814970303934623261935340559779287795058560464900008559932552998136849981369478102786891458916638993650157480742292046553471661459546340197085666236832479810606367675577283126774637894951579435123185422116493510147041801364220692236164080268702597350916183456505138506009794779405714607636285493245)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [268414002115584923433702402,696962762638974782829834699979537490383877,5709649634588562268607797672161985380414723082,4630261228268688395,168167706273830821572112055185643934738,80757600544266084901756893431337685036722810917914,85080734143377154207030551772196115485,277818063068330149456789276096889230368,3733767402735228284338795320354,3377240671421092814961251062822,5174273838200919420804549104320636114019161127,2069121502376488532259658396730630276256810,189425375231147869802389764286326641712,2900654636356604978,23762162853617411593268,3723878398533908695342758237237,308313424697861878548534326,309522645521213707139388472,2535607095586705494855033197644,1388512246455685037051962110923372974052515,309521317409670403855226020,2069142770024421090913625362110526580724901,275160580959274943605189786606227821735,277154422952952317414545497196648338600,78562805465716443806727869477873541275274242331824,27585275527173273435013798521607345,27586206572935639493346091229549750,85080734133502650473727616095751115961,27666474501114692461457323891496129,3169357424292756897252252849346,9817686608908242480069699531576519,295011108088938316237149385,309518217924320462598313163,3909592909584798924,85080409446555291025315261403993478350,24989127030200700483504968248890576,32470161148255189767378,3783433712218764044866279118035,37783490024808610927829,33208156686498232374489,2535607091159018465829089350877,4486128434318415071,30830500685096632955806388292818144,295011108088938300935804134,25477232093217512236695174521885930,137392037848919196018428872005521452389342106129645,696981374021683408729886701797839614022898,9318321265368873911149021615724841558600435135439221462269,30992789678531565876357098164425982,2387020436816935488611519829248,4323721752278635777,257530865419563517665383694,291385068013400438760281359,137386863580520859698360655193359660743264448582928,10304702164991478401066422056654099,308309292032646041163240726,1039985999959138825356941495696395294741789,6253153545082666204001733150749528656841954710909341799715,571738349839661901009104160099082097915231570399466848,2535609509748473419240485950818,3367337155829698741366789117283,2535609509748473419229479867749,37635573774458804376935,51227354433116865714667608605620919004779641023812398767576451,162184477164676966329528653120705009035,51227354421148629341869851631004975380721490150981823244441011,93179338507455758550825135515235481311898166400444,1393966072005891313583303992896390014178753,251480184870609704674923970,37635663831053085709763,20771713134087215055784415351215558,227318677565578017557153854616320644553,302259497341747723753035210,2476109802223597352983478244811,2900667843649476044,305893801954709855540516302,301058541002001273374512591,35274444571820121527760,58490900147502390790198005455852803539,3367453216250228667713392874964,3367345621852282965716307154389,3723869934872273547238477403607,8609127665863885164719243966796142370693453276,102822352349,696982703330798934589699265315005591983583,3367308141019678125708655859168,114096772577,5174360963117194696409208404110017364249679331,2436534410725430145578361460196,28558890615315806407443396011267557,4159589762029295949456672953830,3729330174547203559,827633849830030494464848280506162091759088,472846642583025,225993748123297664182642430146966590964,4269801720039970294,1916598574063458259509621684160089956554236,4558164054496515581,170161387157184810843653161797415278079]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 7255972867764981050675813069631884675042065831501592623222132798804394597599370646239189774612219021739167438682010791505666498476159638086198849585260144852718002978311187877236821535280950791130502137759310093244839909847185789557535824237898769506801677542876507308912183910508395553772160984214575778432541033494829299335853732693220997014760287539807487236851151601285037451437713722611652454490284759157239177770831464295247126209754214400705167636631650949221118725965027921388985227092345319228462231831174558375672893375489061873480038971897414592703646539364623827634730775447827181727958445954801263156134043874757438413006893561162756257512667597672869152982092274348601163355838183628953626207410806396277029283727407378037535434941131532771120621434984504402324326070955815828414624298206584284998059560379746000500371164380421692138836598050358416269591645167416483355145480404954927004805975925524623695430240011961445106105549423910002061743731472853775326322521355597607426393999526009638952500001159267132002820854603356428400673596490907751802396554263381257507474808907221858836401228247502936474763161736681924648560651747038590424493581244509144544078821000937016000372215130731739925395322539837021063576692674392598146735237360722676445953162796386155622068883353817259094627684844582523974991725965966405419534786200849629885928666438217322163860973103344149982910001842610046077191464095655032355534418582663920205933264775858297783753723973547946592858065339431898008267314442842743700581164742949507321269163062189299204066305875031072509588147957661964895732284600485244679181386558513256841352360841479123254185680963564352861363864889748835896199403251374410844262673468649280938406709405775679979603569509672840494080576055283767179605841895252858066997129827247433028812204504445665358081399790058866311766277641600690916763126430704784988025403859461301226543161301357195790334256858206783526697612596064129407655899277487282074969155329665625334171199412120759272575210789519391972715100735727426885341490006708543298752658722137843000896167994702984019339101884746214886203035663819805158616443301653773193786885916271057034347971186293963986551215255357488858635141884292479201220368458788123758171376552393738008002285814676516875757906184236545466574599494321196340621612653847501542519012066582735292995053074079245323989998414008066833598719615601294345770933595081768329234775517669519145884706295599565525979972956645272579177764354581934357613806738360719457589392564470554915946923350630695255570305100084500943151846440105460051527723033108378222938227510256186055314362667898421612860125048351704745827815894142829190068468216054597851088357548282888123264112214624991872805493187322594670074670332219249279243531660686094699412797811165243896506260390117421220568952680940767337006774204065060021532446220914197700379379856827757055889650546610886780008660202879813497898753349454642675409814319363433220685001919104808571442978802364835405007697128568645076280956758980293550291636685195975464404336381809765841990267574572761830228641698)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20771653705711036570010122649638401,170161387157184811581522937942889993730,4486062439458412035,15165900697084577683212991300057834766845220360,305894982114204948635260425,302259497341730100159813130,124604166245535766366358273303286715139693669389839,500954137036049498684588010755248139671062,11419337388782780924555013006094598384135018014,2773168248785530329362929948191,22717170354137377332263135310550560,186110175648617515027247293419416589860,1524614557614944906539621125509312399676969,470613796427308,1393964741804221002479084519859043618002481,696978715322035523773821349377396588549685,115706861110,3050424506805154581182138684983,12489468230074614684549103394635017948674790968,3387157494051966750919270110777,1050918904524400044521096865821167014516282,3152895787706750524,13738620298054461313885115237059477290586084929,302259497341747719458068034,3377211657200935615720426444357,512428528080459,17526121502389274152722544131085927,5709682301696516845443603174216382146270598770,472846644156021,163513948826715592325604758328233825913,2535609513438380744113234318989,35274372424054317782670,35274372443847674566287,33207039987321870980903,416360263961032876063089413655940934245002198677745301665973114771,11285489356786677635454836325847157588269602712,28558900526089675608296530587424665,5397422866262004092265109251983708565042501530,30992789678531565876357098969733019,4594223630059444125,4269832506096916382,27747218134252147840928,3387150244924393752633693902754,308311653612226236653705123,19797890041791246993900453969008550,2594321892443199399,3723995678507222218809292887981,2079954478262363281442927646638,3723877190198438995841274091439,261155133526670056931202992,3733781919438559667073520113585,4107742508908582836,2535609513438380717723344639925,25475964356764217491943253638715334,3477168185889265607,162847711364407220967812672305310898130,733405280827741409470454202683584568627584878177490935,1125541151630507911615920195454489605095734882954188792,75532365945253899536528002568548009169892258980184652169091071]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 10953177206159156862918876049541657995552774513878970003718344062787786924857018644879916854601607808116705530557459139342097070699571879813274282673008838065328140190775261770560557310684701203238739114894530168285983288090912038434170849769565294141185988198370742286152934119303952109384650531087875407902264201815768656590022304754394079525973961369096531020011655305310169371300077427559401523409761031509673520732681749762929788524582244495781758889110243213424665170906584612094844653671303206582572188588713732906024778199366854879141624051023925093993640726043287285517645205607876653690432345067636960596612211702771960890035617749036028455432385758042739245104141506295702397017367296618940284145569032633807074702507245437168984467485464288189992051094322316593401550131441363600961495396457356880988333560245479653300157135215054969710089939617639252002898071931566707736933257017806253729367184196921728316497303623827994352472125375983191339113477085554352474039055676870763795793162114505444447844234930934225414592184746177283900433890120273998435835533952409346471088803064844252593041898321768235011788651533394471977243792004451228759714874494548881659438357709318972013369856541961916610863067328530026824971861733256947399384139845399857674663408204502804122587323129260795576857395785565384176995641842332075354052558227922321170177857216469203678164044184067609040391248452972337879537302242703872300830849120391899375252606546909117852438875909792505142243553885226278982146039067622372245652012497580514181107357330950192879533473525782906795064087651015246771805615288137971736252798645576720931194572427097870182733014166148986953413038981946942265881161091723382310035398262441638484498926282508808609924127392123844277806010079823464206449977086520687240433203470773836666067762619584319479734730513440381076699563359824210742476844799363873018405525907742590034242502820715145638755600105791811701974296031102222746209402281037871263790333202750990561137407631733133062045874813969423512856645584265464030686110170460198054035161019384409361841273491561092655638197856036031857992792329535631575597707981999866047752670205791822400245491083432323832771347362089950246084937567117307906972290972078942076675858947753073030656384453041174082712191780599018985295716168259286251858003757643427144630729802444056992696772367570709816487764419917101060715473189442701560515009583458987300917344313769569175014243365497936007246292208569891062132376513491788336351121250050281157777591549831383716586796882406158208526049113061415235277996424631363841689246414724224751883891678097296184943663545645413881294157080985028799432586358761866424206904579683519054311305553544978741571834295141204361192111561475024083312542886843214891412244390173754534623619536843716205168015158626505598186579720919872469556491013414821957918499723072447312493726097774040603904421158877758934440390017546982981678036049702353958237127944376503950176163912)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [460609592719251970575702127,696981374102783347463882910898697907345522,18256347675286510475810356862949491,5397411971243194900738650048891019547103500482,5397411969249352907061276239535308956682983619,673530479117580098466699459183130813353133419493365957,571760637873435668469790505141995330867171492406630599,6008056057982337230304096119654602135451970796336368195895,4110191854149645906175587260728,3050424501049698372588841572670,6008056060906232534773843180987633229615442770108472498614,5608072100584306209741302176749149104005241741018415441384917766117829,99037871497972597988030377418301282761,3050428136091370625695794993610,253230022780947147556602818975894247890,811318243473650799548487119374744941140438,85080409278156758284847949072724269528,85080409446555289696609179166680160729,696982703249649497592664533680992707123678,1388512247267268692208607853587410241460707,2864621454982060516,1938453072505084509250413354159590314482149,49217995226992769251976258567530243334558112046148727500839417,11419370053895514274149836032867438064385300991]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1029654684694143698683500960665180020467479270339905847251032672938034945534446727738521260964264494905869174511418265800468804632295754030090387180181622108725442977655258270698046097443600986682655468507143131310967603154589728016710622491128503278843825546263902741462378253710981648207699990433370799962831460052389579864474465330301670750144158659043855038868702908083331613094466743048381482618126933614663780402507800759177341117545467518552125882421331815238549784521723281168290727784790996605914071778638806824053327703424213749593030926882580743660047363044634764243820688554027080190328233959694631337265463515531779483032468223465808134998488156125237402001849495424705480992041085361172803352565739574326023487737713483157561966570745385722838557127979281528719924898868091376929614646842374799602633973730230564564956025855535981123560981842606568872224685480864095154330081579059776994309099775399154202678666681843570619154534301395662869953413215435728697989187606923162037661343252528261231661389130085640886838202137340955194016486071484969777288670672712046261925313047658059451358181695865815641987594576825766406376137317110304777972712124818705300031615834330508431113680566670151758397853649288235630996093306039550407916688790118837404249379413578505739880353832673919781605072107917085792710445680210508192675417265817558250848412720912726831531529832753460560077945026337917807879282018249380873756793370343360375141677407419510859650789336718209443907552697768476492766579952146876367214111703382880661168617357843345954544846672527028415013428354690642342418158659470961872795642102901668965084070610349046308981476686820211914996606346831524950630801929118800998822873109676600147924985671128958773822369691469430169110795027576472663810782075784117114647643626441009380960984426029345285831645714836460823582339161197415308864712556015937164831262922588113174443999462632017789509275080737495767539776820919461836417908542969723945757860985637526976215675430987205953948475930901832155555036632226212118131030016536364761883595608037772644167899307864903547499116049267235677752510696175828362168495422211475659032329552522191735050630094375516359874111686617996223297631603837489367231857721201972045309262539049392218576856280978557254151295098255318309082237627052014547587777009844586792481634748879123883932898728337815494392080029861429983840656804557286381073250208883460102838914533830850550062643064165344608018585261188686031054965590329799913302905661949924614058278532633807775552591346954596006757466235070993053870236437652703932597599538913035171898309859758600797907553378910981705136125995791223907118822385437152493161117723729482115988097603080110966324892268875880673996199859171635396119615081998244435251707085422322726208539053)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [237277583079410889398664550437978118668,2535609509748563508813944887826,126951659389628234818737558537022478867,142240215299652394773914240257989679637,85080734133502651802055275002784913943,5709649635920062280552764076766525960737659421,733405280514921123555375692854121498753537801644809050,85080409327713050205361769213288127325,34125671748094480069173312958983747210871889819660125144002513181987969962,2525703573353618755830309886891,2535609513438380735317409569723,631625222361430574600788342186244982840254,11374757679780597096640199907938679569910373339,4697656369637070681040744049958034391134261205721462637915333500970315621828182491444073692403393013425478655]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2464679609294701040562610505549983581245932143316918139735198274973305985211626905102366500110636785904869471182777696844289959328023698817043898497263240021479040028077467587031663445054357104442910987089871593002485548968569585339475381416117494430911823295198857070918230430977949780036661472080839509608486858421489106281444816200019096067383212813777777571523798902749528125840065958054107592326330175130971325635719092302087267608890528926634425191514738981538241200080291904458563027665803225684707363445602480676544638026473215139199852875292832553994363222001433061543397457075906366983424128628872857909782638742093981742352306173509684257068371288490363640397137629942403406414344052892466539838166845904259844802719372731000741760205144710263333610830413503774779385678996760798732100509249078723315471486891789489025522392207485140102766514006314050410193678674580051425864371123914233340137556764235759934219807217041169722480327780166867796339850157937184752151745953724789791754151272284601527424570457307408269234918502885208331316890101310029162099115614171626875687895558727308303824422459962269425382985221162850016722863778906928336814794218972649024912518250990150588225776345961574992206867457628854632814571273654959581620029490658437257049086321880783709026630012751885795229686661594042737500000384344623191451394027609052997609503154042445348243384302388625646316046874717892280183217909395810901666767332656363093658481524823483130910218438970505273283545689845143510243723470906203658587814707532487604985145805090215129058199055060154601249642417132742382881383088656645102108217638441820863422828270097099964177234251967995152120846332997801550920006640708436824616819476156635174211067146811845061898716177531582594642735874617873021507494818381773485657033834480370624003050107830693583790911499598096210943876683903339545933818154113472155495214570129584076086497488683323558587756020260943916774765352763616305066981081942959853138774992328629859969967734058307187030716601103154939117482100660649774917172573269749416165540946585541938553115141574606123771702655965507287421455695532607480069704401265027986800041843881759156192313229485613378865313791792158380084369558539527964401941423816299837278569638713601904064387610465633371102900963501045681114573909238258358793738411943230290779342340839496769913893315604935666417466618303083662950709537334507926843526423882247613842983481270602547852392884753950959226492075426634509176518077012632636033843305618260313641722069239243774269637028711506023179392599524293607977242661360086938902908823474722809105529203656967769376270022101403129376635757436409804593173922416329913345183612602772733417810637088742999222853012393752751738344732483138490217477901326137216539953516)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3837508939080604864,265995560126508718927518914,419654487516093361737487006536699374694590386497302019430859513102,20690563683795981453724519863491860,169497097697633707674127224990917893400,742390227964739044278760025600407528111622956007988509,10036386238300503480278954457618937983026503069,20690563658404997016498425532456353,3437809561731836831368133544197094943284579864019254382102542558010879]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 65516283429909336019275441859946907590504237465286349582282503034371134711368501566667681325252210422847142474017527485960262271850636570913240586455497072054729663872457263801464399182439607129132045282168668726651875628328452557844823030322134493282339865695092220557568323179405537814142927140291135607873652933951133293810717656311187445284248351924008008120196247804740479840950118591762093663085107370951019193439342143405262571296889068466731452048491173160267162075585101780576650629080885088101515527043248787261856732477939625504775871006125187057403068448241695208643639866135564054953306678272475518030431960451845381560779069562635728826931309172977243946770742089579390547525330268989740458576705861063334248921924380026627228706525758843635330347074336106117721590307145633993946111457747857312344864099721883589365490351583949531786386269534705431819502199364220373777526190874205203521829916545946749328213404171987433123903058874759194545386152701714752811954444778217214845126423344713762219155041524771905211472747870370661749955581548111268416843295763156118515699916887609044958594254247376298433018018699499927501911738381890280924821540240677348092061885490635777675700059624016950758397046767554924497340004075285484005562819172361914477722197370643588914873544588819079053776291956072298348645074269576007309729801333634637909435615543283270211552251750788263143657141302176350585455472068314356924171461901429793079856273110396970345583423839463651624573718135691664675114703824081058825557952340473722964697095831091198381491440653098896253223197163391311556183807844517637375211659785551632362958653916132808884161924444837496639513274377305669426332794250977854281829040142606430292554864081482361101679549639140521905777792689610987307359038624309067133713301492103966844334014140281702530189388897968102557116640646912767242750476019003902677594700230743031388936452198397896060192425955664453848418886587176508048704576096790682573216446021373527971556938561824250287384735664289606728238467544576233985551568404972396915271483834010414196034201812938500117850698245907912131245848303593942956081551968582962623558573224101104685831394821496817339747597999241564385430666380681042727451317677228145181300148283591418187987566190943776484570760229058717154603288719249208951726640269114390080247796551489717356006823050051449010069155816389916894541473811661293991116814019862645050357767247512075020168635822607722162591793377042082496737915467597429362765445792837486802564103578374881089758660425895049766845228729701394308040257507360250867202063785316582736359386249538261837930203642142568985449586086343679542706254010546114688580206782826607024712678960582243282358686601974838208528232652200747226122411465637002581779725030308)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3377211657200881565926217358898,308313424697795897379823156,20690563677750319049715484291538571,51227354376243620226746075376658586556546488660903829635997599,2535607095586705459666366144417,20771713134086034446171294494171043,19473341764272217500552294321594278,1393966071762393449945506189550689575051175,2535609513881156660471224082347,28272963839990667054193555500385717461799869128760832955956614842968055746,230707494201366646568730373554243923064411613300196840850653489729364358995937,6277859095045790323647010270318190165775545429489395671012,28162535914897666331116040134462555817624611786041715962591376926366539775]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1183875580753237246704156112145880057676925750227613429903597747410565050953480098190222357020172053711808914554114299240952848241908471493331960303658773244566177160084985379463204595292021630850441304124477611865421934549877409728639054671830967983145077488180681104873699360148708171241364551407640084074718700965046836143490786982949784367022639761157209425809480911383822943486725073209009522505543988463860435027983514290975060305953734869136821251972580278587876738230584650044076004490578203385382462653072969920307914362377103060277041622032925508017555541856674455807706982808180672596021943074461173776342828712439999101980752206407769161415160962697798927567659379764155726298761619787151099464732666384952666703586654319193410532942252018698345049631927829211373516181929825670292774057916080237985982981370344273511616958329488938880337100230140697680046313861232924267501774085551441887042266974682507928399013362696213070181098525093796874455341102877424166714163519814398761572817893570367544324685026424857519065022504460029280718379231961047271675220759465310333853377415089385777243721513502309671070063148243373244535325564184262738936565556132391627016147113359613525205417922595161679989059502553518959817539817466638850834147294054824299119175711835919699436278126679688894644632885260825146712441999055056629990850228322073786260307100896590074115611837393896994932925573820933021939476817001116229973550628564841854435070581664045879911753313744405379960543474678351275585842040079015729701605880650039038095799457216809513122238384063004780969441345406638477591179395631828605898712565522306494143925344436519751630022070363293605111294125901082110541988054100475825535935355443617903291680337188694390510310609296306846152777776545616304188298291928118287674036817248748250689197049564197198189157654267363927468056423271374466756009610191735546269467943802394561603362872689435481978036656314870702779460033236218333245136241732661182299275452037113189869452977097637328161184935975331626852504382843732432415767883426040288831866394659348051834373997203802631520247761734903512039639371529568237209739520947292788515795503127795868664710385158709848047875975730151754890044128116141698580436563864317908671508182548316566527040615755272149568369046609831006879694541516732772322470889334009544905284248310683359872417018342146493381238588059632884650841948364092496244146150862350705700347457650551838911061534347304889202323603747195866131037153688168702789115596388578756927567966475016154606269576983856170550498713883673433529640930154858120276123238616597515307088159512064788430873800595616070512947406535137219811698924323945401700518791229807960546182784759015578426899647106014539531226410396401903604031368692135740650942838268072621358175785675839838642402949)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [51227354376243622813681540335019966936301870268406657037246605,631625224633337783838457141342288332071055,2416730996873926539914798473390,3723878398533872664346716021046,5983425371983990952780851251877195226846735028251647615288,309520579431803472500269370,51227354376243624107124761849796109145373530082011624384111038,37635916076618324091330,169497097677846010301360746454853231061,3437809561129235052788894942191610509060011293525594022181946991714786,309522645683349901532930531,37635916048028336595429,28162535898440812192486369018893581200279014644829569181655889199692653031,93547479546858231976130353483448004487073804755439,127330231038771996472853556285973497863351302440749635425582121881490416296957679742231039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 7311279564673195602312648904987206125418645403836227205364463455710962932708441004587447528047524526147827741832861132950956563077491788197645214433141912349619200285455051558565542410167044968595856574664341799472034265652565162913263009316592443198103482791485651256868422837470206835480001996990825758481365011506670697078135122311519237698468313673411884881526498324790717170439755539312805254716033995169915692857776925853079100972192278901163438129287268602780092606395639169003942080162154253984983333350142381347621456260118323803191202073512825160804378217975983428507595913665119741264292190428577066271934244117402365749253523500282016254118537665003607853110833157747786811873885083301809603304348997333906320042949523232676342285168272082152712042925043937145883125888869197619985760949482476630575900031624825339182749021153692768425401906907365475630585861813579932542415730776307700866168628971762281668600054083105005143353986768547415974396655189232189169165603745616856582075882786892614531643979026071214264222612688496939044880282091391929021064024246890875758444425697276829802406679900712821522837140933745602197878747258404811138822715065112615501062916036997388557324923692336763593033917374446168984740192667676521326205871110760768806548140057720318909141363960798925493590665627061329213716966800140361123622011320254637516876299787844859370210897958289521436167292323138268462861906379794901143646137552152187701142241139903765722455848734231674344550648398076830488908320431412248047068797689410971564492565407310449454371826358354142694666915334245874209238569750269513516507484331201907179697399066382639771478921463846448232818637743923859399875582946314465090490083834103361779711084812696853500264484558762752995157508613604639813090963152533892150344452160344233086487508715921094006709236365652123437381752335384396618121577079809740073168004097448170960347899066636525921483134727298791784870010893425148863537518384149963689332858149136167222176226625157505589529962213998925727072971355822586523408720528295034221853463440013429971714620115408115964167706405512194497272599994316337121837393790696204169138494516364026022277678903845450288342675317257987239819707314763917214325777652887409448800802579309552989220778520667682064716637798764126572525801125352984945621764829377046509770330607637734273092881231925836536418694799388659565134688380584201638556108551550906937787675713167551360933964695614836891177678708996126167571651761068627460535230925077001431885236216013119754889155241814195857822499111109468831011357659891384122507390158015766646624495207098863768399024495382501894715782502228492933132443641658372074764019168872636553311515983218923275090602523669260869549236865752726484828570947847657950229046899859275879940792724748375892)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [143573987109859426783292477270082626161,6253339157256301297210214279377264028553839089278561690431,3260969004756771648,37635663806857926157122,37635807867068273140547,20771713134083672740419935598289736,1393966071762383533127007692584784856621900,2228553225847157128276899799885,1897368296564417099015024824455505488366327941713851767663024818959998598701785942,25475914770253874358691797645730647,2228553225847193157073919124313,1897368296564417099015828293477636812477464653655963237109787343584476035004375956,152007589652457156501589629229416287683902421377951,3763492480381300654496773186464,1388501613280131897320932553352704697344935,11374605215990840502853080362509074617657336748,1897368294466245769676115289157841072606876442265959513555947170645972997504377781,83086567334034467470276515978724123576,20771713135295107641551540827726780,1529994602086104729265390968916284338381763,1128513115656149547521669260328633063972963357056574412,275160580959274943604685319674408870862,137392573279148135108542838493700581331660932129755,3437763481977398253881691207828638263432142774344958530803678707065824,51428270671600053449412834621222075913527726560518207196242926,169494825839859850747184156176257065972,28272990831202523395631034033211894138494497152054873745364965768999347192,3763562598521722343123494773754,2816294314653506172283326603569702902940236761148901125149250897252185571879953407]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3583366940081661017873599211717175628288272955936813070271458714836018490259616005278303434692998713054045838861444555359678155856932343490584101491302533319425314529820359889105033877493121905157609976753601898057059240781822535969644918389078503826636584034400361662671786252719037782670289229893929601276301628626400612632079327889124242147858790649748762757279466462273681931450940570379394535028552641124531280194631407324730186161171211307960191341665634679723636215067917280754941882142211306354616429516106950270856593536917176527753795904197866631269286878381099167927670126169861736150166372274385255942928113169636875351770576205090956189726820545142967914925551291692537078071397744554064644329461482963479978597948956814168835433128780302709180276301123402381390606776298181046986484374232191640280308801966674839070110053647687032859847588955872848652531142539402521991160774788630168106058330343403362338049132703910789655434320296356242162386610660288346525524543611254970381627634195273290273225179381297105951422085836371191709424782812186657095220234716828227918470355271876965999738570879828225622281183927291156462680655074800719201422933000748140096784990716242904394520268661128682084079710477505844693901862216044108804713503557964658570953535700001014171427460672992348021363276923629965973165891121673740207110809781573531328468806173438397371614025511786861443723915115523645104196615214833231114285604853497998253705611503248187846341364737063982972853108196359186940937549634373519620252400744435254432106327618014919121048375249038063289859586146266583480062559544890389969848606748876424739423266770657561266970288054313886336006233907013982337604795788443569217380811757899659822287514420466738983726491979759512680623417000465958259120489484284715341850751404199005089761894534073561926043775124608582107909487108190964445967551028523392728613783767815231366147356219204415603914397601811786838658747733210347879529825002453262803886534570662525248468711312367488675571846467133450080343149340599265604249617153302733303469503790579654617304302815009038195378786565630688151100955585674542996344196661830425418517620702779986204408808713861453596300114390495344228579983115129088537000074877815783569146450556380166069341936455615027957714997559193639628891166140119565836467940940691308227115576922887299496357323070683059353368862420722146155994955662968999988452627564749279840132754270322131405688645534904529465518611095846496113625830497615487295549703600634890378771926183767663406893496435684281529439169071456627825162734393118407782984453013528214355529228156418285318298937641735575280962418250605015756667873871766359446007406501227264001608507879392232142527382669417362022473866835732272541692696725566874918166806734215125099661370742198406361833850589125784536988153588190171177)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3451292826074526781696164640812934689878646234213597113276985713763428,6277865072216803399586527663723397938663052558657007723621,20771713103860527412232169717474410,20771713129248412454085742837113964,2525686645587860659281306330226,2525686645587860679074663113843,231612340633076768575650214396227600385374684764264244906210825501649060373635,1393966071437825365387176421834016080831679,308311358410295443220341996,27585225991437814761618774327338222,170161873994446093104884662605880501491,631625224633337783838457141342288332236090,1388501613280013020013737127064648930698567,28272990831202523518326462658292032866810690582180159636727396309425071547,35569538438201992586684,231612340983570885796290344893601628830915711090856147229544767201631344666083,5709671415985387214280922161650049456648627684,3333000207026234854,15543241068267595773126651245506978434175749051469640149987269420646543903509807932927]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 304778903170394807156665641909380443022553847540748556599620068857161546048789732533431070811941947370696945596272568995366014838000842547903079019986709706734536890029429078085665193528031855072915737691016640149439827318826506340650032917140422914245210281655608796238283122661826106457047561586209349655903363103973023233874031397215461445036881592579224695253165282419398835234597324576481110810186358329086582492132489414092439404700785755391064445704975494643024823350079647003384254709688941086050177167693306344952639997937538087622588022926899699667504529868361481818413871798031560138539448985106300244329417695330067936038203641509239492559277868074382549001128269975718423352655983857792548992280750944562106181110796482341648932892421816525420842083333873203745080510043050031052813708219445480103310234089643029627335184772103071887597587450031986843590899868323137345350189114411567291382090334149890996790148096552829873864308094794351000886392782630514212613527707347604694916747222017223215354916551413185380462703574200284002620436875154906442285568307841865019643059413499877950029864547945975923086336278908418469039489750648284613420238000871531800396843865999232826524499075057432869622891399805991048822317679564195033744805042536346795796505947824133674903934194897328685499679900112377511625171420155920922490038610576421556207672885226202647967535856363532039322490864685614389544725230917666210590700583614483076804382547756932936023145683641034006714173200361469486249039219468908271347355613414596239766137363612809815649632800379294551115423830678428696746184996244332662072796476912344111547249964070769750719039294324344832513211255035551841124398390588050139840926402318899372901436395878824124324537589127574300653911681282325823438103209142637405665365428893615492658466482149178805917086166961372405205074258942301397593819001495513119953538127528529214617431292602498720026947498446487812648373138402144527228893759674707363167951386562966452414286818994010628959605140902477746080247129110670757873411683707562765440037511309295381721941146535598383128215556137047563665262333458670986909616594460037793677010185690884212421307286969184241316792432273249219422056900105632147132799918959184879934431217427263096527331702013610590658825159007362443093736397794731512549036856391794594125794784077231709882293872297774283779334331744524108806331937299610839312935466903953897432278622168375545661259288928562815404292268102942355253014900973140763866016843362411161427790726863825334985725941668467176208307604587668567726463424431124586746589096040516110639203301853738686766557156244788457488993092716527282896637386342800422187704601225629432000098418058073196004863176775810439652370503858386529149663569453248789268042115263638506756726283797820866500360826991032896871251175476718365843453)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1043089250969562568263935066465198978278782580462825621819931999301174161945852782409538741767,20771713126829232270789476226213388,28272990799936126671586641703986581924692452474007829655203744383777515058,4594197233455867443,20771713134087657903736380098127444,309522645683371894986712683,6253255348171199155426061618891072164127484717834789594751,696981371668616879535610481117577068816009,3451292826074526781696160938840226420660604353340082746854090117359269,11419370059213399892184681947863272733923813039,295011108016880720856884916,295010370147117771401078454,2535609512847940792173610346169,250569863037253999955964889059222496956,3773381483992360453135567300362,3451292826074526781696164462406973101633661101927850932090093665920964,231612340889211073063864620781049172984339776948194403060703117106883569526751,11419370059878013721671350785151107366928820199,1897368296564632793404934184079007266600045889680537766281286803927810072016988150,9947172346535618961647325311845160865621649405,1361274370817997264504687130654354963310591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 10273242984581661082793807473417562653447923041915803089807898574910874733841040082035071603698357691042089223063291623921225257772653259627107904744986979159252437037099448698948304547115933016022883606314893581742498736521137964206268496767185459502700252985013689632197372076023565658667431367878085282581298289527474977118766703246916610642601669399280458002393710099193874997660050016539966622392211753473442249091973779743779094828665097900310734660871497972300037499793872756266532108261359825083808306745530916461185788945451768428071083715475940270111768579951084585049593498207292022127434138880565709600231902027280041573316214280556256052137173284499392402845635131407570017013925068191732598189518920078503866937751939632972916855663482960806322869504819946681205503870264503676933817186933763670498560522949927425300497820045327289453857832664893790424245134095970725881405370552027046260364646163703806662344446860000407439775610264380991568965475912414777296492825903511436059393811513791815911848902497135714175251373183111667906666919735701241457401537994760952728650770824581123953678102705963191647059133901139305383876131312460379308082316528361713971218374809780700792436991869043457075451312640125324104719665235413328382997687795567184079726656827316740923635410664589521173660085867839645651182361659895811800981438950225063907477152415158709274606136781441220065850334488726523003630887966123886848508735113979831179138192148537783506924767040257545417019412589995773139959396094064894141946901593716415497939054779262266863555477801986148384070483913959209641437619000920943954295844332388794567128664653183419716899871118231586684979802969764710863206738606868779211510602012968738877817999053210611179957932776533609378891540085446508352628574480142119736636318453824052069246134750549269934559697499030999095989454276107536391607686848341299014797318953664136529680960983588290212894218301373130910685106083837214446919473185638227682938661651951927338981248786970571027219746244995977372643872410199551238461427769367996266023629484905092461164171590825229707306756054159874388419107856818203467577697711277681865680973203162496997980187863459374726750317713178583808599790162981931806188026060424686752435097004135616739014912186411228280982520258905863501201003362930638374355250871452432090405701723996648123102026151992317177428397206376211117755653139472149069738277536275412069176050822632719556592871397181069157962773912196131746951141968328342867796788123537405174594165608306369153205315849851057956333687998133657975480281755704676177922228297210369737652339681525013599446949778468291855147259629850210165548360287964452906554961035423449499660663416755131318637156934474171460850822537727158824303670725197019062443636144085024589634934164252117602074124718804731437285305285681483620)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [170161873717110042143486514976281897100,3405132584229152909,89161234958932730654191904971425666479394146494692,3333061792829810917,421300393807925632531269645854517798460213518437361209939237153110,37635699906023689300316,3451292822257828175384891808646830611758363213358617791306295021021600,83086567542025320065109055647579515301,344690553048507643490771229190345007144764979695416996061533737027239173040584,45941474977064469222813284316560764151335497337145726371501372304929237478,138859427558044234875429471089953741046230317672941,2816371211150724949741801492633473385890475791982596946512000535115763808542796281,1225140818662630567899005433145445922155007]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 462575907841096701737218830592103076885911289186882173479627063106554619311304257330457729317190042141240173195365688368866737155579483571466419284868429696677064760958889273594651341729009824358069735907754594538444844226284764723246637335609213098780668519284164161490991068767272568451387625593791773544646625962779877541468442398692677598045310431205365283224216206569781179053259279604223938028228344848143765621175936750759930672884363778630700232122866565503680207199138576571350623714379439376612130730749212848629759283200909055124576523097868250588586418958217235284422234422040885287705958179060656263564064634925030584691465364582807576961958440833715342927766712164687110347472296962451661138765502749129754641214209388307923091206582931669166976175927472593533648281922389722090280210513924939514010131863554937638358565522959613577677480166487616196036274032518127908103163243295323314709613893750259470699451895209113531118262391116080861960829882396197319332206844620065735129059775095493339700007241697246726731363358573069339044683128255739632015486040320455800574857102905224751894442818308901544190853520226110312629473870232822665437904327788231583807850279859888099645529977922026552951043147956779027877508942176865036613268873530315287367348824760355952755904775067256855093709112461423144324313444740726886208356655522722599035207991840577672013980298944228768338620310040429970752207493970441267021269794096442743807945503973869612429847721640601233068403484183344367441355111682409288596818886835851311711698465855969221400167887723326343313240654764210460161006450292034425622776161377091468830524600005648370014308789844454026952479598953171288715995378140017692649353005137222292254154657390395952395269909078260256546636572830137704247490580403401158845687321557987464646953400408627499263542955158580866209674213047710930457358885082526734513956643576054594138084777309235274200334062217302008939509005005818665218974119208679742178789976912882083366137062526636384808146521071518403583655088697837294091733765097846807928528856792665229806457060656575183640936645627370360056065447374779109608559300925194895862181086259763238029915523858187585506509627852919975723688176340329936208998003909829564948826420422095698240351267622800923800144207634222926372565056036864137892996526595105372311874789674522765956006440993064389293500714733108285016819766206749353994717413348667955506481534667615028331407381984069531085652351550427114478180752889175744863490380645894278693638446054329677986558032486963647090921756342803069147357331405746334647546066636914102096722064347188684112816670378859094273849649291641609296515485475356131356784526321662557833837489080424505530776405882489962251003859925649716837835787285235913183609192)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3387244546008696476932430703105,28883300214535773545686455465159368,2254115479218380338013271559651699272362697,3367337157157936372267916503791,3763488852275532122107911187210,309521760077484973330574109,3525939764424463910002218904359,51428270671633305778416936166688608412868427437073275411639157,2254115479218429855614842974862695237331830,24849252798051391402430733434810026818909519638311621501391327643140762494,419648862717993006373394846078282651945166875544136544423464283063,3068230761510851549282743817691177863728848769472061952680379608024252337667582908,2525669720331399946787579734976,1778770055322346083969446875718108665861018578798201622562233294721281517364325322,696981374021653712680776631060793294466024,696981374021653712680776631060791145671659,51226667791294145119430351471657403138581944600016652576631803,308309292032646025866488829,2069142770024421090913625362110528729525247]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 1657395745002784978141957806662067959204626747051727836395308867162530283335016527833323673204307565774441127688395684209463490769343415610287140634984973590894597131230090424310833466127135312850016582359338266017130022011720021570570744281501869576708047555332569870149021302378016522768233714528278901427409695926895230368860325080021081657778430062749216564505639451667858691205511423591573806098267961818358000463168193558550892673501689838013436206452808802821251207200231425310151943990922159751207570854231787204097302107469131832638918785888440192394237582193125121117021357771899126915567255501372634248652838674994059520867674426758787661517826375886808597213899339062392315686065825241626587519270922964381281347682234354090310930531167860487587722614669192523540075268758954579979422235624270979152119591708126232980729344002713788973830064622061343827319990317415814507826474453864945773991197831697413171388100292006594826174851082900719887558437609159435988926839247688410176499704054087879568955790069206549621657987109805983914486482342456988472860200492652297156877780016601677848880138067819358528328636447140415579265836387141629516821113859974024964264689950985073558922881175565160600544938940788499513376348687230308347368920786365312084538252635555871017138849381626267037526611361220403260772747638428437062157995553942364030336930331205598552577658154268285702006033002368791506490210146222387446856561688423347495725871823543141344592559160347841364713168195379864801430208296200673052870089586321165557233891860878986702789158401776104127894562449032132972892033931652201300543800712787614547477775477951852685877237871323018116272981539146269373414731365132250078460173460988482976770200029845622086260628570292299939913313086851385989141069398629326750936330830616700603307665283774244034821890531201016466012148884376694251223373553705913268496203956419737395907085018564697540991023611853102688068375925060805637038429728845649335688337726575445281146964025103359807874081145816331518315994211363722384937818366322286241149770620260352643740668430363082447030869157157266896362091906446256543180635878784310629476105211711468713185093221554694415985328516973981819617444109265850459368321802216756748564753002204150887228587241671167900472129162465534077468265178828768015708545983090916123815053629932921420924938220282899651133693030579777637585355625555910129834040669094290099405998158104030188176537885858266081242479104763997879388137679387543996185049825606753849980265947722343839195084228973234563708163822551607939587905114344685119794462715324664234955032103532027036895590199527346506327998803709390713314377768022864576553056648106413145042033225263490529378059517776734836517972054803794763877452159179336036868029073977883011976031226107858932557345790112429162098726106500892418718843608)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3621195402294602752,15983806569411330459413077429070859,327668424518752,14273865442630990773737380889439085324472921189,261151591571659518334741606,20690543876752105810274801710050565,36602664210315654475088,281711595204945775912856915,3050424501049752422387882274132,299847991454552811915324757,85080734133488141592878647091749596537,51226986577313816472204717434754578203455207765809192367435184,297428516934256610372693425,4100208542518307598323219836340,41524680625475127546084292058069802282036396215416946529147521357107015107,3723965442225992714942181813702,332092512808391,419648862644433228820462011467533136471939263260667299804888837581,3437763482783196941613729225674274308763387128488272435124816035851761,340170184398370325052755298725595141315527468709136182991333945870895062560245,1125519593589278473523744745081330779924465042467859962,51226667791294145297885326348404963366307209310840791910198783]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 835774417439416912415400024050223637189905078387774689743609801099449172258766214090887938383454261654104923472211349706996435258265434775857459700194728817272834437783769171286707195048161516452475325598034174530050425837043814955589401753056843701740303764850080410364729406181832733334295965811773112379402499093205404590608417310843587440927039887833737326270847524838128805701110887876798039637162764029058113758938838270393361902928443408221004353230709941192720079139537454627522051820483739612679477104503434597418814830052532865484183183880066518063920391120146384119922613322220378134809450498533722776736226491050026143714434395356887223364846668800032795268319252114282531087682698772297294947868344981477942299513379093573676638684111327084639881154203040415211298187534507665309999802645428743761785975233982749907157276254007622291058695579649962246053579577929951588810199593244232760388561925731130209244782620126137411385412513066361682308688754515824439436875707384690672299196257274760593448372880902117649975774175381265130823100983441025328736540424457859547030729745802574180255067162100023973341017698110096153278509511551812865116805428480118739311669376861199218355449969694380620569297452900534032802977435151453002111087693000020240146880709397292106244503519725505678228467703208189313873716944453981887497741875103763421652898367499043524146746451244674532697930501524865781225403061901828182317285258743384037827309614905592855834206359096711483844933668578002173007558851910598379267956869496645177607223564985949253339092093350069435191236380223765062647392824137374191022779720175345261457616372761918833546438093028159519106809164771629648419537040171696239778443534089681928254982529835014240871819452140267571014650946821705163961365799449117062265078335040224112572355048836804776900173433305549346363495656454041663523399578039314706843755967228173375950086914547418978366654062762358847142805828603382271118324349442712159059999201589266428574821897889523556268147382471382430538978970713132583157514690507982015427820656690731928532955770240141654826851608133712158784372452927001754019746075814934770724665498091040673095024073095247786486590339809392434826424473791251408778972032533084938589777013515764363109723790824162359979451457933926107316974824733458195269312623968697159471109150585749116757823418863856692521355024314178274700493858618088458267206339015564404312480587309134028467202593972617491202196085800330588753598737590701824060875477442628792481260059178230858926923169165505657170306254689227413386234995908317392562463907695395977319838275868879384250181307068319926370352582094655918576194336947168675195210878850737596064292999123699774044912484849596119429218919242510485313971223758359008829897459289329035522510365469808769782112221367456943914359726764800948047614)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [37192869922289237241399,37192617700917553016377,419648862546281636818373368474426103027323266695322294251709411135,3723878398533872701730648796995,1889930461542349889505201771225124603141282305446483609356665736923169436446633826,25477232093217512236695173716586341,230704401976339062336984559303538983726552252574568790185001931372430893658030,33208084960996975357885,1889944935995297201709731318728338437714156349576439241616634023532883456809119708,35569466310229545758685,20771713130459698934467073844195296,1039008216491554213589906782008245399196929830323401578020128363983607233283972252602263285759]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 592920772244088982204936169835747755555532234257982214047365063296666292138369002257115907307941867011385570957104042557734276237056555805429030517554611992806979732834387364725438326504366083065420038409840721447389023626492546645770792691388308014850225086828662811599071547979950592442554956879660668931957654893036222445699944442103692454172682031182185706281534333259057470667453782475324702853873159666184038824960117800555120905283851234445252656842550155387622973906286408443214347526374878857256342995476436276502328271461068939559139681312931447571135494216397478093281391957885547273700305576941682664987404103578300288167182230273510355830463401333391689055065150962503991288987248642397619218131014134214888693724828095370686935457636444745549352599961641932080222664152342579039762026460984451977254540113512590969192924508044882157172455519894257914947968802470854156401611750591599290944614759400073928164749292570473213040765098812802061297482966669390304921418241356690022702552784475374503614129263683118953848714448296710909958547659371742968318959458153547720526568441129020450257273633268914595187843080546705359006652454381565473143875960055868343467433372267299713459573996052886006324156435584537962881341229737581069855479597678050133571235604323841437890340867762607880305406111599430700923148790467244984984270294976035345800764216375086575746882281837642240229973397226247349515786721371338349630226741203352844615887546584859898457909774954018607326055397017243689783456091631918261929879089645971579183611167910230185192163802684663330420032334539419933225412653390435390773039253586577535934145318647900179647530932611204511431432394460536210736368787373261512189580858134082708616443037729922393423931222768823095344393220590778035013421974681804487367627403059592684450490654127256455484614237158419782051051545399826319004993466775956065579525887352744950682128585976179090495076469160215142598063917577804831914686397955982720506804012557066300884718756278515165586855597022666346198120252377810373360165711106273951385130959226585024001071165020580906593830186965905785592937984727867307364488756772841582595931089552624344190151294587048722699500070675632457513440517843261709175465834082023487087519566376510910809584274113459377842309953810610348697920560984472215454115045986115262486922305263987381888445801787987784605456415379051833406467389448878567454189091935262132829326234783546397352420608511960065479417678037049028936746479612889115765677463295526013077105192245671212464213740637230226518934272072650037609961778927076049447720974804940899955153948623096095950684006035919321006534199016643237047751966999484219742884183264000744202427829276843662670067513703506094885002319442375810413432435809290086700969282338432416790505)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [696981371668339547112164735780973986852923,3437763481979654147184242444226160531774098456777075916625715596243324,3119749143249679667988829712765,169492229374514297495761654408765124995,236971303337042981392003460,30506893262560675186602127021322629,1181545458683631829659652038791913268490630,2476177490852416044204969439624,35434115465,464029343232394,464016995135883,36011575443127452578190,295006827147071980487455120,3909313615108518291,3909335605877944726,3909313611885719961,295010368921859365391839644,3909388382436471199,3909388382434505122,3909388385120891301,481642735677862,3909335605878337961,4017487970317316523,4017421996933460398,2720464469087760817,543190959206835,3909313615106945461,3909335605876371896,3549128999011889594,3693384937729831355,538792912630205,464029343166910,538793987551679,4197618765567111618,3332927621004276163,3333035391398326725,3909388381899207110,3909388382436078024,3909388378676408778,32469800785501563269579,295010370038993982719668684,295010370147111172987040205,261158675986180504375538126,309521317409705596817256911,253900693057180352771142096,3404994012746494419,551988125053397,309521021829358071515525590,393660598137303,2792522055609692634,3404862071351161309,3404994012746756575,26861179837974454252002,26861179837989486834149,340889142702566,464034445013479,2720464469087957481,2720363298985619948,297428516934245598341313005,3188794843964256751,4629973125887439346,3404994014357369333,4629964329794417144,4629973128034923002,2900529283439538685,2900667830496145919]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 11611790211092328506473612733853673744918647209422859261836511367879416479629938749621780285306237040112278540080869751895587356442839933311081364847121388623783661152494841967290840919081376600605230380828988607080619533430424152668750132912474413118889069309442913445609009010935056197843816337277578685316839059637115899119085610930865943836027972744665755071771756185138910911269064385365060655668874791361639852978401709190515863738676389271011596544112304437149977768932772778075241836996329684836095652003911869915454679183432330010057296614434815477046641824126474801996474948388109154236700045155343060796516348371199321272162094785917820959795989329559040819501475662666809738899120127466847937002503301664917161455187058224346977489324845875354739866619317810413301642094300769614001434098935015965731821296201572524120480805344653808820165227213601402798439277506483279993975324772953292349378307561884651122008220610365662483743601805332548676607323601283230271276665594958668967920897752242181407840409073197043033354772414607364674718058870439668786503690191495061922452606011759494427592458841771138898707509695110335451907944030714419109678873947051849049299537535476491752462258651434904139780154181342130088476700332409349854712809701429281285165497449901846492049199623121450214755716818505815767964286618084848100830774008114964335491840484685271371784076661045866398670878823734322606537736622025561121725078028277536810080815309210801029785009924566253264060152267351375235550900766662571245944737424338815913302086195295214931157654451910975484194379061664440724104090134043958247351051913816864156894894640606550768022978463819896554927395309862359906454057883765744968122139723231810392750386209841539099682408487488448313865334010290248062038581865058594640432547914369940227112981332480977912357563121472209085102577743596229009664211517672921728680582928293147512024941844896298110815707209072425744445363253241973593375664095078564803943680469152464285722102403778453228599445289977469774365355996838587822202355630745593690925077645786739147917632093682242321861021832998864312303678373716492556195176754505464578164083197937681798201830175389265477621121535963524274696033940846730630534700981357526026643737555359356001080187769639050918332520743123635144040171322197976687650756083721090995137647666576644604139378334324768200831423939851919240802827882485474710681601049256709438451785940764047899662490124060682804031006792702583293353451773869612028234871908862779013168201773194356965196347212415880332237706589364336656105073142036402679044391736832885727670558128534644591863795988567359522426945104463079565110409791801327519807880123728016583179348787884896599278110079704440739532558005822099939221515819338690770069296527763793887982869385264150973111951537445470027235527485261503591885981925155572509093000249673564308679399438950181335075433601975410161198745931283618392149593039579170975310676433233938158072753473865667173774000630910027262)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2900529283439997440,4630107279459365377,2900458905568555523,3332927624225501701,3332804475701965318,3188689285478363656,2436561009454662877050690351626,3333066162691518988,3333066177724297742,3333066162690601488,3332927624226419219,3441027209422123540,4629977526081434135,3404994014357565978,3404862071351423517,2900458905568817695,2900529274312995362,2900659049165959715,4017487970315481638,3441091004450419239,4017551756753842728,2720464454055375403,3296967015181267501,3441027207811510830,3440890868369666609,4629977527156748852,4629977527157010998,4629977526083007033,4629977527155175996,4629977527156224575,4629977523933950529,4629977523934999107,4017487967631127109,543192569819718,543192570933831,551988661924425,543220756853322,3441027209423041101,222465965343991384744145486,261155133346521670568653391,261155133526670053709984336,295005647204097173703242321,27747218096864454390354,295005056800169633320153683,1065642236214044088628962170408434736928309526981653078,37783111678449780798039,309521317409705588227322456,229723652944902799149249113,309517479982482315373720154,309521907705524752689803867,309521907705524744099869276,309517775202462693835420253,309517775202445088764473950,309517775130387494726546015,37783219778036588032608,309521907741557939702280801,20771663611648759644268030440976995,309521907741557948292215396,309513052187373504032682597,309513052259448690256654950,309513052259448694551622247,309513052259431098070610536,309512757039468324679856745,20771366387544971171058219896582763,4269898481625084524,4630186451814724205,3404994011135881839,4630116075552387696,3405128180814590577,3441165773926576754,3404848875601015412,212794558642941571084333685,251482546378114711788466806,268409573888082164520530551,268409573888073368427508344,262354761052225871796810365,30108635455098540700287,267204780931648221076173442,30108635455098540307076,552017923551877,552013628584582,552013628650119,552017923617416,285334240503034159461446281,4269929250501964426,4269929247278510732,4269929250499736206,4305958048057799312,4233759698275676817,4630221644776747666,4269863279804297876,4269685155697144470,4269863279802069656,4269863276580844186,4269788524017234587,4269924866682532508,286549955228785299640726175,286549955228758911361659554,2540322671741645476,3693261792425292453,3188794843963339431,2468265085219910313,3765255598414246572,3765220414042157742,2900529274312733361,3765255604856697524,24794892297952102757046,24794892297939217593016,24794892297952102494906,24795396701117885362876,24795396701117885100734,223678138114639618760291009,223678138114762767283827396,223678138114762767284744903,281713661005989285024936650,281713661005989281802793677,280502669871779273676960462,309520136601859309996356303,251482546053851139497538256,251482546378114710714725073,280502669871783671723471570,3693261792426210003,30107626648762680128213,223678138114762764062601944,26861179736819384496859,280502669871783687829598940,280502669691635288582140637,280501489100014571170837214,268413411711666180753928927,297427631382417280946877152,297428516934219210062246625,297428516826132819005354722,3981663682461053668,3981663689977639654,3981663689977246440,3945494157615641322,481642735612651,3945494157616558829,4017692487531311855,4017692479480083185,4017692487533474547,4017692479478248181,4017692487533146871,2535564777426914143719394915064,268409573888082166668014329,302259497161586142177211130,285334240503047360043430651,285332469507516692287599356,227304030166014491901702909,281713661005971689616749312,4143764709392560897,4215875087505732354,34386910944130993795846,4143764709393019655,288967807336567047101920009,214005550966207418919858956,33945342142012089971470,230931693140413786476229393,230931693140550125918073620,230931693140550127528686359,3711348761387053848,288967807336567059718845209,4215751927169659674,3711403721937433372,269622632606906276981486367,269622632606972250363507490,269622632606972247679152933,309520136673969689182352166,309520136673916904034284327,302267762383909433500447528,3152834207538492202,3729294959841915691,3441082206209913644,4017542958513337133,3693261768534537007,2416686261009979831313793168177,2416695927988831702742238638898,32173914188796843176757,32173914026069122265912,267204780931709796948554555,228505427822304281140048704,228496573277049315358847813,228505427714204695943623498,22286062947366245020494,30506893262559937046592414670402384,262354761052225875018036053,262351219097215336421569370,538793986372443,4629973128036496222,3981454775251776353,538793985323874,262354761052225875019608935,262354761052221473750299500,262354760872077488655479665,538792911582067,538783247905652,4414040056906134389,4414013671847113590,327677015372664,327677014455162,340888605832059,3981659298641621884,464033908142973,3981632903651668863,267204779508510738827096963,3981646117386990468,3981659301863240581,3981632903652062087,4017696910007612296,4017696894975226761,3981632896135476107,3981659311526523788,4630186444297614221,3981659315284620174,3909309213839209361,30506893262559937262784987995091859,3909335605341074326,3909388385120826265,3909388385120433052,3909388381897634719,3981659314748142496,4629946733313405859,4629973121592472485,4629977519638983592,4629964329795466155,4629964325499450286,4629973125888488369,4629973128035972018,3909335605339501492,3909335602118276022,3909388385118860217,3765255604858532796,3765464512067810238,4017688098882204607,3765460118317052865,3765460114019464131,4197792511221314500,4197726519855428550,4197862859297272776,4197832090420261833,4197792495115187146,4197862857148478412,4197862859295962062,4197726519854117840,4630212839019918289,4269924875272467410,4305962474826904531,4197788097068676052,4197814501453870037,4305953663701496790,4450068853925098455,543207871755224,543207871951833,4450033669553009626,543220755543003,543220756657116,310712384565024142766683105,194651372189866627919557606,194651372802360576362460139,194651372802360576362198000,310712679785004512639497205,310712679785004508343481338,310712679784986916157436927]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 463458644917827714456080215162059402144439099812373012638572421340293799619516071523056417607822803074319947159985903453409156551113359704528543885986750471374155006292339354949485929117920217681233051472647211591762156804227487741694468500276149038967562921117612612090033581766389017391774870329822504379566354264140526661709229993133612089528151320790619741984435509802649871928025408885136789528882623886394096750767686159654776471470404618316602432153531372126519438579248286345671981885564688935745521977015691581633301752333313024884235818731284078620187074152395340455403780291800205614833642564392931342902784364435346191552360836783911720866489889950726856876866655633398418229286424435246245304165823314220027759823868677994794300677041206299251453711857054289418353189350184850821603935179544372172431199459779906082357032817863462040965832543374212306116463976616520814582376337781442456748520034143980914693248436769986135101986396885461431149302117358442518739586250266400221377131179458139732524298395197904288502849423660895526080226087066855048657045302004881199919926135731641706240552405479458103870405167411153770274754640252279122310396253456113623043242430671072527868827580347993745500301520753093414196191119454285747890940768745488703560714635854552653390212637168311777833850292859647032150444327720531080104343334376807774452765815333403158863989291369987969277098342911197724200352440684071032014036054161163049260050043278649382205569554064457805334534857755449623653461530556599387864548220931709142469218527280502343623727394827062729542448948987617797229864972113534138775717540127110529847791944922885729070034916985555843498990571737805826105011455568632225232359051753595845573253456927576410390927742806211807575103405507845527722332442970186366035989374627176646852444331311019587557429074743133365052527640349009867427148094902204230783822970323302650722579176787062379510586039196092961848513175646951968184116688795044338725547216513198074259417386064115299321773931675725909355946552785090875453578536793824882983510759541286861494994870672170386918058141862018872036156456674337204492498862892490214105117954202537449086635035602974160244636983546481256005717059613379983999632429745220636630884262427475085640087572629534537450676697313103212937467332237113051542482788555285256387455915736179599270704770158375317280567032487070649394143661245504293559050201232553546852696273696609880004201759376125038649817278364739762334975717830503498986971236114247897913163683263355881636443529179488471328813119135875812632598561807417589018275254631125337975328005253247850623236821692063336828827687047310576072147909256920546041426589477318494234721788708626467142868311892890517568007018112643967405580426993457857023441733128830165120886207413511435785217664053402142129191672534931947636249528682047604919949439949147586821468081026668351827195182671416452013477240446900647248310643678642746011087170201343125127882810830220368409835045117498286078313276041592306347349390190477212312695161613253523387061344999255416153307415139546080119180054066930540616083358406915091362930340201876421584985960317981330301154017417036263101713145891156476993211346014445395111910348126267417115666562442837001512248626324178494968312603100318608838386323125128885371487690436084840615719777240202965767230930019006560380397916208664496363801662871138992994255970298372614445308306683017969404402585293452660540395483637706632799914227567945301197924311507993907753671198351655865577967497980897826720988439233256631418728552197355116911494268637173328234679385230134815520401265155233414971448766936537807215849985064978350019107627705957764481380632520071781263035286970698202885082150641576456806916924760242043593073956967409468901833865821627774118559450862106459901)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [269622631183768794732409859,28188912916191249413129,3909531332636324874,4630177654647829515,3909531339078775820,3332995813542212621,249909873458461736281574923807824294927,3333017807532864528,3441165780369028113,3333035391397409811,3333066177723905045,3333035376365024279,3333035391398720537,3333035376365941787,3405128181887939612,4630116081994839069,3909531336394421278,4630107283754333215,4630120480041350176,285334240503047353600980001,3333017803774768162,3405110588628546595,2900529283439801380,3333052994590618661,2900529272702121000,2900384137167254571,2900458903957943342,4630120473598899247,3441156977833554992,3441139385647510577,3441104198589953074,3296967015181071412,3296967002833040438,3296966987800654904,2468265085220172857,2468130931916420156,3333066177722987582,3693384924576101440,393660597941313,402469310051394,3333057393710478403,402469307429956,3405128185646036037,402469307626566,309520136673969680592417863,287759176700890805498819656,309519841453954130643530825,302267467199971058545210442,37783183744840985621579,2972668238117614668,3080825021809439821,3044796222642992206,3044796200899720271,3044796222643254352,4215745300034663506,4215751927169201235,288967807336567059718386772,3333066159469376598,3333035373143798871,252695900208876782455665754,252695900208841591641125981,3044734633616618591,3188920201175381089,3044734620731454563,3188920201174725733,3188920188289823847,3765464516362777705,3765442532841108586,3765464516363564140,3765464512065975406,4305900887143363695,3765464516360942705,4630226039601640562,4017688111767106675,4305962468384453748,4017666091199181942,4017666091201016952,4017688109082424441,4017630921591043194,4017648513778922619,4017666099254080637,4017666099254408319,4017666099252245633,4522139652303303810,4450082058265375875,3585298547746288772,3441156982128522373,3188933395313341575,3188933382428439689,3188924613448316042,3188933382429357196,3441165778221544589,3441152570391803023,3441152570390688913,3441152553747690643,3441152552137077909,3729418120178447511,4161763684406015129,4161781306925724826,35274102256442300445851,3441134978205758621,3441134978204644511,3441134961561646241,4305931677227496610,3441134978205562020,3441134961562563750,3441134959951033512,4305949251964777642,4305958076243522731,4305958061211137196,4305826106662466733,3729365358919300270,4305896488559981743,4305896475406644401,4305949273708049586,1584734937823747352389596230838,2436561007091750084027724608698,33945288105411482236092,34979170574622059410622,278081128469113808173675713,297427630913880183925650627,288960574339203587943445703,309521021829217316309972170,309521021829217317921043661,2139411874859382312565744088271,2535586537648440792181857596626,227302258882196275537261781,261155132968157723046753494,279293744088092273029690584,19797097653767791632988659221411034,20284826289905448847676945359844572,227299897410698060177749216,227304324917506126621848803,1881862307326966142293371598060,253896560878381844193555695,261153657138559822728279283,309521022027578026697700597,295011993460532464421450999,297429992673582371053253882,19960169120815644304629995424494846,222468621639056406016046337,2139341748600753815682359768325,2139339328978659500904604513545,280502668286327467560154381,166828499292906827820227497280958903566,24352170440183073256720,170160981231656687144048347234068346131,2060181287704068120257170519317,261158971134057100184597782,2139414284445511014554293712154,2139414284445529079530338071835,227305210361248067991778590,261156904197888751336830241,14929438187508089520926071361910052,33945288105393228625190,2535596211121753634608466638121,1393962747637560196879402538445858148463916,6007684863965106037811785919715341713645663318710101095727,733359968745740483130996965226547000621513459592738097,295009779653006064391697715,5296681772118077889845642547184548605268641483605166929206,2188940354106518711008780498234,549957454300375629178759021377959437645115,267204928253599367701542206,4683683556138034523246314520422680861220789252053212214591,32470161141624292914497,295010370038774063212279108,19797810808792143845019493331154247,28041321078955369510219,162183503628755323419111549355014141265,287757109908769475543446868,20771623968550035493797628031808854,2535598631334360073257549313368,2535603468218824695829374121305,261146573588835516111664478,295010368723722972020094305,170161468177813165923924059079623652709,288967954964510066754925926,1393954106114065040293544507804626042172778,15165900695090572202071140444275536405828613485,2367204931050850553443844568430,35273904049691459269999,481942227472696063399655954559379803220774033384322417,7181498804399222298555642986110829446556464499,25476598186909184560250470242530677,210371393944979154694845818,295010370146974803480032636,20771544684762912596447036462609793,3723985993964836054261940630915,30506893262560675186602127021323652,32910720952708175345029,2139382852079269301783479727497,1039988658739559828047716912249919278888333,309517774391616823043765648,549957454300375629178759021377959437645201,20771663609228546569633141534504339,2535603468218752640433017271700,34536322565486465267094,34536232504485276038552,297429992673586770173769115,286533720436622982919665053,10571228424746867775851237815301226152680109471,4522067079435597216,34684058707055683253668,1040019231064632088874565193104087734433189,2535552680641041085551484876201,2535552680641041085551486449069,309520136169463166354863534,227316080436573298571631918611824424368,19960030464274294592935722260116918,1524572014448781904819577396587117108934072,1916577303738237712725997696316850756924857,23761694406671751460283,4449939106989618620,20771663582629964478425108410545598,309521021757291681923478975,2535603467923100116571523134914,35124870803259837330886,20771604179638571621174652308567497,163513948826649093879038051512514000332,9946829340583293572720397065254828850918602190,295012729672812405223929301,284125609867331494414267864,309517479982480116350465497,11419310151569971976482688010827401681598789084,3765442532842059229,4269801719767414238,35273453658931121894880,2535588959633141468272687068645,309516888839801699788666344,51427314098051403037788731904317602068144522912415392274462187,14273816436651943170311017570728058302155961836,20365975776477002337445484609943023,281707020430324315832628722,34683860315545277478389,32617572777710674949624,355454296132377754772938960798243771813696972444796313369368212987,25476598186909184560250469437224445,32322587125266164364799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 88951619221578410447479530369646528896895196427783735913838053322603441728708922536524838505129862127357672581652154262289375639156657120753839122228328612452347323535548153399094866941375714412343090547554004952431218334084646584732363241324003690889225791407519622661630944974035689484688206260554399532038644749062601163182205512561414497705675785384605323369084607787180048249342877347673295145439792688252796006394312268687569011239169046648390468832986888243531590934247314818073948931749067974517644131782268588128619720593867817907887437455931401561279570891907662636139218216336458199699899956474730841575233478716483874266529841441209023455923022310487184031574287453424293206727408619476608013141769463502458509583266912670399607233064523843227705758032334594164016798534358313806399955679881926292814456209559596945258091749115700036836201652784148301974678036116931400507504988554693300461084111868607166480603891160319215117858030945642390448544175794902220087473495884476712361572355553827993322264297786612992718810733019603983987039271550512363006961854779457874155636473997269505685088179201614349877063790326649397348090547059978846884158471443126216498679848982456014079503909791679264002062093634078563014629218571282316554720201564458075315362241851273892791773452338102993344805408598627950012271195510529990923710258255908037518634233087368218852251695753767953814717233932506345831976141964281285664317679324545871957604538480359755339194816190165542730506549810788283571107262800012316387808835012319192378715781843821799558688926639678885317552737104849495237852454140812455871508748519287767913678101547430281887073274944242195045931350099858344586533818116835179839649746493592623502540698499257227043791781451176651363234473223791334809422313133622567008362155409960375857388428415307177448752176381365680415372406610591880706520339620037304207145891785707414780209481169737271680129993495151376802621015995684007321931283184507865234975510790131826224271845650697586196845473319334155926742187247723566042389333744706295554972701914075140750592624741805865390867697852455096253203025464619309966176743119079938843177982535813774803384244616614002786564625725864021329285034218121687555395630027694158984956398164609317172562972248182015006580002946750814625707476444147432029102613097571790139813036101542548255179315902216912323250111853243597477079666601660260945631691933239288727771737498039158620957791564898648105204256523930486972527207406614935619294246834668719071058362009969495565947319600083930833024596323352427081078098448802388150297899498388860215098947757567942660056167664945766096720251735944734039065485318721931891978314035648616594959829167234939144699382736228593008086395762575566401808558285218207909075753314994483354697797596758672248219458608801795025050276076634717022802393671557215610851708031531623218472489403521679066054599992713761034410169842241346772795217288239570008639457522115190503573468951053511633784606895500036361132286354684120940654671883595490213150344751977712168380499323273428582754229526709381292021600724641750550997151911622279403666959527158684994860104248475177595306374400088489412727689844034779248129770879165055661258939237096588024829490820748029711928279028889491395840966710967980947159619126258697320160025646393124269933215907957101165119844375118470983170933688927443051574539876144389982425363767429157469843269133570726168067926724584962336648637794899139640185296314121991026392582450236519623549658504980259427280890559824349977802115599330798336023265009868276648628153264229880038442208008564515621298253622144802129402668188560215912521348055018089836276899237585080906095906948768882116532966)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [32322586938345965368832,33945288105411483809282,126951497169917125697488933090054780420,355454296132377754773786389115787935493075329739156951106595468884,332092513105493,340888605996630,83085188219319142924822189584050435833,287123064924724094276169424281807763196,233958488471912458624851263858265831245,20771544757314549063708646326679374,281706577618392367849551702,10385831768338971542009828029904736,210802194778583365252450159749503788154127454036309766803219784135954097649590,19148654818123022965204587353257914,14146695820297461858907139577475282975636803583277752383592448330061417243537188468693,151275946439168501609433335517374969476940289456091,9220190655053323522128866284775396639433780572528766105577,2535598631332954807236491753452,28558900509164714169729300489091053,10152016796702929578769799980836447488006286871141203752951,1393960088857040180746443435768130313140219,1053669612615371175566177824161788400479741369855522815]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 33915754935920400025665017401378183686171719503111011038658231665877091862395691920920167708682115382241112655692743913828887791502396224437906203165681513916506327318599400733364414977299678539706669583208453026986678596115654413663438980381661691113213209019858631768336617339013909339430884865855230535179214353403750311504683655603086453878171189762446318303287247625897616005991279664043888335597680807957143510545621460991101149492644225337072455369676764784975923093725379871155819048613467704274161249807552994220960162555193287661811511044928905880658978438339050960163456649307541852750782159762362967191810780989045494695613318986769716263041610088005906547195022189186023802819710623772231836602126230282151035464092726675322728750370509768281596530017565105465811125742507594659889149676442831189056916201381537711627942013593985938285580921733625874834444220873704900784947485868262157740965009784496595904075856097401991852914040814706353482907122508267484070542470048384695866554603796427107544654302233967373085012739438681080410450664143607839496406460978652561095320570157922184510970502720132709446038012100759853676773445384850086781770921714005041385228957104633766261812161541495617366594208865042911254622592336979589675616183568261718883711616161881907379750357052255829186518143209705463856530081996192306914328242442430036334578817941811121910294859440439721058754090932298684284517580110138293487769431960009715756427295212056163986693038793034521640755001290011971953302002975776590524222069139434588928900969400363177293163150986691028906150003331478552101729634255099581454504646561102083105025619669736520622626668474940393385688711963654618729497554873505757434568235174432615067381512978209426857095313669968830219997099106210698084569516589389975604619639840443399423614447908246592277019866374379877422117416487904523344459932956273972837213679968371000505105007115672682840905690768915404675486523146832356471325586163165155635252943049410214589590227099304073613897369829604632776506132425229120173223790915591520021858538140016328366619057844940177700635655166799436663218218391153301275268441303675254193144740655253612680476456281900269099427229456746944423854332047551750006804584989142893927635966964472217980749665987752856553860156031660282951153942899546419655433421911825215724581587491820788908371912975445953886831981547890422041543551267065155250012438377355279421067011898511995578131617330306260948369412482331929130117122935251634463369896262245960074522300833259873930108008288530045812211554500568478869859283850023791886770807786566503197191995321303000066411397802941046343005052514921675932160241465415742147226146601559058691039091449926970041510150417870257423938419327713043276315625205938305400068078459903364511949259442863682997961014543002276275934503682709603000374177070128568829)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [696981374021534866810227271243581487495297,85080734133488141592428278340436244617,285332469507463889959434434,3723878399419406515654096599273,25732689792307539703668232391296849139908136479041719580471165054047631658,2297877871589615669211180841259,28558900509164714133691718383450419,13418076396514625422042429351732215759402182680931515594725876189965583223021074004314,3367337155829680722555200911708,2060125674460034647933258840413,2535530923371389792445954537822,393320387109921731880190751721792664611783481694052879840911440232,5575845147446642798244845095272027204404787563,2060145021258005555851467176300,36454964027177931061615,696981374021505145368362236227499430132081,43392354223390677035221024883786194380682831365200693103573362,5026887717810937168459785041759675151575445233783089281396,1916587937562055419904715625452750540650870,28558900489821163078004112812980599,696981374021534855929304634939154931464578,28558900489821163078004112812980620,227302996751809671010335118,3723878398829110705291095980431,1096902093763436863496979938829395754043355448650996456222337888948828535421024661,10304702164991035805320445764057498,3783299521305050677263134079387,83086648750906405624236197271744297373,309521022117588448206272926,295012730825764712262678943,20771663611646397596335467165923749,231611788776407318281915769274237528249364045796008320302341029121621605530038,253228318989209752806616308317693295036,215211524946524076824803774,2535528504486444589916928031167,309520136601788924071295424,1465880603761299216141966260674,2265004514635143648297930482963120938236359,696981374183962498649080618253984299858384,11419184925000570179506708031067646754269444565,122302606976210525231227183333777127896,215211524946524076824607194,3763492480381300654490599143899,4305947072536492508,20771663611646398244932978344475101,223676071773181737152854494,2416686253778423729694073829856,696978714916476474264982386881187235281377,93547078084425386124579238983620977641053162781157,3496068412215102958068530690535,85080896402660028639841881043818789354,1366659066207492733503746379583384257018348,114633652717,113022581230,2436519902286258062873483033072,297427631382437072156178930,30505962323187913631267886192146931,1214212565989171578701367990889923564485109,85080409446566175342656931329540635126,696978713942881193163225410263440180165112,143571390723706983691033610798794291707,2476175091301586310109243390460,166173459780890634394043350048433977855]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 3733546504398016151321831055003104528178034459898320305146028369884296780995810874578199721940795921805395786839175464826505491832141837950445332817910932705680298285503358120996782567741793588428227574195190580713549583217383218410449950390446560194070300725211173664945013200002365192042967835231142027357735031218876044426640136331897984492442851193636619581837701878219454198222076285312719239434513326400640406301730938356048161642098758824841004498690139514833811092922323781339891469738371975090161536834326060654100297855429002566885321813028038049757059835119070934635537792657496055220362643559401362451380235358724993829626832221928691088701449185757456061535589268211429241101559438472304552130661330736094690841644416556252605337782620601926441742338287889702926124922859754877020608765450697279416401375029266517498194987644301036159006986488767415885693025436786086649921711026542332599457376141441918265635201598645093235110370623491620362444719595358548039242960512238251786575867510150211159118122240638987495320407498454233865777076706891829581453426141499398629854313749318806170580505925055566126921888560853841217056778316629235994346481670650741133555249181254472499716276825754789868358249808163657756290611195378168401121328235553123602795981400414559976801918163159559806145220274505642301355168045219314782900503815335333256434742324108940357698509337153953348297698151431764947004180177926571495826139821320224247160165036316519050006010509722255001299598571147299559427751192048613561407081986506829019148102986774092022171607530611425060871514441842216424723005414064612439962692175009603832234861591594340582611036814003446822342675833206153726808087773897333304114666331020124674006769971349097150425737020288665255218827882865313744376234040586028382501734855517836616535410239247313516264607822027628169219645915609989861962736501885203672974477536571023433983706179789408923269502079785963439360159806650267380945375435532024328970257847600577394249134252370795179656011553356328988140390160906026842482066579363524535313132917599233596572779087139168301667844827614282814962224524987704557396570097489659071594061225043578386868688201624070373203019178654646019466081849233799806528693240972564362206055611325098841984354734558417507583821754799368750738643256209704268522955213155617685292443083024622395252257620042794409057683901939170392289805095928271263995178660834688733945204116921194393550255817457094134481779985635273789603110067376615554814984766407664851740210054413302789944744670164884244812555044149520177669030455623183465850304893252383023485108199045461131448001659153477719405059710840987139837846855747134093763809450530177722923791443449399435775771518588369256407472466033484028969737930282999226258222178392988759546314303942396730251102842176445940558138477683464077575139725724882700488057184079131311751625319635261823401796897702044413792088025049807672634337242294686677431897702934324932067008108034680302037194912856478199874328833085504)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3733781915305984538622388877825,278081128271184132114954754,2535528505667036210634339334659,20365975771641299059039754670258694,2535598632218290407782499498504,696982703249649489134168797501668012833290,26122913731888301881868,19482031767178800019986,2139414284444898456829077338646,1698674120867315849103647358128234254281104202838251836004018730449431,28558900489821163023960917284534808,295009779274655323624323609,309516889110017677432470042,261155132914114527249054235,16949568225922994958199660690055811638800169501,696982703574168036743981425088598631234079,1862074615857860480610784918048,25914941313973499381307211982093827768871101067871882039409188,3783299521305122719465619831333,28558900489821163060016102583024167,696981373615767788967370575634322064128553,233955243335930953367348563517127801389,33913100087572523981766689873869359,85080733846266708632088552369308711480,1862084287411306759111644625466,282921554708838226303334971,80427056746302973590760540080161864258,27748544975168081707646068865153604,2367161405736433252528250468934,30506011840789780536712614140754504,309521317247553995839912522,658863765047480833564429114803056401857100,309521907597321788165470798,2436547709794907636436384299601,27586226269962689858565979925822037,67599937363292345676968962969742933156915273415257,10393154581407842655341276625114402029928102493,302267613945190943207275102,309521317193286483294435936,8251972704830270848738650541472343243308710498,34643504541972847946087474830391907,341072159919317604138189873556739100372999412485991728886529358770751192742522,20771663597138697861373962836720254,34536322565486463105664,3773510849090826670666253613699,3763492480676610742041685408390,1862147413749195516107245573081217633106570,20771663611641675229852597520710284,11151712076953426178616785884384918095436233360,2535598632220308038011507194513,696978715322273232442685178436080498784915,3387157494051966757516339886740,1181544793663738137769156596524914416597659,680631866995914133150873128832839021378216,30830520495764186554722439661009578,36454765969963087641260,28964152526570973050110250131798701,2179035620733156281831045216943,29074789135630457387696,2178967913803419855137935211185,309521317301526822622411442,298631539093010370434972339,170161224363048968507995225404590799540,10142403245063541571758180453595830,28558900518836120690575755425921721,20771544740387521481586836091714235,9813504042794500927569129015747376431374973636,28558900489821162807697973338225349,2139382849275256179978232543944,261155132914114519732599497,2139382847946568092348486040268,17526081796417994928203347501464271,2416724948111604731999782222545,1366659066207492733503746379576787187251922,5709671412660775642841675329738924394325785299,1257898213499503969488221256405,2535569614457565370476894108374,1584742191379025358923307432664,1393934830117289168279579051821067371821788,1938453072505124126963317885601132298517213,1938453072505124126963317885601134714436318,3783443383182509027734415424225,3367337155829680722554127006434,460614315662265965831895781,253228075402186618916033752672221575915,30830520495764186554687263879346924,3783299521305050683860203846381,10660888785588778901054776067967741510870907632,680645826161727565198400144518654738709235,170159196122078928687156436324649286392,649561850659699626344014026603408007079058132265483008,170159196300359219305725800727160961817,3451230286053315031204413055474699713946312682687698288011257926138688,37782931523471180512093,1608292428457198618838897560005594077476568400003259355239537932841354509607648255]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 27072500265625227797657810792267715507107279086076355706526817657143376070381842454206069877729803939234701056830870496785711347917547139729894889024119495441464200055731348429607843552780210669972020277885039382700613326464210267101641513571732712085658295399736580303380959419308613259181563016980044227641529537402790716247029853934892282482056398424517496186504036993919120102417120028891315560753073298497018895890724915750115012296818585933010575815929419082167027075456425175616064071553015135346983048728071965532901663755501183159170394876682958004847488369073883583789652867224280873668980155772914735680726406336932620096514267354924236322953549767453031483730298141523631220816716269049033517185669545142636183605020009721229992470462073313811153392991614491987146275571680207946828662800551065664439960480046291932091510230949325683273456034787379873636748250633926561367988467509929594903251353015713979411441704635574752472344764041337558230865890870714180063387708116065454018774261660901350050651419935568708440496130393885200859507320528696531756348203384918326847978468029878634132622376255999812828898601874689789729648219267894875328215167249679868263389702914697768729561419106128817152882227798952233901660141904510624097572620830157989729577648849281944534491213870831801222310007564363699564547339243346181499743584876995956701789591743583369436435474919598482172602719721869459496233131570983636052179123126222431877296751652111315307394914347415120640062116623182283565243921611142988097087284332960897508301704337415211395432904768356986927267991837922382665335970196044541128450339618860809802345776495668642648435690623272046406450888853060216677513267297455761046116461986228076513101486692508196782274135911179139998902677641559341350099442784934771567819090925631519014994427138678963290948149448142098001554505033481558773157970491593847440907192406978107536815006940626381342516123432726121446204238006597783355981018122276361299390885145412727349111956250344463642022376700128169862065047895243629828650679260357782339830002436950561645240531424916134619882669099062687964976882373707329108927090571661540162361614624835703731200129231131238145016775583232240666878268992985174879141708692772839032465990481609899572970624229141674413801014074884871047321308913396391313331796957292104056205570802117144733998691108514689518991861021608579776481406823792482528483517677380187483600761904524519478624077137660546804084521251547934305852718312587008671002246835425198204638360581946938748267580155958766342844889669052967287092053525346728507349851785498080640195196357598178826448765838173438290677356108033609515215559421566318878861774572031708839249498244992758278392030243675390402516704821267834306788638792406492717432472153011651258363282888927530623979504102560255089784363657792562796710050381273211172300621650435630936454477459727703049581915296741287072974497122073128155987417673003329259945754531338197014577779035083272465315894802204628142548908288790942515543960398761609162317020525492395233594769192937542921218403334064796928288917388039674290207455507578374622101044252977927142)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [25476598186909184902532839894760453,571738715348848481007111508051533513673332036618468368,19960169128078940508553665413692509,1339510256959229231974047556741453926677598,1739122272408296125116238240158917659929661970256829523490225648975072,1584732519972108175907804953826,9679220397535906300379796911529086679696293092,696981374021416008849682349984063517506790,28558900489821163078034899139017959,1822441188097977417226865097960,83565927869654366254693435583032465133173774312646450940263678,5709671416650406979207696902906889940396293381,46773628239739663419834078960440030344765999004936,18824235340775347997534425465765135,23854066624079819528806049549836477976589746289327878678844061159646444821,265995558306801545015475480,19797771170528532677318195191364890,696981374021534855929305049270319038741789,2139398573428091102713608944927,4683683556137989763846290015919961920557772808145825316129,2139382853850444941256790129956,17525824338735171113240961443446063,17526081856871222749514195301317936,2297877869816926798284115688753,696981374021416008845697781199944704376117,19797771156017880778713777266507062,2139382852374705366970240089399,1053669613641259913170790741251963410240296709643844923,85080409327713050205361769213288430908,205712377079858360215767046151481480066155002962598459042787900736,295005056259517751550950722,128983229165866174076626465393364325508516498062659,5296855388284177784091175670857169849314083879620063280460,20771366353693719840076122569882968,34075686221677948312214193873272175,309521021757291680311754096,309521021180690184077524337,13174649853497421528246838546175909214149168743825920274861673636984861302002664488334,14814451179527733957817338143751361659250497491347176316676535457653960783899360902545,42388365009856058952984241292279078079973869370770,5174360963117194696409209141979780315047673236,1363680732225297659162736943891246210106029657692194336537029230156816380707880359,166464933132970905658925269894463937137816197590727901300316944919183468412342,1043069852873853344465248638868039043916591575617241298102673778484187283915662091650146385351,20771326816993160454655685795003854,15542714818540156063310731812866128035270601649078709044688743569638120306120289828325,1363680732225297659162736723199914242324976004893134651925776536097154838896721398,124345744303416142807458197150555657604849393607264422098651393213115675197180161659649534,4139782725533755417245709385215]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4255277430247805538060650917174896496916643497362326854278956474683678908343129141261539778880603149044436442845385023745684588774885999416052078504561887525860050655384677324249181314473409045263075883113945542907588411257673835569316641394820032138003865433069595948928130516245360084773970496524537942588207125234174249399486024313894904110732625616855684342926026991612032703290386230231194217178877732074525890589084921852608631747616065666687532874499252788060159018505085811376548272421006378815030121570532641060841475106332837861530509078451701498646569575874099658440216111037713081911089617555570126202685005761949448613915392495175343833097829523865551184051044751986906224591160214886337585128051770318781995313076374835756107903497636296089610667264740081851438384169868179098749652616016157930815202673874614718727359255250674263372002129261927236206626774411501416881583454912513243549728372112183953065963543568264488465052873532982377785581069029741633036931237503627883783084485630513727267131722354374997204759261541594790335052225079711370770565193062142291171547302085793858836174315128829389490674582538607470470749085863052823243281883563735183706167172619283344388232514016314708441924205541823093817330835023994725339166573253986706126354718996633034134663084241325074083699092608622413085949440629709309656915783162053516943347631574632077308131898409943923279191875450836654475510838034447002387622677384881730611940274968619497244769303155575191817014269611556570526811767144143571930194955998804830701016834546000294388063091077660439667046960676922301048244738876142312785645208103286796777578275630588147462667272505489296589831066037994326997256410124347739067669593242734906310816054106452520366042944862255135379066944362867290360382859956458175899166614516130004279786885217522114965410702322896306220935801670250808913240927166233357876444051364118038179899545771020936074250753698813384785668132180766430659767822350107762866168991986714590651632005721134757108393684600750916877448747869141271095500581190598515024151637707141935700505609057558097075457814047728766630530077522230267540399461602970621898888198687157172093260360035814952703178846307644470886742032199383639435603755718546347501162197856596568207757853886983032663061053766216894444422228347434750837073604096549188856288692207320062948713093094768695632416460924482185462684037894948203458213581123254990511903599842039882627519049848312396553426475922934076643543693430983144374341726504464816501030447332910399818376256000180421344655777168401914973827253132518268654351813710276729774210905292287651111673024342720914458867747035161474179523445764037959522159412985507706830736442444476874172279263989904952279872324392322259232914921266470745534983918173269697261136464543098356199418306332530106554711692818840868036412050608508644202349743928338227332791122748265024332636947475165214632331493197364739908)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1951196625802976387225718537751,20771009826963143520249523743800868,277818063226809448945831058095985016362,2139382853850444818098602655405,261145687928841642823139051,3763491271455481050865130684211,691536854203569667852945535539870905548706,8631661474948665881919332286806226122509584748166645563331,25110883729734441533669312858837524614280859897867520629424091,658573469800099810981341632160588691571492329934864371,2535567191292615268062612570104,79292128873345675868336752035053053748639297224703]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 10430156690409212980170217598782590006085406579404614855988037624905791702247206811899836214346641177886192995460022190326162337562155095559404701746029277412872901652008199888242660467580941437379820552123701095028838935755730519908629151463080085644195885308408650044037332165248144420941774070345314505159234845627180924951268114769330923362741944304643727313281492159568198765850371166519499049120956842673001092737541702458128194019913496958020927453050252271697616672258291895281102011265166068692127259011138147597766394679526401675244509502465463850034434405108365418694623512452721059122339481840405932852576912655043055280066189642870296915609261843505589514977113099639691289539676114030868591504777901256791728389305478264289386831467255485007894106974069206413474719870368321539869531555320608368413510898023541980541809913235269876849539304829798553193945621999140735758861738531012677884790415677832706914913195829532843826167226811504916627393014421492937141532911089451230824576181493266480265046889154454751304118898025500826988590164960758054760573648293872151555625107421993101542860692782804590833958888298021763809005934828843517282061581837611259562382735422824308927788223651620465750296447377223493660983264060122835542003417400497176559140500148128014939001354775717671081063244161772284217262373067186188774617595396635392690760883075990204004438127147765698845719025415184105745253751067845375277017210285967304197001593350996777582209214333703650641968559507604223452057547850866632656146361110861218487288177482647387480742445586850254571158257823808849812087979699103955470222858399509382394676606452899975794127536805702512737444709934258882346327270695142888180248199944796370339686785552888449341786800908220475170922622869784041440613222588725501749998132252896358141252583768328595593648845129630694808764935669727874089309493915818495580949861605607444402158230733214275116134004464451623446882623276399879309105657667684198000295686453211349190397208523521976035666270653227184575206459216098939160137521281004196915425928438723121329542154796307856649558326137594038767858762070220336232073987297509988471655209650073288000731804785579150538340402047610492744446694562784254286431268490720281402599552040786212488064681553240157644224601124307993471116073104684345316980203744839880521604306655655360569556245293566647269984767809274242270840876853988802226873065443920227005776400880084321889771971293777595274538040532833557561679780940545634375142662468375009116194366110530712469670695816085639951818853446729498350660295827721044255680207759634123135969677289574306360222072168976383276950427804597028854053744020936403826007107829446762307628812032032987882054892131301064297579438273158313795942585704906171563929362416569589598797238167797125587394967947345474521472338674163895935211946404)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [9679214950358362351881071649998468476482404352,3549230175824265217,144231623334843022827551643220410384636,2535528505667036179848013299965,4512044055195634851396701719801435526100613025417715794257,2535603466890064579184571400536,69792323471294781097346735364755642958233507086691,15497563588263930024928101527306652,6277760298260504773680053803215665878498676887528040710612,691493651210394096962417080474420256326105,5174322840856977451371709639765039052998984156,288967807336604443114193373,85080409585220295445897991634620662245,23965343830276556613561242454272336994998336414525031398812943002928300520,11171279979939410185210236217700776445477622210951524927686531660368447279535835464185,3451284598953793508664945124910465751320721861240863727729277583114751]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 40811019550608230007008072326571447083020076690589199413212465592321074246916096023270014597977427927861845121187357201544373194727500928661951705420880044365662465795495658368694730981282659544684551912689844485268548500673098137650020594609052231968767427518046801167046881873612219340925125353575921896323624601986052926621122877384136744590484440869445994740073139177037032653871839127897747447098510986890379459927337380765913215677611111615115820475813501479059187481553724825135791013980374664603201854707787100079317793989035364200648293053288577088123505941069340936196085321415306431039667250088475737236568449047109097656175382894291453142461201091867028328158868806557518954937160670836736436534245974724075715461937948680968853416434047290627764228867672397748561086567774915147600399433031029741913971141708202421782921383113271725069743161736528704783953235019091763440219062022993862940819817336599106528874693440465746247870261225348253218437076424989560487687901527144520232472188332509911078671282009836860237009239705694049745249874634218094785546574860240152291434835410242502987274275719238943321368045030396772532136388144414435670532994681548882054584837276372111105897930188300431226041413957617915928741412394634478373485865101924258348515091646397560537510799774884329445641843289454899619262769869402418917390383077078137932899247914362957873460133219511701235143478923057966521075105500060732081421582685491373259193178142099171827510655115549208787213629937029013884484445080118794084943749612605401350071122142893873109493908249799298362904403508726727833641175139560010118121710103385179083687940497153293172160558242565548947624348204910836820892104931525715869541036455990474059866275767252919682087896999143525901050318538906054731564358937857107434244216497505615448531858461830067576766826601103824066373790945799660257975427351018804092013116791531970347056441156699329010506486057460436005041884759864098852254189332160989852202859668098607777212306267591439771829059629288949437202884091369167247712462457776483133595910887985831095165115714453797791998378422796710612058788831950821337387736471730420519760819330869473391724241101447890061744849294074534597477141973789688470720742062548450191411340875941243063592683689419458337504379655036991070690202019906667030337550425653892724314379302926396836033794769966536147278803998381156766404529405990481456547450653954572027368571863838711970541728006765930523645320865891719959651792837350466196945369212358739017926893256231044176428973630310076362119405514120703181541294005453676566221331648428266372106091597808408707296796426982152407153293020271128876119621792771816381932876201568904808140407832395109007442469290851336505738339119439054874568419617414711701657849237061776006247975163705774233123628140604978158355106531852424259360056210857814544526441012408369652)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1043053935130373095293746136965909019647529236592384239042688302442336252184375562069415969318,421299389299984520455093349013431653280135969462933955108108288592,6277850114117916709369285306512331933640334888129493647955,85080896363045947382709650666342564474,24795396738501280449147,46408074293773597153119898763790875200104373305987,20284756968898734161355306425991812,170156112542091316681658199807118721681,2925457010531806227238074047169552293249490306264687093870722067874519,1862084285050087471287615636184,278081128415299336834925282,34536232504480978453233,3733749273570877078898041570034,5397422868256819770357688302587926526751818483,80427868042687119805151450560694207221,23964494559045445885678987871416150226026417070479021034179696396933153553,170159033932141247012686231631111537432,5983515178703002960204276567558182223790393474749468525366,85080409535697858171204295729114792766,16876708012936655694028344369103681,32468539656637070852989,20771663601974991489778396503753605,2378714469645528271428745546707833198067118989758110778258,28272923414879403580785625787375730762698808050440509800474171653265081242,309520136421534974927127451,10304662526728900935466044191949726,196321446387028384202069042454340266740659247294100087515034111363684137059293,199041617871196255526483127912827786228182897971083657627247206710961705993190,38482999080508094072039230878827687172141037584603451655452173799390430211346454309136372499808734746463796249599]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 12251990845766574341143903246915278784420371999998342076044156586893600225802310241763975201365931032102122870929271022755053324413185831740334076985904066928450308079344274621164753392013763862617744419983462471447961115845514007357253532278869249850690435701160615560593412541449152260912939076347207208133478941265047561257531007623473050908860989047304288493799575094201126563217396991662342640575578169087080131825766003319381102326110436303280098291270612464622093613979163280250973021402898871799699941837191280592683486013354450833504090696049378413583126875991249174281432271589523864168490485470503658186797445533984235472924719720198387651144646471705937747210298342398179444712819014707075024394059193366964566448749654361121531920678863752904407275056447632755407003821778394184370258174541315027562829884961811449894029619606086342081325713271228804920546051835189328623658209095103918459991856237050444612167738605974620068094135235170870286621293042280384345475043253781249457562770819563733034331732254643432885102477696705440742130388776039965480357276997187343339106255735269320321629945055161235192452613602798961550959657598267724747705313537559454947598814974853607174640922933364235059556995612749975483647735646089637682817309681522429651723097490665115591569622366465564027562064970640032798718357115074773992769470143651209633238335492609715847805215790179199044205948012961237049368875091360036872316858585166908792896414329973451605117360126380496236323194107829913710067233499767031360721120972698376470242055965690369056632452750557813089556268373303942644218832012619477673789336518585378549586960878538670437145061249862566984222456815876115947848908078762951314161786828804468471463129251304880298809793256155237229784451506102453958653660595229779527382161471504036689397887959751799408109958221387792787327823382402241475243121900720084493738205959244474890083975473063991327835517328501794716501572117855796404749372220180663024145704255622331571697131176136397428778678490033607586678166956036214028279464241172266637996688649785498921040301167176069036743643242121430640948200543738068367465642436162897271972408721602779856073659426333894235071660443329336043733293437197077482188897261699636236015058953623617266104690342403159088413196497425314906315666207680188990105160637355813812865871754694214803865801811144749329369383543535743638524555704291079290911284042868492933160010088736084498107214736613038075029152487346757168670685160471803239838624986320503131786295342490686729848219098980999702992123819337099706902106354511971365083901712976690651612388984881425818650696160382369870403045615759414479152937351100374306386013435299801492740942880506327721624220532632526104611491936614473945335426737854040643229702745156153100426020704088194510123121067366231925508530051812466824862422373)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15254035992299359008612283017774151,302266581756288517379802184,691534195747578101651667040046919189447919,357098796353409316094024210946757726524566702600887806470859932918,287123064924724095604334960205500663032,2476162995254988474420257277179,1198462580962195445604309550333,2416720115655601801582084769022,261155132878006552507335941,36454045292853947483398,1698675766371775006784897149632781647574138245788955629326563421865367,1698675766371775006784897149616446100038760356480876862732266178495896,766339124098781596247067614757545962562179412978845096,78929295961323048859411079594142278499193861195180,1862084279737208899713297302957,2535528505666423584736448103854,20771534832029731627527569276618166,1043086765506825352701886122637501056935535444793191284045092137019350226772102061492928267722,21156313030158043447248078425104782474028799724817155084316728864834797807916922836924361951955706167547616621457566136157690,42388052734061813548479743737241733271536236119551]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 118698662485937965503144318716147422844158534518419918687358565791794614114796270097799660307331281839225533974856854982515631529261888850583013920385752673339646903702565079713475178845105439314615491814267107423652140169781281288418873541830043720041117678130375226905164936662830274557726486307910276531593409799701267746722630333363521927579234058618809162539145096876661698142843576952701130350435877344520932694009021048464684765725387749934499332157981783475599289375896694364356947948987822837292367685756537287993771762234200478804261563751121003197226164212937597187926622106216725146223941398960805655964235746692418025208093696497668367818592504586669140638050254917177361302586755635759314429143475505296438515729193216158719025061991661578983151098044201186592666147842912974261982276823549003776927088186191466902777958481300523912989552706267413277015002479140962649682916371503919337545513289737414259358662519520628364265691113574329385907803412085207281546879486506423689104406494609197208491746682588679779971506297459739019658443804670591410489249435635877712155144670926572266028353281303650137205644462197496940539588076930503742731568879342180193493256641441349784934422346094252538291858431075396517809500959103584442196377345985117931331590455716124333013380532207317796218476414255413447344874217033191629413476994554878245009367554879539669193458399633903537387955753490435559540705629783808927262393712956570611767305331857745119706424989539897570015892157820891424842079114276096176933645949486147563287300913094388416711502137475909300672575618272450245775295995719052973863100966935129596432480520588765098096545004148843185626526571843117899602317844563343371423773645420496055398530732691391879520461989462687274191372324314807402894969635167428676539614575850905162053153437315279344753757822431064496591134280890932532948169133904205429184940401248026383355228972912015688206838714699809380522742471545221423512858089744647214177861912435570082972761349955891286500411041664308868148760790633928142375146644969524610714698766066176227352740080104264199441784660823659839681178465805793225452193514459017052767576608334995064667484227238964805224218843243676096327753036424789798819553865848648572279660522314108606514947377161854860779914411295818596799737327540515183809342228701555779832091838694569263813022775905296607538076501036116375265751881091145433620099641783490943303578261483139857830794480262376246250764723376851955584622896964174682056210360498879288937920266993313816318987112570117211622565210679454054090560068933048567821701367691217483164944361405173875703323490942998194433890864098808924030280249056538471097143087398840954716114915338704835199293950390721574108740497874785738263053186502023589412885801749141024784697299418416906061732238389608492136318432351515666222712)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [170161468306633891232992272972762727968,23854134055215091462218743591047671820454841185844578129065861014895347251,2139382853850444941243904968260,102314928117172765154336683786472114413281030587974,85080409416855614695027782898515199598,309521021829408666232440431,2416697142818636353835506484848,20771534851374907582130056791606935,11419310148911515955226479741719239709822764713,3733738388515125134889763358435,696978715322243508581787191930305257686856,17525824338742845138919611322615755,3109858921119466429900986861516,2139382853850480939254598354915,2060145019929677868381021685732,24307414707604946395898331812666943313019758400976124211775481,261146278368793577884633082,309521022099644417903708156,1393958758817738099704807711669349807769599]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 32614863471912682334795991759203234853851700065550686984347154784785376675844311009016011643350019886668643908569225186420625959624611382132029141422853265634358491886125876371412088771852828586039133431188581957979985576091940139545006701768219111831902435046407820500276915891084502848741498388985514282679385593204660789552844538835922777779368403505624949047057364795629262832304722408916022068930090133593653505960698447625691422772937614327196118198332897133797354194802919067571290027282929236390311402121548310989022680377743921009575731608579462905475733019475869132941166359481109689980333196411375947958063456921652528064989977162864251437624212432033863451382077306289665844362103311928165676972426453636705101963376967289527482202127069158628922193178557346337514051311516322535319176268108931555255590161520300923841545026357538378805383764824054451646101514531254306591802234516386220180281270123206888334551844053232099202183804498358661596250255451598665886321324565073048004572364988970293614801652273203420107639906973858573689250341831228655685650640043373370374306363856162870410825577577054440838337668364419227273584531961409666675043220093859169608633170345433649805730430922845061143731612644985663870016474613775834577555856624960822781718099877485784516010366301466894152775661597333102300068059940971627953318046968738444577439779479467759446161606331035236433881034409995494534615964189446613502967429312996138472691273599247173590461305891821243753428422210270222713441462035915117627128321659989504219303140474369544311567575167729748409081288265277144478561955888721991855941549911392131719875704769442246390815278800972780740612923530842180990868566321392934357805739578643503366082401255206655993031536708669349906018648514991586530570633211888464746886935133875726571632331444802535449751116835156383404563516694711706209197145034639420217718751909710260044776071154934558414219919674892571236767708528134192211473375455552829694093004828952251487483860389385282867215171216275418298992177700804635239184089320575017434932974612428986216916603690090588044926576136590514000561108809906692290642052735841262102582910004908343179909069236132938582254558749317170071712691847625803421886543266196617040669501800513309902845600877781005732459158237848067579687129444320551959024811727588993529586386507332736026683092707180494672990004268977829853710883517491684915670123649335160348390054534842436490799877869009071943977242998602657986694542055401396151020645173859153708811835184168520388710367226993472445449721349637547940389036929220468869819055908758057343331441870980913259115610242290880274116492850725617321540064483058042624845718904323442030772100133386518130055678138579132773663104253533482185274824739592141136345227090390777436658840126516641136063657201978449539063846552675717350237028852)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [170160981271278016495393566037111687170,2060182498991701489093278451777,20771663611645807696890254180501634,94768056451,143572607906006375960495949711672100999,143573175942160591869517693272168614024,34536322565478410045634,28558890605644399850649522949900519,2476788187718478326155166006858949871438120011382577842495,79292039670351588735838439290981634215997428517199,454574999820965605759797585,213351479155282400882202658588556282201,9244779440161534910760419624682398889352559214151657867614,302267762383839047575390559,6302358065398380747788847981462787703861675893425423010158,309521022117447692461951344,2476788186256798244749055825352181783240914321709512149369,116928070857639294660488869704176333834568384661885,85080896155065975563353879781588355455,3733738388515125134891374233985,5575845144788105459124091946769296540402567556,231611126074006003844570750604850087869326927580473150619133541131957345601928,421293561427583607262889799490857700335416697309768352422589122953,85080896432364544363243069945636604300,85080896363042316620249683705732286862,14317775380219136732754224898269296107404806554,2771054280193419731478877393816439690235517358581989394843,233961733647573330970902385238375156128,28041825482103433349539,2535603468218554270909085993380,2535603468216824822681478056357,15701118573208193702105767635496302538034006440,309521021829217316310239657,51428148134854339147242769866568931951029703061974373897357741,13805123936569735990563053159051294375273761510588173693252638494884776393,70000167523694036729106400508887170266171928800302137586025518578326695950459422306969268092133591526,13174672106387707095946190403470930474148821919218252806081584018100031017291566434809,1181545458359063752355024816765402197150207]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 14226128156508383620817350607654564011036818099414254442424615727316845867717654216408476816827966797506906416381278342324875921513107003867938322083955917112346341809433281043043355436841782619237037241759350018303419694417564256092154552073287767117869799572347205507075102058642363382029955774049296142329657651414748819574956088693947557164955649929919258123934226628986792243913503364133445704275886076505798511255324912083628169234761431862089488797859529577396052571203966142617931562262141403196356293007213212589366347995770498016827289739736953547075091281086042007152141885419021916847499126221834213551979281040886156964896014698674032288013641327702250732887506503330163391256821418267414873333626994868833793745067806052453853156125791892482295257776151520558448270125310543228157910594966783685180048342715228782944309577232928351613278337616495906999241485340564054095939436582807406516480628342230183132757604780261264854350091031498797033886499274549988631080270770347472850052736572027053223480078939648848037625777198886905638123376371982117125409959468063411922359746636276136675964796654768612043796697013536479739766915414662393813135500347426493740637136568764754393762969778385510156183720543109354630460364246043676234160838358510208433043806105112347897202771235286914334674922879484215629308692391647215940452749547492016569018294208536642611543379254970098481979102321089089726771761459965207066798547653972197249666939182161707068580398159527155415832711487030360371057994682873237334647657639796975707987286366280334513106307919367891879213448002228638022538992233378891035180106588960831597373396832189428908851932951044072042912573166340775583973551181589542895015290291177374030608919296149418939427406714728173349943208480211862871479361455068080565901560406695004749382525720162124869788704851292722777769201767648926644525127420684345694473982286765698887523317737783960169313491779553047041325432800007826618489778761000930705795537713814045229044618896494308524636335421189839761512575680180323376527652559895505978306877141479625781902427900826069755791081902810445177878499437569763062500869951688039277763380323381127766044816050682837836108440783468864108008024410701128488274588425779068393522851593292797033034290606546565869858589180110067161284777445930869494640535894311173623101985951890551721254783457805815764406837704298991851327237692404444578970736821504782822298341691582546124039973844462536461222704649815703976156191190261585114065362268665682314513927334127522337155044887885438781658188801555186811015833267719704286709997303122111910462516170224229457633623074144504905460990746058914697797940341814350401423576273136309047896936076805960433884667877629018154077733456660693136046794720245168436891287731098104802698828717353258114547273603209628616284452164201256032202883402177675887019318768336813870059198190826215268)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93546720629981966760006938847089824081539987688056,85080409565402373894641550811883784826,24307414707603484715816925702485436544931561195299645822487428,207353864169469274051281970354030033985838610434042775670970796947,1712162321723579599532316228580127344751070175976793267350051901295511,1509923228606237886302623087483714760222904812288355797760025372806121,2925338530186211390110832249343428155216546250153967286857325802310647,27586226269960476249261733025827834,549957456572292731059508834098713867996159]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 27747523135084142764579679147687136397689897601274511080874776316124836047001044795070318501747580755735102534067062497006791275617828885312949689673122049957149324126072779663222348213520818530377317711643720633663068785891521295104324731338999326333798633383066736671087889452166046141143150768027528876255132951048945267985259811289037438245700932927177163486397600045574568171235459134545940880303682385992248396775383701218877804263307899282631195003299473020431588165681944035957474256682533529274295874819271415787301040573609420873885620126574969372476740887353671558935922025694680857562794429276213892543423681030149827046098534555334334775814915944748250710943449950474222286902795892267412709392199275304592904926490130908954893869577018166930141929620839180216516695369238819377906713964146641637918052799013888707535033787245652227949873972133077211585080373245165972955596737260423173895210175907694431042611108215835273961618814400406823442645686703258267283798062517235727843678554060926289738323728459298868707427024630315821205969805553759337961070264037913900978353427387626421091821695451166699773131125059286277032118310557173335773951387426247265059090434242285838434315829766897222850999143256043628454743042054994631683056782026521528548061131477667282572365800810503247002668942411813304922577434248566039386268792139799185942164521917364612230850641982277577896244346785000230147281166356617026406186908895537835878503072277524829489292206169998994266784165385147943258883272923366700524616966722586932276033480716024413698913876895243479925727430872456645015403217151874373251873039536316861760076567608342249637290609591420592116801640521793945177143199046338321773039089691630507915861170476727579451824606072826301735050419122977331756308790166132908482663049909994812837497705627022894735407668633617027202090532149442668849251871332655483829239248545220185184414419826037514108559366246481212793485106914686385324964969371375531681727213206933303203600017100116491055395444475462732070048222200439405987651906699865431141109012771644784611400751745819738228978010750459983162466959413480937569232001453510724064217219291011755126687045494089036183920183995708563283882519592836446203692807194162990576903172818870045689162768651582246204311516324363556063635319947622987764843501466763637373702214826978766596213532780931546316383375256572660860077533452510592977603406006191339933455761050893898974113700796643743470043991081774552737936705684537000370400638147659409305812465260506807135210413941642684157226644113161446576532085698490716726865521176017710282489440616984364688638129451320718124327358466231483748140433304262055076712400752289324446360228348907103354334434075956472251111432807479654414565480499588083741757901177038865618222)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20289946997312739755853351803870358013891364211712889046060073,625316842665788028998741877278541847911285821603452539114711567552,1698660956830759184773090879728654142950585872125881518386542545358116,1698682350599764865631411977462274749853891557697343091086449904602443,83751424998170963533750659569561685345,2476788186256798244749055825352181783240914321709512150370,2771054280193419731478877393816439690235517358581989395811,35557648399514969280942223561647674957439590792573152380996964,35557795519086892406272625962962281387121218191528882006805861,37966388083806363738005011591652217930596427531970019940781417,35556250763581699590303400749158913875464130502493720935812458,37966952069114031254277148690299870638610689791079369440382318,35555981017417878324692066459055032003401758609411286170488175,37966388083806363738015903285849679531259001327021957084237168,3163444977673371348454059708051110003067513704916560792945,2972677039846903154,212295199268590835585299873056336859100116601827225624731512622451,31879288692395890232693,44195945704483312785681085992185903269246847273390360748248438,28927161102461859155319,3289501857780220830149807247727675690016122688962580582582266584518008,31879504871771583696249,31878297830102413659516,34241048387993196055933,311020651182529758754948636313901185934917803207072390338597768574,44194155749691581427494523442858191708120380586095650300906879,36012007788691680152960,37783183533699854126465,37782895303323702414722,17710892081741086608771,295006827147074182463671684,295010368921936332549574022,3723874771755891354516119670151,454574852319145377717308808,178940503388830470720081289,20983681632855662357982740183297014697062648341837220680094509358677118350,411052636774753270959328655,28272518989348911035146254958919354028252777363301771872191898632021495187,295005646213127108222668180,265981981647278481251650970,302267466641313578116730267,297431761831604795537116572,411049685295701477432806813,309521317301383885305695646,253904972629681872006565279,261158970269229623964290464,253896560373899528607059361,20321113927615809816433885840008804141980915662688025659113516583371558306,413471373767621662277946787,309521315283707463119883684,20320412945961583398684057109283369715468869665013190796096943520209063333,222465965307826231103475110,3723985993964926137249604324775,3367348036162075268630511242664,3525804364289945213765622582697,2771054280193419731478877393816439690235517358581989395882,3723985993964836091648558124459,2535603467923406563660082728364,1257898213499540007081870249389,2476788186256798244749055825352181783240914321709512150446,2436527156283483226676721896879,3763488853161210035830299446704,2965857434405688767702722595448331409506515355166291828875370716089782,3723878398533908750318340197815,3723985993964836065257055866296,3486192700884326153643471719866,2139414281789306021509197712827,23123214749892437849155330336509372,28558890586300848794992708804431293,126955472433067758596344646958569901502,186104982232517322365671068919325674943,17525824365341722594201208133275075,30911660032861337989466492813594052,233957190387813648154716796426132671941,20771604146999492466574563649801670,38873021591049371391085998067493872174237510086891042609100986666937896391,26043852017422370708912691553783240,17525953113526168670173089348996553,10385792185695836846416494389251530,691530872677321210459296418401600739626443,80425758533430589018134332803845344716,85080734133484514815455886989712051661,148219307371725046228104183661603016142,236627572248052661368698637317915692495,80427462394501091991190860925938224592,249922448552422044208484159472370601425,69792323650966529531190707912319528396522185870802,166828499292906827820281540474875923923,696981373615817339213923635121848692035028,3723869934872273547238477417941,130083280787847176921644289845547976091977421311446,11419310151569972006240404144317350303599644119,128621779008942860494481291656733814726587713342936,28271710039541385493985616924314714903799898884909711725801214374524112377,421298183581260409709296586523447535133744742820618186220265426428,15879459168676137165821986944762897606410653183]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1093148260886014205190886792021647322326264297968226749600017034397063230144920257996504655805962089553152116506677293758072869082284506145011673220326616519498851935504460231532567654064510217627177288756136780353412632638110124611263794409412442132957859178174943536791571951279536685051735307323675733694884672176410659583893262761191017693480895788266968225710921376047654767833349021510317941196337806687575561746875827925574802157524075810205136131697678493094781777006493030410773710325146940837947966638219668476742003684220689745096545461236480980035222125999643808506207868090915472358577830590036822754752257487588126129056559461550068076880507289030896963288568100472814352739908541727869582772872783865480939454852451982065151630180759409458138305810491279074999191701913455845959989902401569953963514144282000546542366265608760180612089124948575577499431900950592230562505542230529377736626052532677759277589509964700908706686745290580978017096610518846514785464009454335619011125841051369224029617938294970745979636549025330415329517905653105798175032694904528831315750213283263202215895437257846988732113604280241485667227094240881858853479501063500109866328042140215207549341812428506817171757394504586339630308455703018403291586243797524453879621117534186136405255256675822707491529527827459597362772897605540551602080091864870112018163945593051682579098689159136979805044073808156098001541018639687956994700310825937257677773874981049541646917318597798846794805976108046899527590594882000884829197449841879184535345851364212038295713790233953927843545604715087970869995588581103770130031624440904939022179447214453235606494737006031200064957467384333648483497625913829479610702178819611729048038746882568136140038503733491444802093811947644360212423232453899909702709565592649277627497789282340955574928267264921985570978911812005508578554053674694809442906676947221084556337597668101242373782543928304894026137404143902724519103860350046257462566118040250480927317992684268002260557416615700106718553502841094532393685379594536996246732189104163396288868438107533797836370028342975450418472885564979714040292114831695911213898197734826890009946508658079677028644361934784638683099745927621620145738475283320194056383166056969854048972688823755797049128832166334362135592579103590585724348850035228456431861927753351173246992713954826598322595795091896081482676409275045748954008417041483800392390616693577003836464380156795374805757173380436871275022223998286124188605597424664010231146056148592023774551822847215590859566659873929084153496587936998579148562955928683418931373711200010647949691809888785444229910153187753616854923176834027371453894929034474282372351223633198357813706768065675345911770727816525691478761724123977232194051111001871794012649465881221567110140397478139415799670847766376613016571776750319364608530090898712770309448228912756561241982499896331403953709881002243413709970669647508083707820906426282376999978069166699444768230966780449164695796138629562674158105137288962863839678556601391540845473651107237158648234592715582855479838361743779696017741693790563544562011844)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3289422874163997619070943644471437918223762561817479139236231363579419,3763488851832684163550658055708,34536322565486464945694,658853794295781886709487523000013692653088,111947927073,278120001017890800162765644308060639101675031429263830112574787107,32765308862096431926821,2359265224246974222544325535381542559686125896464771989296506036702760,303472260372298475667934762,222456519457936985014423084,222464193483615634893590062,286547592640418585009409584,199944919295821995597878848638197238108450280515056837924725419427916222451250,2535582907033158461037272190516,1267796893830773849479407357494,17606389428134829904078548920487480,1685195793641022216650919574521852678180003356743900037056857404493370,680641836936118580722173575125834830695995,9817855000187427831535869195472445,10385792185696870026214208710004287,85080409377235487480055438725952228929,61151384498883296907039192653349932611,1203382021391119100291639982768276772769353,2535598632218290407786259172938,34805872744225563285568462200524383,10304424831359697510227923646303939,295005056259649692946288325,27666464563740175296339029747846854,2060145022143088970226807099158,2436544082131896858645331496728,10973219020360998240373470658198802275475705626,28558900509164714133658722028539744,1339513579948089040129841248959328083922790,2476788186256798244749055825352181783240914334904188555111,295010369642650810051088235,309521317301386068491063162,26946116418575456233689713717832081864671814310792718471734635435464740731,155538499742175933069696183466681716639,295005647204031172940550068,28272114521028471910318884321583715538948539720788673051316019346067050439,3387157493904302706545837002696,115805894239933005157383740824497229469295757287946957915700164461671546769355,13694574675261084792156859715525183618533404602462903164162842364586905551,21156252501288047846113907908803633190325498765478419933368616896598739956281935562917627230521881218674583213206905735761919]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 63751409520677989612195429604426510021238438081721271368009586536907311540836505652354530588362390206681544662870803952051211521330426645105804950282569014147814879059049410464630819170831603674066689791926053109505825747758709809262227686695737522003797365964509267031928716477773429315376279055439666174776932853283175056239897755803994869633649484169791487409432978065119268240192862255524431696183729349561650374945650713789180419890411297159335148331473663333504548096426093155633902963646748965069801396644613664122981379501651841878393675013259894870869390380808226883569897365153517293313964999268556659918238434710693787031110994439575515220369275292143901600735880463694494596797632007320215042675464819205552891377588986301587945265372667875370629017534142567572132359423836753391385377503062389721909707127756737319414969112945076848247544307388173672944558696992201947201055998444315104302572749298721855618959455649862979886234283480986293689057617842777028357099966840280110303729121224796737909438696031143503718399077978209369200654214361602274960390761067489741100909689907452995052164187493531594120787591352347404509526044475583769848275498642282279684519023595523754513325222191857351204755686978070852477869025861314008211388446641004186478035722421751168504241620051005842780509392649393854955842964463445597926914599585222944918573109631753217667007243304607740936238195168360945413271023184368985756568418775256582446567077458382339751797317756869994089888787661233120727230190671784327826300484556981930158720597558162621219660022922574079583491955616942464300751495665759367456360321338561376148696822117651466685012491884364913374456276595652727563416106307210442907953939882276169433655155809203604142743962957542695168416643404550006967678444292023802884610202468814901437693924116449167561689536301771277698207371618294180091919784924838079624104608515936281352700405365258010874519947708954299149930228189413809260715971112330966912731275673411507734362394980152217424269375754775435450238798044520934504729659187310099494389127037084451553262220793069086938491332032005776026196776656791858627365563306710079668617120331413918766302685152573432450484289697824190608147682012021117854951194121058357982152824159854118967387541799841723838127707888693902385355784822501850073349715229667242693378244008097840888386577455304093258487206733964742196718865966114043195593379558607009185789785155595410217598843748017474514362653068544246802755700375501352853338048916534747040683759043560026087459135373893824606119298575248315675449073024782217949172101783327493383212005793172068749864222119814828061710233877883918699433723690359332302505295003876502549084891754008719051975589622269291475220140520979974307985675846407404441898583211341065231302922446474524255157104604436025522028938186586735003302837670058504592539093838680412637004180187067700280069246867968677803235989601611000919170221500)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [20771604154251276929176833787711578,1344958095141238919487567035523473047605431,9946829341247988720058309941968798556655472940,107926913917761083283306749605507505262708408585401517356040213002489567093672106745286990,941271192896194415680020247187323277231023254561642377462726499351274602696692050,2139407028233919880201621885275,294999743326995349807452509,2476167837747515523350016709002,184316800366972398230300669858851899391745286673045401149198717380,573441372153934246203630898944781624662532998552867356184336995687302186078573792546990878037800162578896,1043083775738710936840104236540903121422111595786610717096170655662726992308310920142273270233,26946412971404566900868607078490128181396763059301369833364491210305458651,2476109802223597269421936038364,691536854528137747579557476380030308209120,2416637896301728237494746436069,8544950473310910807087634459648804696960937987740775339705353722346927623708246962042909852750335]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1112684632644653043209692793650307872293070572713467550748276447061938778025445245003613923120607945351199982501355632247039795244818402795158634059113644564850664387757804576618320431076377642034968723021527809490332981403368528439215040975579796038519557219318143700179314253543821521161880765323792270206763417825918649134313504923181168683019753638119007375464606315788244723475277133355704741726304114332639450933453986677969779484053136432952649191279729301153402071402149825205322050973759825895407678083339792005890610621778882937988920908749593882646369439808627332191254917698216062954106109962082746871358346050569450865604685468073334871918183164569089816832395784813717799677199307082989218315095093027614259617421624651098294255345594495195465197167803036352478700048517252042429179778698038436140151555939835474281336063528276711537612736294182730423953733387378210108240631862359035284724309125589037038735096072360599432937455697723854420516372843910761889442185241625400255580981520951117985430907842688296965238710672598872645268323204459571797986365735075732919726409344309843301428305894270559085364189085555443091539345460676936522425781188797658736234424508213892789943130876913409850479049938702001228270110470784416879244829996927050894220464293902964991892645607462583666071066195271985750134706978852937275770010701863793795005142614834644668121182279951099852159287564596512858527757228641022855871539673006025209095298975833473555686491029749566840459722503279965020926661012920627882574581738052674639996795951969062320990806257120822912343284225211344890028145103549071030420477386634339536939852242648033919825509683842663957346927055852529796640982918751085449429543944082301915211881677425586069066357215461508110217747372767724160551879132565143443936580925508536580310411404285607093377378093768285035033404872812531015346714375226789702628900449984774385217918608055000485844587856349852477156509779821966081338973939243021328111274679769756499101992962794109198179969375370454707840289129161938415299839404325797935766305950974758302124762097342624607577859682744777651580154460615573140520727449510174242094824730127525011904632746066533815355303323153921103449233929543101078149354903295031437148477317459651141688434641867569613529846142379668971983378433517741692893742621380576208923138269722312307773310868155234642419088535877500854446792310791160921565531480990989266212387128984713370477984786372606939991093628156760367006940306644108637156720593086143410821326561860803097617770584863836759691598604927230906228036799534721019625063730411514754900669479393235465423178924490031351243749497407037831311641306776073209612570999457515749498279922738957521369537375932269296680415044810225732742597172683512742827263956804064317708677001245422640837225377343624421055419258178880235687513)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [83086567383558109981278849196071113370,84416120086069619604328332739973501607,33832327020620519832999479015527082,691536854528137747579409506099670790492911,526610473656088093190980660565210885543367274682043096944727839476,33945450215193973838719,5709682305019911670406052591500976421052896134,22499609407820889844100278973374104282072440700037568991220654,3763492480381300654490599150511,730398603372555935425167557398372267391811851514434491,10142413177601617678746788172682178,2535528496811536139776366891978,70000167409639916440855476917209708671919287923776320029796132077103510271407110826495498812196803572,3451284598551543938413222078732126929666547135391027487382518336214015]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 8642801725715892956222080069419195814649521032600427052295352298435993848776428505910516301517328839117951524710091517430106940013081806194787665196788648545841263360352705870626346991296145258405288749448408532836784673948452696788571624177357261830023368030760277544284820165571955740467222986253905777549571120234681660164644527987589932323967938338351609424440913525737049680082480002101303401212008154889292617876933327220325585999917497016798665201650925090878054183429596747618479446578930150318933695784803855074842893166435392527797138311801592282414880385375985000037724720096426685778857109422237274682404697569607064526851572097610599748714520394484503091278389844438896705261279076725023257304632896539902414385160060725436510841211241674207113219494588093222048203243558538131386349201566609852154147487910818482455881229163089727136672773894848768042045877729257864816800313517087485341512744231520614621620157240733816561530596823990703861309953991461717798271106589905336840996502067137239021886855220491355550126064041099021837668363448214468602478807523032915538678670296165945703357325052699216713761512278400674000684270184796390438777468020919257648194272865700596662362702957670229588105797309538817963809602080243871589997866473359019673290178222491698236736275846543637500265583915370680294953595502194529878702994728431956288510346321311772613942653840828434505351668811382635374153128466646262919950424068060686407961275184010748231326063376801722212896408529048483284391171754989110597235842940640389586237887733917685079582922815288296195044033301214329063375999256513770226936804903297620901375791447683485211093231831890329212595043225218924561976422424976898149334555963088734898207074854474140971962919207154371281105364016642729928175712906770598937515313028135715063655945030173006651852190921032834612734603515305987847620024016036232479533469868995559355334035270356792657268248234518535135951635802670268832544969863389950532714135447871194823414347456775425727156813448189618206391572693184442094270856811696150201246562763143483041873868163404337942487017168125579547125641592051720672409607842091358091285529615646788098498288151310439709826168493585362686677288040937573333771095042607631415537897716223739447522934209804971698332501169827250485364713656897537221937046252108264736314614367871304352042663624436697936142801452380410167259404872381270139785644525083505165224998012896439372398523071736275249421102989213612945224779612897311201940484013687155038156599471121657554137736515060973661994569383124240939935463944478714395480711643039005867755642573326485209757638052417499302140394534912326872247180330760081185541960041824099558167205549205791384802703287892860682036166873908249753426689780792498728138900512892790608774463290658646019871852655312189264)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [406475182105260903342701465362283153119850798445195327607543321642,1617763014471175204059458111229494386239834086870725390630504985154612,1624356272192570948028753007796,1832367668261582994059498640652,1339496299578436233903888876517266375562613,696982702843496172789981111226475985130940,85080896402647935396644543494769071550,525619979146688,2476788195025986512809680597827846761598787078469297001921,4129879201086446822857483113922,19437474705776436502141885129411301911346411692392033166266969628936132037,226646436103957256489237184257876186567,70000367858086887472961063820484841280472398591825916321521102298448713551636482809617925227581691343,14136475161082350928971382191071383530812721937442173510311433468325025267,288967807390610255246841333,766339125169331773767558011090329578016713207610758651,1043086765081896169874598188721233264205794113972968100293918154088709623781344030857408173567]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1615062761478165646382412272788887064320391646377919801877585888934380842590184422003137436267614076928013748718383079691777784529768737790134268876324192839164147214090441774893141989939136579037485556965433012373999481621964619139995851080592442518621707720077064242457474685959113733828474291680766205902304774535017235286759262961875713103967784193731019678752382560430014363417268022501052267074693099918489218958518032797506851593990884907201457111940832528593623416102327575288096673404710016403852753629855814174661002343206668426343427466410398278563491492666950382364719731918074844440768518557322387079688947859568895001968086944690118761436110966946186786889594398938596020487909144840825667175176506620694199207398003493215276556929218567897869344963426492283897039544066526996641772310328012096613735443608290839171444342704971702936178613923269729865351406388229306806966447343708173323141205203592610373750940005336248014514816600475751283249185641567879900923615639993375442094216634747050334741581372033949909019189561588821674678252126758915089260599616265454289800816832570772271897781181458410311601707749475216658531638741693111450587577030457834542811894756725236098264514972368108583207214245728341091890184544375145354124201424710038235298563816478291659427623771088814281894129896166493795082856147220622702096027426808805976199966117987555571743576423630545815815542605106358197041850658162172371933343595984216766436479952567190820549497910555193857818564209357479376201718140521583149573458815690941684321107480702727022307826891529537380645923078673097194068651024819998263286993904810524912668141247037212239837081335343731272430339790032256079046262355189581298279221304259237119636175176222900919948729205437833806619517790564192256011763120742682668711084482984205881244194275256781762019489402445575645454121489641646523333359276057728049749570011188732995109524752514962617105637974610369775994295469806620275777480226747859114595690371221326208073331382671066466621006054535392151674081385172409617426484346825008711133964136244554572102847889851355206648317305022227130527716100432355165733946587145578326227114398536904245517584251272169451211855991442591254628535587445430683042746455530475283206419876733722599224773189473182981747606836579441650458990948256327272389110673392908459833999966156703626195015557192244438683849073821309065148882385671309712286246994592269969610517550490035613173866815982488870670571950165259814602445859681043247729233807406945552950088864426857959912039137963433374690249182966949845266766804968427335894842451477121334853190959667042037064797847108674216722964424224975451597309325268732104457892557253161759766142265276446905391545549942009613944553549969179725039057281130256045608464449220255236380831058443046019066915955777996087065645540153859668127760213628713)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [261155132878085723250513505,3763491271455138766296455206504,210644873185948163170283934822816588483499046538250044886472873669,28640030157249989430477396732696265,4129916686052077215054167693003,211704942135725297044463027939592656350969743175574556261249177685639408539346,941270288160069307598594578016768263123943989408398024673478560181347623197103841,23123214749892438353622262155466473,210649694220844106375689659609637055983998418121808976655161906943,22717170371062338806867943756519253,309521022099574049157306199,210644873284111686135591925054692270324166116823328498501967828861,210648890751821976880551888628590885402697157020312085258744256392,421274880159725076892879043212762548557764554749029867711097100263,559497262974706384433896454547579990976314367462250576232380258285,38874100179812062277391562558363822988558121950457774508557033226151188479]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2504163703119552967301243238861867968112826776108651056955127352882316875486375212242438092594113128474514763693860031280516527804915562797035389295109577092019676826611622111591271554847278878456226544668830415395185193878179674485848639753768149133389949306124306475969949737201251106164883339658999592765777603948933201271024937739197699844567277229384439835962621127339231018525686446232971971250811488443386910922603942805219325855917836688050725581148881619104725130691361458042917186709267427464607890638269691012873716913665483443709176179315791113524546110661284141308657672143943228674543799500529964545434551091930024622880255054204815541270991086489674546779275837868881736455569312088874612729901177798994625604749158039214367875304088973687556130121676675687167079791282865873098432030838349894140345163618140550154950935289394244399032217458135743423364924549951669795597278588936979935089868496284844628573813867182499820713051103343541732080607455884290394091862085630117416252337956141493300038208995982056145170741791556246164660201158375994163111195787162284543921886341051830162197608763575569575242379639680061867554674911223081272083221104021229728255498661621715114844323445958503282138630600830621653082930592450550162220136699192668469598072359349957008302521243511090693871099808697965730845294828930291040807356624026615900713878338678467448995189392375713754198251839371615091700918994116566057710762404141861939683927274657296344284748106156317527861644073600328477525989441486322434972190446703261839830171573086592586949382000111426317697560908558491939697667704078688811984822121953155483811871402749336737913001051733037436603815482461083405583064233839515036164634238647198119480297073469906331515176066128774632902407628226601090910606647663914582307604881540406094053105207449126321950158437940552393314714671178948243676790453743708284462095105409436222698912041434290165679625814405183501887227173517622307979267376319775601374633079660524236307808287983669601248682604308184393967625092952236920674023657412819539480591296956030151289114884951339295715310765506756123275489313142086572593607538932588408920248945130841711265623169202735416543046613139813197810580427707952614836382205602555394743648865194771902584616384651869324899262014900079443578850159326841065282713417212479385760656322814169377709446129204741792508568642130665543830880100517700937843818549018306064127746462852626690367204450887684857584277496428577267975785491072784044653005660953641060934210781218363838019787788037218034901155808974094868212159664949736934104983240384143785366973640972672608016641962916477052654756109992736519095361106697922525726120810254037359131124506069772470868402252100323555059213738115007678770437519788072209684283365305350180129712361845255134262995142879434709354956268847849873575776032)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535569610030743232707168851989,220742916984809592954586505952222040948627956138691033521508066130094522259577,302342307892675566985968679153412832088994481093105917,696981372074324498775601407787229225441537,426769706041932910147033346,207353864169469282820470238414654806461503588791915517037055990086,25110883741717293636573130197458845817638756023543313952299454,227305209928726561501764032,93547077964642003823870119361052698744842958035400,36962051818127346918695100628474920011240003102691411112647118,421286932759042329911892554871219041169614102978109672082014362065,127326162886472196872726326652612657380722467620541611032960034069484225623949204794005973,231608143872387501269294633325454596271800772084487583683630084305527782136282,22499609419796434438817441797404456588540176158646275594934779,11419342818012744638082637860676606301102823935]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 922907642306503098476458882408379841023128604415463316367544253555344585413968166128712485324770503834174278323967007886411420773479186086919931361566964955532893090203501247102252734088407996252482313119424009416246163647311142040661500022321526918425248291973893158191111788224634967102093423196988257536159044876308697604447667811489413178393703624066743464643279691608087821719101199070174294386009548962420640478858227197922851726090966060890435995598179091398415326093157740157693673644896516083950377321467706979156424885276645206094412023309051573281274087284795826982971960252510020231262455314269677849546004484201484907196073944042089554147022616492927028008039013429601010229770013843640742371616084458202329293218015444147059943884675305487175802357803721826646590317776535172724619052608446348794227104899967136498480575362283903728045364716745286039417485048934516493146927026329098119387650350314036005184294498752780062473781364170935643609483915231304699760237282630188854878623060093423437485997789067808208895033749892591348122090355991323998036597006569712645543557400951749911651706207681869277495020971526095617813936581176677994141973429188422502403336854913406507718349349871924326894497586354996190872430607163116481863479428254648094109173577810717934724366432268262552072602100477892308235653327918172812578932112868869073427196001725724901634954328476310172722328212939424773066950221801121308582829710374991014881413258181418886945306605436981212580645467207215321177998798763969358906234173244541897033141991427776118037017222773677552410921023965666864102037753380834626811821603616489183668396742937527888694940061172861738096565997834799894945091784955632106525782606640116328317943053388696629753737928820023696227744955358357615144833269288116835404015220372263048171617149821985010034299729055118010877596463790565744318454564849605027274847600425124445125119300504228255258490909434908848223854948347871271028267196314333118910829468060922772951076431210515342300023712825045105866992219266555321991142337482057685851471612239962508500691642384673441928629609227362792472072557374858542769797281851607396467138831440653294071166075300874972016673670578329654072174301348324385049421597569858776505527366506530424183226127454985892802908815837214103933978157102911294406260235948861755907209739179032102960101395407014863791568793313659867348863837426014484991431090438302943468462054385391535618717106279024807690553426604044131062457382844901519022122042988489562115557341228253291913995645089449947529624810724139738345901320878473388309041636045369122395254329841287414163963084423156102135707466484890590434261401262647803227611737080723390025752568092217532232329804341247867103123921586683324499404532824942212964791722970087105933612939784384867850850572510702216104908591078625)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2476800170570581229972504628180153229334245687175900715602,696982703330798934589404045295049543506515,2139382853850444941245515848323,28558900518836120690606541751966374,144231055348126614515351614927445711533,10142403245063246333712832389962463,51425082709711728666162814947209541839681077763836214373669747,295005056475738919154768827,10304702164988674459927425531796413,2480578399218404409332257670351265948968681128204486182378829865442271,2480522452063455488326824401399058999051511715185054640663476012735480,227305210361142496621648889,11414543424370285523855512590313263511151690092747350693302781729223761130062266915839]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 37286906620156315252187129317653082498717967113042293854598613002498202816322016548228894868786051527242168564104333846263657165968774919913344095810754777401849473560090650736775007792485915596520875138047618488142202276895022257119691899447503560887436201009399213143516188764525054155631827851349564818156230085888258523731846072380318798993457078588825790702981567869996046905435853493175644019237623242710285543869243477691105548759761443808546783641849073265678323456315633135772349384290988652564516479824030665556513521608657180751660911482571269315226575713651396249405347669011648401913666108381128432874521774819142603814284534301356364962765238541531836582243507907055111413154142888092023707303849266372351916379823887431561828353800026666903786914549927624089149948826655256301103810684188401675271921738342934970020095246354594552547606161059820430444430681381233178253622449205955831857863973236540084376211425433377011964947789958371626626945011761785511564167945132942741346426456115657971697061172403303902067040096619833246971656903925953039741187388897812415180545573010554743600366024013048722865702618048593839006189011921348317884049437456784948123849056475960435209020487152605050430489245776529432329036810605450534590560335726308531676089923799373982198069430598519274459318122659621024249982083000033707337519887688840151589754731987032471519471011196795465179002738900436321747087775988425783468639545622120553696213925389411260095845141651650317779627241182117136180471084274257378892408040547735418430175974262590208028525124950649256586851070996072540137924989156232369220546756912759841159965145598259826552029378805492259836854794937673337424805312173583645181108318526877100633544996699591911938360382582701160484325883473529827345631526280960542319247802507895435636428331142752146398479668437928318777429945607461801832780225258291563079744276517922343413152713627222244171378592039374655163829761480432369058099181821905850763916229518895074781520357111789802298700053130064053868347971425161769375113604116881257916316180709865073008059823908865213308341969212279898686445264995095975065192031042138928814384828053160879217221565899391962630844902189705535708362062473955453766470700185117196175275877101006894735288033438731639304663824266041092994203042045392378347049568367217062795061049136021783201728184505025443396486968145622647359136387167846834953868585616968740251352456935046565068623406994059300070814848458374480375808198558249138664054467340778902071820549829949523103739509694128771272922345654778618987575230214136635432245376501899443470472997750742700334503003900154284158437875083596423230999672048807046405736977841391530343461846337745790474451964899175335889108860376087576144742430134739051891530920071265734034725535743194272086370855670867740500)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [197480836727378514833044181362357784443637159613181403780660747342,3065293424039848820027992292338558970581962786843644025984,36012007784290412420322,1176154114070726064132913324680281995107680,3370394861416102568973551713195899715126570474123321822307326743698787,3451182565215949189023450902900075529919981344963843418455544259304864,2967213709424431933093058082600939182830363483023893487047,13694682515047954261971570757369974442317641756742155495361998435358498280,3089813352693703041761725844772963917519862612798581661178,1897358344797825923093388545073505606295054240147062158275772907704778670882971135]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 783158413767210447744574492258473734031945847074923763849311469638398102198372655793570751325345637301269463720962738438345066545613135580360221071777857167129655952156121431989685699075798976692874058525255068429738738413915341932719701644500899647913007176568059129469664331428701944911022077439102362188657870979340140625338037533665358396501195572442615077191764957249577857696806873339937455636755992729795370225614336832452975633498856048463507834377101491327878910896334923169846781300597406896248440923853876177572075755393125791018193599000300481085669612797295596317700967911728812725784994646385663164096446078181002046320469776657992328239592208509745455932193117294099500728821703661070438561557604402225351318800653488021414522770167635791874137714875698942886175302532814368879399838267976815290585064072180910218700547747655944285293166336362041971812339442909821364285348624319316770042427095766535128711678543240930454461046409751239222899437057574198288077164556618577426179171841082862334083336849514270679037972492291387370027519350070929271385770151695758799826817214506258695309825978117928660171810394025341111296257685992997312330347152972316092605940389630923848034531695691552293348156842549853772371348260332945136310879859589588707018437740370009236301609234281389452978942276251012687003722139436616198082553104986827188658205790464724272465999209708912377830964932999981888067853092529341404646496114773887888265518967848960141139182342856131522408776951126755490139128076482275714172336950513650315803844264383804703778334378366777183514406860946262913696260635876127086665591041872617326823633659636785960249136678556313833061643391417461149913594312013209357843791194830307440564847580010491098875578235004109718214902795919042126279254111874277289229642432449097395801502088949317791043393320669342966466289768172958169842949038677900985767646478856980104642223196807646081073131781439845288157871477070613733597491881069417928902559350659908480102040538409300660926866359257643046314772920046367566295678147130673393075796342702795185643345142058986677497438451912108991016234607882995266223714593858680639236357574534309742665995623609924245539022860105751001688276047638341132413700944400704262428794048090900568271858465129678841587178526238350568034206764792919493409842511137348670954651428987346302039115514863103802120929419947364205322353251239481690624520054017672516152018078586643841984221832131818718779928396940829457359212235916280135313307337241791457299928916407471909117893810864618412734964955823763367723891171338614678618729106045947508876923606094702948851780916961486719702533869998367781599884596744557687102676450008226312059283340495061121745208462145659745724691837881366081080705537037816746433940638203196766468368906187927409593020200272360)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [302342308071103311298238037940603344484542476439674440,295010368435477202705604186,302797145961821499555905161547645006107001205662011281233917927027,13805123936569936857902405209721379771428600016122362160539000874484522633,2297877871588480788506247716524,261158969836807070031830703,2297877869817215028660267409072,1208826540965893476169986700489417403686578,2480520805754938719478351235333495174458140472218815518289773168320329,162180744805114668380779995450946641741,2436534405707068896059181260644,295012731402225464567684966,5709518950208928896693862191479610937509830506,19797771156017879625717491373465454,2416724952244666249195367849843,89161457982700992042790220360533944519643057905524,2480514219719143632674738253496618243979672130795018751427581909032932,18600150104160302142755070527573319864303673321,253896265442083553451728874,196324096657625551778661556980140918553557399427683957374353023764584685002751]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 10391152109879615382620475965821923247870034975430427455384166228611651229150241214931873967997974883106445271692216911567322003666990572358955186871919949914230025315730998472750868990849901761596367714240431368400612267480519817297844747340136117794935756206015386908243284261111924965911251135647278557437846484236694435677004535345701994244638809483225867774924052950662335865651402452599916395337604916740417460082750110975055003042931412783810970494936695220446875586503963944056820575472600779678219503163996866540254600489435905634063513760619429257194829118086203929594364944691114909927782175313042025693590988113580059030378297437509975687070117126378894118157078778424173998080456493657605356372241756967094868235056805569582697051150950703339575020768149243680859306379049699129100022988090677213113477508649925747864658943259436046146238535805695132742326206559251866039068167739793536302476127479855883764664896545690766020600194959089657548065539306529645222154075568366610771511875147036823872586758167998151246221094528807660501845539475728181737930747809715939306893582932925869793696194072396061798732160734033735377456757585939239413982141087066981898093581001121522891314686580447404672183015040012870874180621949040242324174948202642704103939779780865664373976250694995288727889707966246333890205801323011812332950527511480315635504616460773231214382902794750990949784243007327861990179191941666310269261202694500749039235150812015155529167821220833984589959935394069113392715559546042256517970509072446672956140874661271910303946577606742362893150188722854614407933014542571225179306277878883146820256568059303280615158532474031369010610004858169070070854402275679551845512968530029597105828107179052406413291314837179535241343052769995763127135734240505844681475412467057568917360135389561929707485433515013659299509541516127425927232052622217713648238655237996941025352636503591563182468746385395162462194691633912271686531936571773695706341370767916044962216801014290145385178067009973620331035673324685718782000603976729633763715478113280316439684810319123904295919770193602388511300695094830588796009921858254666697211426462063205864141751977540038242312122809563702214961074588227297792295259428955044735098061495975877087354395393368750829203191433267339203502144428577673642541514994878839688372533551671236659475082206050578282010064609045683653765117057624157979791297318504334414042001016694696588560926780104093004448374851260476044573052561206188083495625265914232794800567575298791684313132145960947438466708889852752274852560595838271895403076027174531766860183955054734522176267481777767455092259793954886993521357679464912064564334437827597162538237180752267935952157227023031226906450226251354169074435976697571297220278246260097888426967982167262778709215332004486097993275422057169929294713848)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [664560880647328664751409592097961353279272134013378568,6277754317795894018606107528745059254390559808418248417289,5345955096275116910142360772721727248643017370496037576714,44394753354860470727050580413744421198578567339250168347254796,148219307381624932238080345750983696478,2198847497065253061516075753638,27156273680172707111083,2925353339727227280974346207743467180572557596832595816349454744051891,2139382852078620761446905831611,696981371668587136329390731617318590046447,22728766788543378645301,12811002848354075173199888794387349732335730609344104874490650194155561314,4512029081013940501827450789753415772705442727652107903399,12008543421196725100011542805438960,8985792304809892920751141857400797381527300947136119750885875693772370048231500308991]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1281584504602527637536631977461816133844467632484946604157170101188760250959602516016248429315151850278379109769239850900396853910177326668283472696826470924894804084862621835175306513935899380793541974691137688160557046146347909043820780770142359950310338077300582402376118452192519518507276254098124538317581613501757612707397832895855253168048328975806244175037658698436317782909266866636076729237059570983523747332005201955194493275277142716040387878451197690975102571552169699226559989386962985128444385833007585881110795881666871228580682642847860311541290348317231080621542220182283232240582685267686023989813891838263845580873077667286265919071274583886714767550619645525007643728019004480334780304631518632998140699847332014667095172592878942947650937179291407008975612708301314191879992479414948802933400707030846698300792349090075057737995675138659416663115060950943684885959500481439432439875682521623819952755900599116619306245432993760646425422905888550323254116546758454960307131021627861281591831222797220561401013456683962725149102552718849040961233827084354530194037344256367171882935172631724069202052777577149983294170707006335073476353830371692503222329663979766278875944836224012750992682931007195212212702338933641964790366989787985272179973948579695075403283937296012101532953323560829959710141811986372076139416990529513732282522491406012530312176970941489107307902295920615998434143130620418806947702524834975781102098900415010233070123081482064791226725639569550976787983324867965548147542946375691894831224948124795392596117422322743712127759914514014438750726185809346918475982205896988427806093544971584933134433920205681408855344692664193300675092473714439429064757246919644333078364381022460107470129886559681591997867107774263749129607330938689707973321517496939178315437044889022823207635552374907577059001667734043481848063558148541681734750535252610455004657564637294222095879066168662349093638198855598078334782938188848243879178108703267282314675784539140295866516412677884715135931986495296041747732781635784030738047112436317120767364359393341079697547000135110683906599032035277752193857419674481368841048352771398838765708320582132346969571370974090746221718791520602108937259960730602216099083738056488130621646822234217375302201997092355502931506808964158762251301276422852193323149697232120662605269305917217767479930086380141544134585468284501191536131142997345478239938801349050426217383738786769699233992159025385045187652029233328341642888441158282788436635449410907472871225957807025811163734994143594949606914025630100593708534171373524200247775172940427748205093396867557300833117415360766311005932814622078956011599797000034178407801791565567136169037716938107676596103599342588427897571146322308990854533188958762423800894951561487324150923488091404334432722070315859965709616465173831152323037288066271765506260881)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [178940502578043981342204489,18823541949264540235793133170352826,148226447592084869775325148184008680161,294996200885657632695411426,17039175239502735727575826860630816,2047261683371768066057412767484263346758497,210648890751821976880551888628590885402697157167940083242972373942,1725635713039023810107279531459100242227095723073455039977846150161390,1921997894937032172686444480468772020052979,526598020303024008928408020095087951301592986698704362977002251263]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 30461267395346976161880595168868189513983432642477659750849943341609853745099883870660123844933329164544206622366952753459270838046516749931125564670799226384184818387356821172191674287221682953344494807590293226786886035043820424322171912833981858971533300240938083577547621146527488714003426521012223257268526789400060233085426538104436431364380095633893708186093890850683149127241766473391178575261504896979861814223562931223871923906652338737593853630907826970922933997086950030215321914274802159224914336933123958817370680427572340284560851022386451558052209525835037560481542855082881343587662437861319703065377177652840707809639508455316196535042678511238316056190570331222931252645523653940905051026434220319247343174858479765360993655148844372570728559598471098360813612085173427500689818019567067883154441266626392216372654404019008722076039698717644968057824926349286480466868784059181142842450019143908839004680203439363528515931306811649340660851572198750932535126853959239864254758308428044281488737039951230790690331231871885976157321024179970599655155160245542873495147683719206586125031864795588589740975805121725151046935603244242456054278854799176979505326663830822216195069654773934253925818972298694822375474032121254703422292151571410499613773406293429811243842331582332947001884836946885190355474935897251834349679183276966902780815478817159420370005589774173919014143720215263657983814948251869141345953217094775793312382663081778770664979575507490957257488498144782153587730457885920595954515326230875633473209219824615523664467103434162641872379576786785069855945939858223938596956449620071236031426698162161316582773743731578988451442283842244452658878922425189503556770809162289533191083865667610142655460905319721429726683416439408066300123827560440418064879997016108008279950352661762622620930357814259783109471381903225484135117622339291591603086769085186259982819605360975197039653887733520358209346557805900336197381504565521985041780309937041174943553137542142939662093719836006431115118189259864517650951696990219795063657047919287091810918835058980566329444725927822588689924520900664439530960536476529477791706600014400850470202224005243636375881554052831156835917458115451987459531103991522568170730534768794113049583844227315895758819175136094407138610451939160694331498915553514344116454213539217509425613514348844204447835963677070734015852730255717059418945264724728037869759956617347011674029544474283985951885296148122072615662416201295051726663083992185318101317196399702993678633537896197428649496770207654330521819743495579109062951098691254994546691010873272006307808467745821705748508866551927095272598465061074689306921702535597783833212244789752215866432716147508367097476723925229059240490445711889454757754703887094641056200844214030924065)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [696982703574168036743981461126198185714723,2967213709424253505350739898684175403682399806378119423193,200850759363387367989269373733373297283136889365095639240480235450727378871526,220742585714432009446361965136042574835802137342854588595913999450011773330759,3065353290436541419537171196123523903369352996310787450256,3089873219090395641270904748557928850307252822265725085171,199126341382863253706892078052298736873802153244261367116871394815]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 48334898877985255577596694229687666541866267665867075014459784024951130063217867067596090485143633680685995412797052618422779897417745383451941117930121241633799320497418321856851391678717562427805611836512081542885246099837424948691832644670022748157229912291037357939317154353695912602710336626015835202534269297787162856873175275518661956286502290654988927239762721716564476066678527999560700726589947577045903075186570710930912791574486764271260667667043470746196433311408672151034406391486410267367875414344885089887614544825195136900343782583377714114770209046853459022529846531365529794168826081773641202694381948519823473320531432783754566397352700110180584237270566698121563998839007079918328340219023288751290639673233555227931934488133437668779123171687649457746708698334900377673606178157350248979797485864685095995433635616558149526558898550440015777759174124166312835268108895178465637911925130897385489078015760984567717838956320830262375167757534617089508824649676196147142671547599924373898631172950350778824771563272355566705953028396093620258743698853661018373262758937369615107691211575861558990015521608000339478731451151151524050270016237496150426665522083540857592180513985253420750510706296994652462743684466236873791034435324375144014392677414530072708653947555861371724989961676298881290227836609129376500770466167283437048804766049091495835251570353321073546632701210595230067817862224421168451041754822773619929048335167255209653518130583121523018525305394443213950757579723725910641984763140660782895891404443071638323604531505751584838676250943720952798048330517097323011212888293531236172701949693675477023522150754670843283593793292647466343189929030983809039612460647656408031983914193956934031939489567971032538309501575608133580457715978850114418637298725297927043116772442724249837170504667887990255319022547864415144892631494629575306901077534334093683789571045001986320707063691940538081688423966709654436424652225206994621688148257098084990153782420999162192176515610883059693346648106698664092415603463993057387392245955619338398071887311375238261714847003879349562323610446430575320599414451558489125758289544944928797921409791791083857040799037813468788799526366356905884167477529625862374053742046463784371646314703648012595118857644580521994755113643976300055270219816721695077760455872379105998775287466279291105949636129904294813727336423871976752775413560211490928428891628220357838656613487036758697923808734551034732807815602612548363070495320322007595960225014856257461043777179660257515254047606408165448925208818867088300772246577079621931603563005339777005898059044102531777299392674756027896630203229354925833574438015866836452415463994372856052098118360907198066996952638752665810323963776075915738438652020082592404408006272246517845721286260512)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2198842661361938574202359801364,170160494612280095907264490448736151061,362208704763702820477141822905536131874751943583098467,5709682301695705549059457107399424256219178704,84415389364680806049904431244868478717,625316843180733480821166418654615943766392668298252744372605314856,170161143768246595071960188640453224236,2139382849865011472601759639344,421269456621226069031367050814555916653125079046854282648937195345,20771604043019327310904456863999835,6277832150430876233182316403744021508095803793814592317286,304443856311169153309053144468523929224114002823610769953373185929,2476800170570982643386078179396700872263153357683008366510,28272842316162787453454498893217952391778641221631266711900719683211782105,20289946997312739755869687351405686375926169858273977573992414,28272842355655901263535787262168809878456570690913930890910595960040482797,28270914671747759804475382146560729486706650391402942141743089046333581307,127329562972084907573595965120485347426875747696527013564479437305160633045359675960616959]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 86990684539046330452775610883358621115246284585967414591094270603809231273660571276467848179260796821812985871316730725094216119940534390097153361444082078559673686799257798811320108704762707284636864860021828196648329639239676846880866083038627150199437100200218646452300681972501296292286681982032676833373282989514677005229206775705440978119043996625383674987865326746453618491418105517965525837679904462421754534929688275907291644039269711933350762119647573035385466989204849758932294695983036619390983380917910099076781698440778070776121045043804903799068798992633726021874686534796477166953672494586552080819938108244628511956960410368400925676387167812349313859280074324280826542000025659683546225967267067081812858020479981179978802338326499177904978761603506487864450671452650035006953894417978809066760731990848582568445326757159302929361979826395404758929331172816469354094018833346494524006936883640345062348060696617176943238339621106294014366988558493531596679264935860797060101715509500082308000763200329510156218608974013119947398294883896739887122808516820048064951110592188966787307815605887868127046636039150956379529022824384495327014748772791342863028339084304795779378204652173697597799922880326077416105807239508121551479878577832116499452042168093697561082627257618924350805291156363408713261887122243511011145693068034911178808251379192950821955704495030127379224643084099714499048883981362209328101916681899630091059847832670274666511280354022843801402014068830763264471119667402585257607086064405413015518106634187483283910442702606173898354953154342275750451681186704117776029281027101495937298514049295195479903537930207741349926497912792664570315741852434604992074781683691898479355331636211585326205688024419197494428294618412085919749197240356934656561155826269650174261397305670239936753475592705868033426263246841264714933059238687734952295579037688399787967605610107749875667769215296157811802962425361238221861011172075933304253894146567064738618504686204553188367187749829649011513049175742611350816049592194031654062292473388397365758872537413369106122838295200854112304713588295246786244440761127406885135913266166580859241518539194764904286508523291336250560489002497942191992838420527894023636921340068265790839182791975131344616143939547387315476475430127046512771326221242362935441728190277892028938111509724754758774315910634684029660356783025044210309956263515978730299965902164903702682355370937019896452788027386839417389683143587002347212957529008612408753084329145210378419503827993358259632597259464916780609058455871522811625337523120512895893273756803797835859041518464807880217137745109320244938641926925089013397726318415738684597667455029811595040331465128552972842112818192266412460682574602740925812767856489053073459956428122055369823274716155949210014273255082213728513340695324599746812412741574136089899294603482)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [302343770821582373318871137551436284035870376707123478,383166273804451405027224727446235853621009623535970626,28272842316161983861823742643619809014552239968559772108253628408747420054,304443453988152861010327851114036745649733829558907008161371548060,28272842355655901165441101754729923839479741507710213894199446595285969337,3367308141019678125708656175546,28272842334264341920265423206715324466234184942934647640962908371754052086,61675367160659157383718524453193846799898810296226832529186065595797684561259279235312127]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 997831497395453866826502072779825488191997743366275416919784157140641412964685754692274175434391015955649436060953808428275783089399150695128314625145724581915086647097332640339546447584364209214342480517068263305984532422535154142385017929199646964502853801661416540672979881186726518852410607677768653640666348398831381255102379380543296534100940399233718913683329627701446561124424492161801765496086989107534374665192068899446056292280333113098376320653642665677784446337056322614210599798229740673063116368870787522970061520054620055426741168640994819911101333692007886070114065244349171499380957070256197399746632170708323179842534402573059339692489171585870600934448277216820492940975440192966490803008961983863739591102467259026685872440664123314624562617753111916193572212654132105123920803069086428593780300100008465487850211803989271128746882323902613215236790963920432136067283921425726378204819740537144384955058229917929058801857139292912176094549296004774428260822745991512475474470059711560394862932359397855721231090497093399600886275397174871996305999218080450226457899396342631717879866760998841773921691338152641679436140654173619380075185260802755332579938424042115373980765469042037184380258042316965207028074852211647763217586311683410302846222083496719527425575450093771637352311921647804208777711602860598831482254346156214545173146171933414992086749570351251744861720217078229006360631131367398468636166031763848727966611220478468114888930549120101258284420296093955194993153391959592158941330440753850555200018074445665772089423834780667506999141953091157787891021986458299079290324570646406162536900273280086796447246666421260416173542689990064420307699406055818429518386790098939357212687357374966865407136421411341232382004142652524665447482022924274243837008207758880294767683277528552096239660076068342310191746292345057312838202024618699745158693090755675444390791430035697721429957321609477055527801810469150095047521632783685986136049853146172895169211427432919529160753256345935489441842652878602923248186971521229670213353189489007389211307347209129075799877226971241117899436846546813525425403589464389148102103572513829846841633060354769972517970818104956233389442687309758669781555437037925345843512708502523589266570202037746692405558396763020916933409686924229436407116179348326748369167137395232092660718030875170368605258717948301368195072607719943224762692735125885533286473174147753878752389640791779801677547235310085335608677758749929693584693345990004917667053245602358454232365764140200772461266253210941659027723900681206261042975721952717552223883595365800677098366592007071361668384206597460367549875848159650932603417034729250554603238408747635023178443211676584237075054100868201183347464810029162352703858833621622456)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [363700300766253575090464446130081025056073687770441305911242156557,13738620298053406123488049383899975463304063507,2359219148713592706141003646539644146177522968398613427922285468477979,302798150298087181494835716310478709444605387423668780150123031251,2476788196122112740807857786480610386283627341195474529133,3451175966523677898270251786275292776566410016385143523370505874074489,461828406732355221535452031,4288379048182891887777912220546,23854915936447539755274266965936675786635214934741500773162167832355957695,3065293424040785451326330578510503470749414018026895207420,5149560463522242501404345653893870939488988544708831773548742546189310,55177396491549264746746134519054163572530317388799]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2559465279115001053935530247267575542759113710006789606828049390746054642267187850383822849678493992649432654179651669312136957403156318274684083113171437825386364448861889317619695500943531247515138655195708501093479572872040963775161714692412721196521482782962596214311808691676982940328371480486172293557763746874548474224679640379944624409610395639314997478995126883496041542507165102086007580944744676342541197840301677297938091644123061180223452512588648710962397065154160214207837547133853633032970041496582438054269089635207425169916350547525621497622435902386737452170712023994064063564412859571549687240464824342378449584851910705783269460744610061742365956806420559419874863160023252735514045444325006429671252564880773912269246598590191120155982571361570860824131639771964053950782695563038376207339145529381198991336576481632682648636028086187549519898140386196139304803650649584964846787565503676203053144160227584057958768997228880652426265194303199047876108601473086880555596758247892573958135214447280356952231605303901353057504117760600379919320859059011610536060962498087895442602303138046941932596368551965931295827114318864394975260249282119220401639664691320296234705871299084864996355463104667453003518993125650245904940897937970454230326058190329824609645088580414680334435416466840632979154594164390569699547427846571692231229339382297193155346084573374737294444567672998817061960257927709691864455123959812697803971514526303201402918535421694251056180752004477836364010333722332677474242086731252906527101130510354325754627095912216446918180984086953887954737108919892835356017795512857957859400632203066089990066061002046153509485208594192972693184470267363179856826363360481266966043956986280374593435822179563388590825909742064012481428383503888531478135609136382457563866720037720474807384055306401449280371290890430960829665500608861938853074175153194272597301444485169105116103482616008617732165913626396163951754395999756172493203085026155380823587735667119276535278461341133890008990250421194904840808063827928530624794035169007502208004356077209246465648988147027385934895647294765355596179791232607158538273800128164943435037509668713421082413774962789024537828595073288434089647537269470533577966911517742293669218496661797687167848702956652928817015687601015510318921481525981051381094017663756811669101219632662148349925577597249984402362499240183440186647004401820853633484669406453308631486505900320261653526590509304443363828642401367720314050171989064918049484218533456399132921907896640288446019508543708892391239296446746059182246699067962839094859839330346307939798072999635365824292748896075600338359018172139853087810599035156237672028294672934350258172802220938152539573617882232797386604808933616336322391254734744340799517737264049536650541975194807119938810227497458742982893684989176771840609057242715105241)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [374181326176717577183066409055147922371773342975159487,733359968567160278360803993543501637282415324736941249,2476788196122112740810516485920526255436883118090959088955,25512912506891664043960129752009163143326088179404105018928594,1043086765628434851883220524827839120875474333445351052799274779363558308911224483830867717602,22700476663353629003952359619345740444465196028790211791449599]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 890131267975760048838520953310771884635150078723505369775689192000975543930388346277722005826166486759242717684972220560695206626653679827998517295456379579229242260486134221854701073059137537590782734998224060013184234447977644341832703491626686809996357793932579415076278076666265337634144747616403189192990851521525330425335781389033662187407754518361057087972581976078177663227574752141121744694415169226552297536271264942438734649727309709820184476931912766725713352886394908750356499891578247520892865436064277270659668403238390210051404945006339806381450797652916497921521792713597912017748032916396778717583345391226564614111228176098834669896452535112651173635441703333246322761750142142344842130790783327788171675661188177866278876039812046466226990140576713333883193734316654375876492863968650986010907645263848644198490030530213411822904419659649436316875128354315761241633683311852204020393854874257080777547545702710570165872399632511864885840343701002133565106112993533821236904129412908216864217076804154753208924910369737886018095783872672106277792667271913164050790330004100063276967132497260789620917720752191734394552095754254940302042803370720590376023066969523563318557667362049695397574308404141448296327032950470383131972791278290231956972006628558726452372543150362797238841372016076211741280849904669817508387339213406099446265116444654911197410393860671867082038577287648166055597728845073452907570438045162585114372377958267078793666618915908429049479477887480153588326861221386311492358436633303192132211799487836727646785113296484594695663142645075281925776947936505239195162417580131456090867928900240197117579741915500701591247998491681883059791898789490174163664574941625711887100419745398325853984145788615275082226831739873583901630366210737330026422147661373658264060494280753490335709282269888226676800196546924596189140004902594623671522499558622409318549276450754840248987925103273962326023226754172791138113685628749676009337435797491407281225320693813795848846423932494881284013861790738067850235749769827216493356953293452675130057572784577875973076851055174940625395474363456471352377615900094147124669070610847528502004621465238002859798002672354748540185275241376145520737726980802287705616092802784052760069633158744944503723510357870066234798610812804088244666917090819379024484131810370916809313485973458091449918667158147414499285153028075489673384934567632716152708553913358488360091039305444172585912798209226526944225750827770007782264325728966436955254914599584644637049517365819186755492211977291138976527680193754247594108841538345016872890725220958064042599218981907128466350371704464257650217359694072176927433277336152863772806074646940510694543890605627986023672876463975350736570293)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [36907020006430122923091879779469339854611973303993]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 186 s47 28160 (Replay.Compact.unpack 186 28160 817408688778711993326449106117173157359734368070596571831244173440499540273787509282560764566661489157747691251836105079779730423296645204947663465599398601591323601440786123113047548477109394423171443619983102259998584414842311850993089021183643564214733415986675837101953906313431215780063797920171709216207065498959819161224052589393878024799674266665258681405702632698018280894725039012610561383587148066464986884025626754394715933545730952629562518997135065200618182546737270363676475464137119133913888631173613649378872017177937256829321515303718401512564921874373449266609463374674223269864712738119805884595053863404021729241226829622509613485003504276001565241310183358982078405629908060769851021434024611659360881657087997763621687625875846990460554828069378874083987849337278280498673424519095382301864922981798144706330288379765476902763708378822973669407805574484508243093474569820283811081197057678433847896959342578706282899549378093744515320060734990114480401764066052599301995468493195338100897104231737082496179031691081609)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2540252960614825937614756384768 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28345
  rw [show get s48 28345 = 2540252960614825937614756384768 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (2540252960614825937614756384768 : Nat).testBit i → i=12 ∨ i=19 ∨ i=26 ∨ i=29 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=92 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2540252960614825937614756384768 : Nat) < 2^k := lt_of_lt_of_le (show (2540252960614825937614756384768 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2540252960614825937614756384768 : Nat).testBit i.val → i.val=12 ∨ i.val=19 ∨ i.val=26 ∨ i.val=29 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=92 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
