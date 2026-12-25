import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,107763146592284,230908448903197,230912744001566,389272487235615,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,420062570450999,28725121080,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,204529834561602,239714206650435,239718501879876,459650896138309,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,490441517404249,486042933760090,486042931925083,490440980271196,552014705430621,490440978436190,244119770468447,244119232548960,512434434576481,525629111111778,543221297156195,512434433658980,525628573192293,244120305373286,525630184984679,521231601340520,521231599505513,525629647851626,525629646016619,33021399149,31409672302,31408623727,33021464688,31947067505,31946543218,31945494643,33020809332,33020285045,33019236470,26577834103,26576785528,22281818233,3664450022650534889795930886266,66311590011,67385331836,65774129277,65773604990,65772556415,67385397376,66311000193,66310475906,66309427331,67384742020,67384217733,67383169158,60941766791,60940718216,56645750921,302267762492004626020765834,274910391472267,266113224183948,266113223659661,266113222611086,274909317206159,274909316681872,274909315633297,257312835670162,257312834621587,257308539654292,556419732115605,547622564827286,547622564302999,547622563254424,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113760596127,279307900129440,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,279309511921833,274910928015530,274910927491243,274910926442668,279308974526637,279308974002350,279308972953775,560818852565168,556420268658865,556420268134578,556420267086003,560818315169972,560818314645685,560818313597110,552017925607607,3723878398533908750322635641017,295011697808224143180173506,398064284766408,398065358508238,468440545136852,30506893365331175986269552153202904,454574999821002989960433882,468433028944096,1065642236347990152514114200396318167979369070098288878,3763492480381300689685440237807,16950504684325989337030410764894259761806741746,27585315141255268490995351576252659,36011917996005155180791,28883389355891336869634975299932408,345287726633214,30830778016307463190435649757548804,111413072133,102286266630,3773396000105323967916475683079,36750057930947762262283,113023029516,102285611277,468434102685972,111950074133,102285480214,109798592791,111412810009,3773395998924552176819246731546,696981374102783361978077160749058582122779,101212262685,3733781917667420008022474756382,28884102420234740509192335382581538,32470161148251430588708,9501146572807858210608820637151011850127708522,295005647095979992025796971,243014309770173574250795373,1938453072505124126963317885607733932200303,250568889313218673551303019961871634803,77833928154680883329346827536576102193551593476561,297431763849446150641553874,3723878398533872666546276143571,3723878398533872686337485443540,30506576413988409151515739703448023,19797820673622551787526058064613848,101210690009,33207976841616005435868,3723878398533818651938318455261,10151837178515426547203820084023100074241556497272212722153,2139393737724758612013144609258,137390788881926944998404127661442994149247440425455,2828570663971066352,5594544401792854038453438807410031663852035413240131188685485020713471]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1966005031672752140678357921907948323840594880469192038501961160076934679259071067383547374055936470323807837161707880732336512080943401170049793672602671149854821613622242173060723732088072300707727249348439689938126349278906974894294856570833161281100702499797186258938285649102101949973946818718800916598799930835360645047424513253211383518098065524296865829631556929000128021759317151654150637446464383530036214162716617171970156057430525369042324439843753784700679274166390198869504525116982966912363542059707858524443881166471967629209859998831347932172459898747248840731141479900162921259045151337090996956651172171692206599666245056468097199630405053470034894905087658140560982317904824381601000189982258072927856378181584029243951943667595819835849068755659974661012739530427148030573886050234196419193208032658201539118256105810205025032055816638087981900394916041995408514572066385307238870796473321438700434984272623014864675819392486509935243246789352255591071119450432472029910980376736334154684172273676899161412206005476441286893022494451732695673603377300020571321937033647101234699172041578431289964798045077680001423851177660558768253386746994645337154790494327024474179001230756624012416805515031476441131984428466009527853649142223381326446152401555842660492330302676305915448743113914335937517872261461201157821257613500124596772752379515450448240047037400268016513955170867764629820292043812722844880709103595494543729374661785824373678146614682800328660304804725358943275522052032936591734719432835045800318629861197279045193058495291397932226457669006297691692434468408656906648264223274827517986731359989793275272229152622106131810050806336486681325424046674150317425177912232177274181520679758267829258225975926165014049027679628085192170158416216320445308812923784744042323912355721673182024233050198718752474551676865227981680240659519898292313338440573507863496351865488677771052759820330048991734479254650263229978946272174150052085148940806309801607922103217307256766653718973579752653382537820210312309268521794247561098843754742345064207531080580191972383480260767461617461332380846518351293407578129209360553968639718057207559819106644805258160894223626814171219763444537573821402992093564084910155934985759729849481774783184854637082301744701743562224407478739843684499460767705071630994234082116650345180720531006099624448597562331351970153853650877303058846012064012087941694695297305329638326424643306400585758607988731160892912482421700496805030185817430032456108665551026029931925364533219353128719301291488088963512703534277991083728823018872516323139850763463612331132375748369556057024609830574184766419208725041678896926094107310685499099135723242531447697189957803652869271189773860505716242435080669445095604722683949257696583664510413257522428361158255920967092617432584587431773131688396022109821350740125604336492534636858851414029097028129799874685844505432874219883031769060797044118669276070294320139181980721538633777205477231760573678449834775980941430566067951180145200547428295740630187171245980128591920321160034753182277488231798253087340779807633195267203601156198523664434671276205978080905884090389393952396421293702698783642346397099754646773484481083310785952221102628544324051303111070149285055061250956809275762974784513474681728057186603649387083537874873827064179192550560222833019444341128035482156620310822044877324454286077958413327684944285403757429435298610943601933698604770831014180797041723696217008387611517268169851573349704925811434749625330004235953179974404368618549492778343668143253050995866073433588020504852388136473081493933581001272564496796680441690712249318662249656223868649474)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [112486027781,101211738630,11151728447728343269381988608708802159084147219,3763492480381300689685441286676,2069153403848387370242970064074012760347157,110875087382,27747505066844585657975377033466391,3763492480381300689674971222552,30831174205481346995383677681537564,9501211932943145582610661280937326678350205639,32470107067667943396041,30506011840789485334709264214954699,3909597323735077585,249912470448704741061580556596462392024,3050483746679072898637832458969,3909592900726428379,696982703574168056091517517974264265315038,9501146588759486794038807266234153434558272227,3763492480381300689683561157348,2738401896146440970,36749247256602929566477,162183665868291610893845926274540933913,10705577402895226992347561985749063910454367003,2228558062140731386156382589757,309521907741522755330184005,3763492480381354750475570647878,2466237714718169757560147809102,257530126738967899341624212,77833883553200455477940185570100655894585515414427,2468265072335000477,9501184684432953355726401712623496082618291157,301055737060873274921718743,114097165276,2828570663970149341,20527977483187829758926809174152159,3109858921857390249244942472163,2505891694070078843184984658921,2179001770811017834512662402026,2179001770368223919152820294636,50825546362266156493799567978525119029229578077532754295428092,3733781910583041524623105070079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3496803648113102120760424840237798208910637742620540313413005454513943069402003220106537128860375332851687521497389558188304939197576705387133442261890441695409841523372548883067499778489681429248120200735620849748892137944003890673605735366726151186024050507166171475853523024949064214289365693255810640465239578002881480392440859201578313828392637234369299348166788717999557756612367989072905976188893952089074822711093841477396389319821930424191516578434413816122027860144295327801786062968980259851664146129314801566733811137514676230925246014762482083796658741745997742400320560088689664692161621047136462663909406722027438764076312718001217752817881297953668089004115803933298406020076214757741610831560013639946297464090298239357994421877603573058358248963381982541966153355417483113171828926418224693854590761840162089540669891340140465130788438378127612295902593078796234950962529557478768524188519899864131238043008282172693906403808733158909795026575274368896382545916876987729570865624297052835646823522612950105603555179763727596870349890011292928645117350466135113923657678479529860852399357826446783762514831624059647854845869852688907194147745001262123657943705866669100439403526856723217090210503901018277639859765168356043973133058478063753171913592751782397293867662420288119738170255361380388524373788497867800648742338282321283836365682168934504560862860626018402767358218061983846951234280506097538796414849715373113138463051907718114287760126648215728943291097422819917011400001051458202794156603121584871993469935081067580485172579839619512983690066889920828568507432569548211994726637482226744033768444157688356633591567216559664402581127398146700543002868730708463789360549343128966527950275216945520419428430736180085822142640331879897064574166582822512324558478879747591032650721900617663109853176418107920441278637970737416340951996754535077576555228493284664119125246357455798013855670288560246347650785478968033641175840404648727708859442871525473468287621337332111018535395683457437278566462636508476706753816945729790263021991037888713641114054432384747689429207436265388241189929354310245388880744303253898776928012190053720978335102190747580624691057923402682354904243102846388130349030919949271994529771914367617857971712945637437246481304091781469503710855801572496674874799211556011589457906594890448297762213988404721095903007890488872255012283956262333568042362473005473204153707036077593777864901408567028131520550484280636317001656659743923660264017741291639820035222421141244800525187073556251229114080905524834856546614236294890078680084367194565850792892814866879747855874839734207036309109554815788988923473099937007919627475116315890131198579113463697850996589759080361828170288765976031059523514289621855856319800622584963024417125355246423316899594553190697835386254988762522724763192759256598975535875350178731781173776144817412984516414004344145829)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1159812583548944486921383864773791775167627,3603145811899356300,295005647204097169408267423,92450728680177884885553012534667361390856197248251,33207976830610420045054,138853539469905245913234529062049234633521312437518,30506893365324092436534248543589653,567352831907098,39195907358,29517817253581004346655,29517817271173190391072,29517817271175069603105,30108185121534821668130,30108185147923100734755,3134852824983639333,3711313577287062823,3711348765417248041,26861305980577678693674,31584104822205959607595,31584104822205691008300,32173968282603196323117,32174472690159777060142,32174472690159508329775,33650104160455031428400,33649960036470056162609,33650104151658132018482,4143711926126646580,43978947499132458472758,3351060798986622264,4215751927441757498,4215778315720824124,4215778316257695038,129756600833343,402469848454464,411265941476673,398071264023874,402469310534979,411265403557188,27452034198080779261253,33650680691584670012742,33650536567599693698375,33650680691583862576456,48110946184425621394762,3855534333513405772,4143764709665117518,4143782303461774672,48701314078768254817618,4215848693592888660,191337842971989,200133935994198,200134472865111,472847183615320,481643276637529,468448598136154,481643813508443,472846644647260,481642737669469,32174977212080062010718,235322603574623,508035851195744,516832481088865,4215875087778288995,2047375332365407694500056957029581749097846,249914660988658786462498758542601786750,4486062474086585727,26947666761975597808318836839916373813473837058316739248066461048768697786,3356918203198875970415986726152545875967096576683202121313248414406100,26947666766915526591425435128530134036595400059869510594826378397654062584,93547479530522019664624067250888598668719336363516,3763488852275532137509664200189,301054556468946865357100543]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 88702475139185710241289808172252813138393261101604683095458668837324978001178490571084240946446860469111839306498168395343947374837998116735109565380660574555059443885304934072876730853644062472022140732108111576550819014794086975524967491094907531051737325157444612106396109505326121124068181627614748864333414744092308107527504400945349317976457925345188928614097276905472387378000262951342271672850680062022600937728266065323586291589006466872640737555218258501154103020844901062764129134657384677484424670908595237985356396785858358424384344330637349176702122761905569579987402242809998340216066139754091119970396570022149182213608944851733453045495462904489263447659103859019236567431230886537135735641107151843353723248472399940838719713443615466612802642128552971665428020978651374444736165961515279237268170272573490983636238949350099383887226003502462251204059004141324287777238045430534827633002602558630204208256889933360368021210262518654161072625893945523472780257794830465237334707185011098751124783739030042160026823076597487226868803296338339099120585854099087947366425489505606939689156693347151724831544590996121563604038474195134845672545472328165068673984201316736543657011089790544678813530602322950248435970305705842650456486226563758241824202025468039827778821394694478629905255515166703482775231643390093289820063186414061193226544774291269576378267545312500653271189216647646484749506670321961305672755975311378289156242781996460672195623296819834719457763531589172767303063856658219678939634684294640510438198178847689565916508209090444547148105892997669787958050641177325274758557102338386126818202593408096457169203918185215459654314476680608664068478630978486868913321150094939308805921009565808176711722209423177725027715832960264094260412447489299530360873725752329278638974964159173252986211228364436711765064653872522484977304224134923695942990879206553995697882854638137361058378377405880163607990552148521504621590439640556368771479170403723040796269292528690512090146155959209959639933879386945470860015348250502600629103539226170489785752343225995001522367263923694957893958471580083080334467124318320027515378736585879183565786033321131887128994592053160888591675205822010149244780830762424362878576099971631519904788787197298172767123760585912973068431756169018450160676837577844143044944920989111276796070227446206966298725743209067701723575805391283803054310136967218726445551975911318308112784873930266137610601292729939965360770776816841102076189169851685201387501875619724920351739511330074895847361757426247438601486233760719288912771153735736615147750109016379789065488588278794903719353730483917325503979032388123132303311150110535361371239640954121571319851402994772471929216606073999189195700525059425459264269401587760121160609231266840077210964910693436998679531802916159169283504408299584319951007214086596357668708243243005589539891937091980472552108776219696318710094767374064905195174297952506468416611114098844985347131720131495938564668967956644658963853891078733)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [2535609505025602480425011156488,2386981745581888718978416481805,3289464025236919622017860396988583081231202024735932185769677720524328,727881529562666,101211412069,102284433022,609134273762945,4060585995976298829747195680421,401547308005922918532522605742806398070265966815170939125269403355,37635699906033354151645,3289464025236919622017860397070261483521841727367158730488729359750943,30830530399283615123786941785872161,2416692306082340262381890443044,3289475547184520524669161223455255336167151292524429482124397087168373,1393966071681323238699775541481266995042173,2466271564641497293737410828159,20771713129250330392972684065052547,4169522296563682141103287572357,3773381483992414502928971339655,3050424501049752422387882792840,2466271564641623431916009691017,419653684047074223209553838654693453721373265296306092198428022678,301058098604371898172446615,2535609513438380746304740890520,227307561537308660207901107428793161632,8311318755054863730294172390270085034136500539144089267304172539847149060057408211911776248403967]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 2114429365380633556165933704539190802992956822248911561426632462281406129046014896501100068075791176602415848834989843018527884950503111686714334300006618246941266856995526028586357127702993234963058234388270268454542207922552540749319949937557169607918212627767475336278784058189268298208069786352684633895320233799936852292162735031905324156500624966281990029327535943668703901981702929337434701136788002723164318875039142954429414635866640214356720105096281052230800721373259974928934354894106748140216265797619099250905106401658327923533560719683856448778146903260325541971401907642383751140864796567199021654989604991466209039398952405279187795746992564932581381956509211005958062911937884308664478758450552986088431874593708651866055809110701262726602350846974144713585027063379690870386045828442528618426895909153285179148073433542459144262344840594026238721609463191896593362181801607724172016529287627760324682722683168507049912322077428000039076392075622866522682866240367108907594002627947364021399493951365331668218286783332066769244510748838925109391902297343827301099199006218002279339262088193975889759828191489490192073095495552310313673433182767378128181069616174794050761217230318501860374161750730870589792920166079955393877579101067081521649343314730770925528649239644435839581374771471329679622889496799161927248024195238338763667531798826579028153704716977680466182750988686005639065268273252004085246591122515561736895283852968549144475402626981165210693519946845653605329277525387365201069264415714939923725363974122526615837936563496191625492927029451505232922624688091007265109840456209387457177968006974860832390532245538281946152726367352889670803272098612560937901846174597090884369101368751942910072960582465854951166428137029271583277544384693140030159126581219662362108135194991133484542146169768604843208787055312990291336132031302042000596439481134515832138637676337234785264551591310703805371121888331630748630854543200467827929502563074814826874971412722385679188527593180698530765837656386011702213048126986716177452778663485056706637289254649565570079707552363673531777089618919852085462564076220676635565782315892745399034467588149879480016209078646622926731603461661637695528732238923362108839475677416781527834661589404233348459587953539461699433582095273289808330345530548186719352982432461463144016677406338108613955393936642829734722707930104543620848397996285315289460339605074652979877119892920508876228131292891310744207042605351769309231676652076403824044370342768471624214649157419180697675107218763139612953201910895869019466925389710881449631420507074704726085562309661532329188598934465225260301068472119786259138026349137578868793605614793996702262490115694424108131289548573770611965708935685970917818942878053448070128322374983940058246527282872491335188571730504901449180672803450418684152222734305)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [301058541002038669656856581,1938453072505124126963317885607733932496906,3763492480381030438512956446732,459410703171527897864083470,3763492480381300654490598873103,11374692338253528000999674354067571808320526431,10385851615283155049269660640614500,393640733710438,3224852227480262760,401545901518178664797102099241770395539258635254845346477003380979,30506893365320402961618717065877760,36011990053599193241859,547623098325252,218002235469401622465695805461166823685,3981650504696469848,275160580959274943604685319674409392474,295005647150023187554441617,251482546378110312668207513,15700682947967802657890636045157178025828129181,2535609513437948295185249835422,272039746142385536235870625,113023687074,4315926534524563860508431870107011049029714978816746559908,468448596138405,2416716486811801317281138252200,2416686261453242209024809802210,36749967902938632198642,2386998669362771676685198957043,3289510102780224317890552686802597449534597710113157863349634696616445,2179001772729479218178456328703]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 4103699360515493862264219403814325698119445867764741872881592170961573112425943251552010674547011965378122947151940091368934626516177413117455138517231552344690580013880449516971662921657657441229781359321641779388745475556310259816216510143039557919912222206632100177464378286674101706134844753241821464367226051548456007716016856300478352053262705032148026278665191550683276658353212784996886660567403382652321279173332014780656145281662063482199541738485317980765134881094248771744186088795685912866428463114354974469580680053810123380927770357565722525054218402115455992010417655865519721895047975615618402290497390884645247614362046424709465284300889589436679755537482583197791945826080112390529293996953872655836865723255763360029799690134368607549985754951117932341007198950901242073331462505747916734054651149635219017639227785492842349509593335694493200785907068897737431545141305349656315104103861445331069667986215318173659494674830304380297445429263629782266302831511090527494403144439340263342799715223712523013832873367122637289658394544115860493600683096477006957384875356566523943826333072497068139802270141683180106394815008131417164486650655193978817856765056031164130851547694065253692060927025290341888521370925183137421037371147211783040660527101082880812769771332143977316649163194741469220541304108975671178354366846478378699153886162034402557848869255515997103004362742322196350158665399780892045029985146608441366768108804154415701955992735442014189526125192329545131178082878440346223349422672293884228458318899749979831813112028479967463826588699308391349831111674106429246029767870259503431641428469638429383538901136015401931186591744182720429455323884924154014900968127577208191408084779584605797415364573766743155675380422801705083610122151261343034935583800334646232056575977604608940648172479152757508695861972497620022071323246958975697711504483475003610824928944263533764900073379619936102160032917994001894543537769927305036210041291389335343996869833023293607138414325842748129318918905989456857670515770115272717307765998916828784644592432993617686286868601612418122533945332991718191165718024753261549354178422521836481955309517672205583578089360724811009067693069124015916959250806952825885767507333690366340979138960089387590267717241244068063654505768729974969033791351746507445112888117659028626481989575945177518672952803825967342988223568227962717777575378144831294316847777798637176592438599650432268349827632157023116502055090796067036856882271565384905564684200494183004061206329874872196154729803432106433729551775908796016040510865658160749910803684973390850579169813458051217567039958900585365530544803544380498989647408735952860105255182340473023594709282884886139491791710704278780581351807205220092136868130046035278318537130039442559176206273163071586560554157468414627045666494210076876665574560288859649174289692652894437948)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [98526665225,1709724840527343379986451813412339563960848,138859159774919820159443671214320273509940840897051,23762234893601007639071,27894593875670116112938,696982703574227489305465317472948042209891,2416681425749873643331191478884,4467905097188940390,2109658994280714175353414523499,1388496958548881500465190639003944322734703,49016833681418294042615002348848925231889023717763460190313248,1159812583548815760503653560428946561604409,2069121502376488532262019579972065099389766,1181601951116881242091386101238852461435726,101553901350693110162791277,13737890662200313272906749523541115590641064814,733411126521987719570601106384771443736056940250405789,2259616495039457495967058600247224975498145,257530126901150262483524517,3405101791461776294,3109856503562993133419739552684,6008103948468123398722364263504047665314855010055051418545,4233764126655847346,4630230433353636787,10750244236811657795484342980304786759424940986,88066000787961100660617647260485692011685762964411,851168900065280146319504026877959043406277552698615278496675627597850985143335994522896787721383907040248,5069055843757297484429056291849910924952406776419695443021756495961084,166172810654657677127513140859720342527]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 42821403305137971618520878299667819983280483047725424875657609715010760030215265081232385840968974938581611815763974242155703199172510537228540003579869320922495093545947394323313157509131301836620210784409297777424672090613403382450084188764302237763989576557822172252391530000441854502598095987508706432369620199124236577430648685393826105976082329315167002613934418317484908669209125190599262410104411636562265059990341432477341597077948323151828927395848560413383398536526737216019621243686640270524653385855801806540872845017868436269503562661766467512245942023548110166540725608695012430363196879785529085122344151421660306882522213493053714678536582618736138642132113021435417773656839497959349409559862015350407570771045032702342797604378878656621981115309187224930024894245971554734558962364829489183935754123308929323057820235677362187000897558912736050790158244119792365247129203984385496931938383205190614421991638010350270613423819025411980265755265577761192795618109404915423669475366057109320373887349913550634493853906078630262734361592561185490479810509568346580022520270680330717035924232756049884430390948092624991102052759399206618038794666455764892782641865471748787887857889923786446646792511223567335834753961225311659092850508481231870253765067748254131948049752289082631158695033632005323890834316469383519010664034911781250068178989376660428394264527899141226796544533000486074993995860732681303470835070546505200414807788389163221350797050135215724151895296892805986735097149648633451210282539636885696353613922356995973107926083153351833715609712024275820106178481652788735152841089561896701958734819235401157400577565566714997940236099874675887244570860330474270061619521668324024392539363348243200958017744750880103101054168592273571667614151368020613951719796984928255912775918464745769143079506454648115398588641102697218592204236384489953446902068081793917469243353679974299919482949273759976026153327523548695347018786685505663304319137743474837487129975302244640643869212113077246331760756376311963252995645187675373550609606820677477105241211283325942068897886325010148020696898694374031381304184004564452166706990219903562697219548577799761013518818306311776749062300088141387785573648435954953664715825659877209775047237098592228709299840513530650398797367851232459730473450158338424400865936887631542598112568721043505837623500508449662370977797934950983620399617601746949819589109335835058358498838479406802556469139835905469970882782276978492069395395006332681785956881474409769311661619682642346679325202570348187078998566937701358138546116502794502222059688370694073411794939641481086610263866797316022274550133542600040891231052719173392089269021068661539609391446531504193921168384441395839193254584733209116869947217023326826106667410814021450483123447501467711139222610286742860349220)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5223331519090638585158532443465854961832407388278713621754,297428516934245611226209531,295010370129103360006692093,44196019524696080389959602659976265125098833742372282900290818,20771713134087215127826616226356483,309521907705489559727774980,110339333400,101210496281,3119755196439147967406891867418,110874172699,2535609509748563508814213520668,102284238109,309522350427347328759078174,112487013663,309517775202462680950512928,2535609512109710710468713061666,37783526058004213341476,85080409416844732296273599627350252841,112486948141,3733781919438559667069225147695,2525698738978848183778019122496,3525797111177821447951516573001,75531384962498129181355072063979795619582669048610158486363472,115169598801,981957282828551829254654736759171777854327174828915370258852175842443627942746621431683096063]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 451936469606430664103511399170485764166836396695468033798348636534672439661954229437656456774493129680845586280603630627461032262510089445408156539885999695385433883589914600800841706492218761078242971947812713094082333946549209970463934179819551057293588768467653207345427599971590714808438291027647144643071458547668509924375697500194187612379042678510466215866512557170523407981758797775086601468760230515259946080950420372778470720438990887895544063073774604676737877988104769346455013160830325060138457189243579480302324372746562837015449528813003922118362164834560271187382309515520889103728463782356213669318357964232691337402199706668891390514064080912982340583151233611718864852904582977250150315118309098056448494206362647486738743534721394437443954477898323044033588595521045322885177625119906458750824797132987941321358967638335085323903046418413015626011903284902513661333590111018622491648840669664155763726135175800973475216160307760768544093249378307944710691276875533583076145041477816923251248653198635834568038687044683204956880872752215569209494133571001500626728367452670727654285696614461509941719732416327792544118094641268586061370833218503547495539341376052841356103113149327781584041086719596078444800770607903503488184867288180015378702851489801404077557765285929754786791187237334872341446893728576546974514157923327964533017924117890354266395799774358273278147291232254860511751342598686296910614283288658617419274887560158258413719574269799279056256838508765098600540824206522849423676870254275772509809044155449797436657356774640766340625748626286154684962529652312182611106127211644193825266078910987928402969814381686811321957351041661153734495642674236841072064856172390375558490869723273888137837186606798796043267714251217622322735865574943568908044115743133467125864861167137122465267473646302848541970202455222891240977724567342243959596171809202817512424663963112161926483065471281639508172690806448034963022646447104298933641553112587652105028744542282807265208433382860635554062251858219692427319397979719402688281784205927653962024938946923795294174472820391175524828509870604163386738798769853468812635274685138973822997771430214993974478513449779965857058304819471469313837623817809402942708742111950323158720178492577735491604453128955495919369304313722590373699809283378454660619620998125218565525141930542599484884883521634637813491202699935799623389062110413640779335792100558181218325081215625412643508112727332155723064034464526025665611887730895508613249963716706926632411266898229766637187766839323773951742236339849665550768473983445439143183982246870014066713184255678747668012592348846928767978731595422524372730322894771468813235746584209071170344819325705343692105797182113315448522309773245048464630290652159773209356208450307442116767857330246993)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [48414231845978599564451915505154618895675402237221866372734473,169494257635361510844028435956245077514,170161711675713076072135289223885757993,2069153403604909313643881680776333404282410,152738340438469467284614626496440655161901146316341,20771415992205140432098727211343435,3773381491076774974126438883064,3451289530244303698507900294569748278285312930372770436935721450348307,26612432974071876165585884099518234,101211873060,3535711512562530955135843835685,2416692303573204730794384957223,48414231905841706629525699034777549643734354722328863333031886,20771693319789193640304440762834897,48414231798084093489447007183655071954866610657227247643140062,44196019524696080389959602659976265125098833742372282900291555,2535592584787088904005767176164,2466267941849111412786860957675,261155133526665655663468524,27499806481240789555906114708199168122452331881903595748750314678519996415]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 265021262944304623737381488979780475600005564357852037034452972388595302705794967160033786132109746329358539562989392556994501237053257591582128989912588673005201938665320555446738739080048330658197086500116822484575770439884029023395887127800099706855741626009295536601759290423012681328996416377226684093687498129714817712014350668281459486342319287820515082411225250288245431321041690854476314553606915065900219334095994292354455217627895201282541187928219284316810644117772348445680255201201146683083937138392484478948391064935858894540671751046323170434709690478020460996207164496788302484205462964572483933183708443137965374100689107433769566541782833630819131536502918347550136259646156794322428030021038914334435118278377988851739259282944570104952589098609567842403822147139785328960733361969324706833282657192648416365758274177259546770738633046656156533462169580093180364276029529003791135384312316521068059462674053837078183601036991086571918564726714339758576857287225223295009646004190715266860843476349369376057021126940789664202604296071563059388443282554835229523565051554423447109650982304569035112963208435807955332687892171065998671112811765387283311487617781897392902628271873083513929345864478003049067776176653992374700411447255862067944121546465045000630262136433470973083350586988028100641811021396773484501242939399607068043376673630517945506453160096535946238489934400280768412984084945427945246643867982708961383247163702259819845847405247973929971169130316606508804739615532108909958825558037959487475000310308880582031703897777049610466392296638762844397893974648513481966799353947413585620576594506490439517402558459171188315781740217720248082920445494025518826236204566186996409571011913979789886217040592909867161245360737791410552401896675082475939147885045473991098584443939737672397848557071713619185047863495915686299560397544211621189814427464833350292860564163435109595445622176262364362700975830303540430781590797779651310854247277045472945605941392432448676463327361921028571722469774738623138516889449684051674384066930959448884671445082946351200613944248640757521047447577008768445391279683486873403718325042750356136788511929313717482479386194714448200491916796733711253244182762870341058303251335526932483481103051701224119605095549737844946368746448232004867352583192081686870781481945996401749868908567694756284835428658257389904541819215774658668040173579155712680516544465623403588997562946148767189538675226863170855055174802473482824826093606863960956522591413913322526872676895680209064769982930064432885216666967481994401164594698836071072270397664294941481275902921780534742784941511287063183731849386628461844135697776658180028310690583105635698212499236822987327582317141035635668038537366707615263175550602240894862115920)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [95841591380,237277583079404843588110059891242180699,113021460572,102284042333,309522350427347328489660510,3783299521305122734864689209439,2047375331797450693488095628601432407679141,2416724951801295813707712209064,111949291689,2047375332365407694500056957029581750149334,5909940405039562106419072091120329326203214855964383650086,696978713942792046971073328147257774088487,2254171977249703566162127338427866926686509,168167139277537778100984269539244155302,362053791186159568442466227823917043141146192479995325511987503583,93547345720604979678233852334039744453839502746095,421300394028679831359497526046512982915643751946458375079817290239]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 224069928216195823138073031167266192367159193487620691863312280880611508832072149987905416353685671103463391942369516105964636901116434782432552438435831282149038006562238741168516283970136859221339775918143513004102659781870207913104768197702273958527988583587608792508534062830390929187903862875803230926491820466837139727784175309202882248423611934655882578264461429933079131258619578076513050421173981767916928458075675236242142201741060210554478289429494476444283526737220026173428918115758026754933829616443614034818385398608764516731937290584728458636554599481435772682301246533101351000855270451721486041526127647354793252151685757715275898225807142952069875236436983597004006511953221330559002992978065304874290580988904900724713292197185948249215768912254281304157361627467851235111553561770493050837948526964646388536540641351409898752969019063583574284859678056801412106622862609954286481375088068665757282641011563128128725961380377380262514916401777009683429203217767440392128829083085243418005154874642462162045657148257611653249259655844108339847417918320287031384909469658155544054868034135390059522772729083864865987409154060353420236242982981158680488578239720677968260631539752769847499660105447693543137635898399140983193907515080000433903785005260479910273165034686478489388469118493661307468463195489341253735150817083605830508577911998521009662456647727874774575383770918113902336479437279191751682622481268519405036192638507054552033050731242538803477611061457133381544365369959792031538995524321176578224811019815111187903878598823788919259557027395331187328968197025365213000519696010555558458155142224885709307774863588964484710344661403189120089915684311794743212627435168086589929753859546800318557841473102968490371505327507935711665983318540409324298024304549892996479245930335773406093734292277393150915177666132360403033916646387987528343501168037502702725097200305497396438044968770008146934031997115164324963058959593181548753978226441645442355705932955194384415898455665364333788935989104223539083970306437032551099710670028011573329573177511486880924074018966251815969467343646591400135359036870961238417737039020162725230440589136473936835695895452627667232041557868608184309202584243895976798301513981390697089638351319573983073799981411065203746385504101114361404484623866916882270980368594720696670993415057975765011964991416064995628766695732511450458389274575771595097576203902578540862149458192281670665304631075744954888486965251627725612091517568920403960718572471156953944830267639740101360109827974342280357413432150367940303839138075004952699599239931046550528191137390548791384286086832556011296100018579130657388472894259796553156599308302460760381306374798134162703535925177934346490338393674515433588074703568351198202029542749509117)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [167502200840368185860295686196086317625,2900663432448320059,167502200840368185860079440819627008575,37339615071783410508424,637599460694668589285954428737114169356800824413659981,17525992690126003298043480203371388,308312096280054001072415657,1911588588438081488895001273259,220753850550859029701467563077493468669738991043446666380028292399331549520817,2828579462211576754,2060145019929785945975986463667,2139403405146746744934171714513,45941421001217350274090710968386763679626166350800814252642526938515252191,301051014243997462827770848,461828554846755158853526498,27585552831790244359244673040819177,3621230590160053226,31732021037371931010027,2139420336602033732033748542445,28640030164507824100883262134854648,36750112053307322606586,2179001774795568617424694125563,362048770240411015579937850842166922911294003784228919505842217983]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2731429686349254932316838955512054943354669176064883444664184622338768287404570779049466945183189531324285363656813181519813582049125519820631320259923486600382292927875081064258592764990058228589558811683586944325950319983034443419180333575730321476172787748415479905136570070249109125822111377792238142123873663431869212848453587787859855925235805194859761369622205744819262982664843156119386025780207208696477397550621103099302539930701183347357712515929677454103103145206702485382272579686757995113595830197697037909329112798333171357452938170013587481504983666820690081163389472757537572450367285329901742127348634795898336637798131159272935070453220402041014439819041096108436192756871522656031670329020040645576568131026243928781254609662309003297879319265877126318083196747942687293820448687065880019399443680347276241035461967539032618839797567185621847867852732812837617708120367644531891267181146147458112149923639498307099842505650881777185126144374122120267200138831103331993993253651938638297207680818042959232155219159325383659359737373927243616253920967798045911751523067027881018568909070278518683415715820141530168932091182877289937223174454394271992456217365386020378551458265274962079268603084823805105581205388906608352305861343696891895619003621104684232576565319708151022737869866031435618814850596495459353668861860959566477694856971818083356004321233776183641740836400238563059378211361738887292970034833424459641040595958922113616427005377956050736893826069058538052481968387444690308391963469156270886096362246909919287406115454767769774350620679261804661939340099506516873813043524218278623872088816121782964885187862089778544015593503992704748691382460609640574737368549667543422253574335823798240009721519877089014852643821890801238808794774136775343401964302987424495743079578987865966379350022846161824071674632006725853330399529380169428675546334466410559525705633227992402272444391474424334108532022005368086834006564106079264243097300194077763173141821009346099806061524331558360117402244831556389427434675366167617155982264099088785127510280529224766903952579520418435697542546175386518147006562942266931213158447495908032649492150584736219943836885786336911908902554271746053776797367003103591248387416972109304156309497003343296281920056998360435370641176901394512600073415412402800059132939750826795701556080770667403860518916802100589073923577944127612225025072971771977198386038413100921551247176558411453321336396294454519700713609575717889574068362812583579112208964189519514812938485592223750180960724079048588354003615008169425634443484956320326794545980918024389531083337005704448176050281610022374177468601188041934473293621369749313993299103409497046578726633241896823392859626161616667597474936023695792045060467420019566500841335597728219545192860308671499855371846336)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [309392422876734055765900387249427807588366939823397419421052052482,308312834257920928134243332,30506001942105612290022095569298437,3763488853161065929439659828232,301051014243997454774674441,231611678348548056914145419072022525016381270844492646320818409196742038922257,110876402706,92084544532,113022510101,3909566521305736215,3909566521306522648,309522350517476503427228697,3333000191993848859,4558164037853520924,91546625054,111948768287,101211350048,309521021829358088429118497,279293744178296237845062697,111947719722,115708044331,116243080236,543216461882413,413470488450011326327759921,538817878434867,309522645665377284733543476,538809288500277,1251217868249718881455945285715300920683200760675214390,3367343204000553657863777166392,525612734587965,101210301502,2139419128709628192471013139522,3733769825604958437173826888771,2466237717226872897385677890633,2828601454055203914,2079929089491877701312470164557,393664624469070,372358007887384040822154321,411048357058066173695501395,3477168178373076052,3477168178370847829,4630195248981484633,18256080245173125262425025298736219,272039746142106232361493604,3981650504697390181,84567303272,3060335275214119078536250467433,4053699299419366506,305885389230775280165594220,309521760131528172884665453,2386991418316611182935186613359,30505942512520507894589773817062517,547622561391734,305894982708713084797330551,4053730104537195641,2525703575124884535462131934330,36601799413621196596348,295009779743183624014013565,309521021829358072054555777,308309292032646041167406211,393664624665732,20771713123204816301605542233121926,327668424647816,2337496786336146917072230196365,3377255187534002279944459920526,305885979526554850129716367,3763488851832684163550658045073,3723874771756413820453822178453,3783299521305176830838654837910,2228519375481486008107172144285,309522350427347330101257374,116242687136,19797543371422103634332423969350833,3763492480381246611295070233778,15659604967093457588579049094685876,301058836167914263832044725,301051014117890070554485942,301051013685478532941751480,308313424553731295431009466,115168158907,2466273990020489103136084239549,295010370147111160102134974,35569466286038946718913,2188929472002876404135522215107,658849143133859179823835915022408790713543,3050430546416612128104173413577,18256347678913287934654244387071180,1125508632103991030462686182256869025419969172814439633,37783417958417406108883,301054408534926234663265493,2505862676308218940559023154391,3855518929074496731,3367302095947641991225313731809,18256308055159443653868521228510436,3723878398533872664338930377957,3260977809439728870,455778612383807453159630055,2505891698054629703074910250222,2476177510334736138526879458544,2060181287704392399250813887731,3763492480381354750471275685108,2535573240645719407059767665909,305894982168248144163710199,538817876075768,25070296340731645169339422460749055,3405119383649789184,3050435380791725033106872870145,3387150241382492785279350121730,4486062470865822979,551988664083717,3387186512698874105117072893190,305886717450398385488667912,3405132584231773449,34399838300349620723728113476445453,4630248025539618063,3367340786149004507199608333584,205376111140952779020607747143664018711,2466237714718043650172706366745,35274390528624593085722,3723878398533872664343494796571,137391190420599654524171460926016194129685206803744,3723869935315049426208776004904,2525669720331436369244125242665,82219102181609616216117009391727182674141669795133,16815404409903687393688016553646282997443994949,11062394778565036960462012813493161023825814861,464033369695566,10385792148216774912810595511838033,32470161110855148250450,3367343204000643734258934490452,2466237714718043645774659855701,461828554846755164491031894,305894982708768070848750935,3763492480380868238557358761306,464033369761115,227301668694507496554767708,459410703171492704633398621,305890112173789270858409310,253902021276796855387792735,2178967920740494672309856380256,2228553227175755047148752348514,308309292032635029942904163,2505885651211994240328923129193,261159413819881673613485419,110337107313,92083496306,4630248007016654195,3109856503562993133419739555188,3377240671420984715371491239286,4485992089236022647,301058098586432271553439097,165507141783267514213567019254441715070,165506411458017094789034281427580102017,29517763210385475904898,301050276302176912354682244,4630230441943573916,2525669720921750189614031709597,8609116764865172951459555762766826943852717477,17850659854619059009275737274328487,3981527350535792040,146892432085930503468685570847589279155,109424226537138952113801375701669762499116320379605275651326534330197949282959287867090383,268414002115584923433706960,33650464503393553622481,102823142866,168167706273830821572112055185643939288,66139952339991751073618510261680131801835326154217,508976661703661302822217195,80757600544266084901756893431337685036722810922483,85080734143377154207030551772196120054,277818063068330149456789276096889234937,3733767402735228284338795324923,2047282288190812301547500559860902143993340,241813648884704646470444542,276875892503038182476621311]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 22819352102605605627816911505211300240062086303702395722175148557592665406719625673527331160458773019105385028783387083722665615985341351002503920656740300265415747284834788286627823704033189936056652871962103608902071301527346017662053667445182756864218744412461903642654087511587514130492391793744717139357251402385092642745234602023318369247006865152337097042558816350548253314351759991781041259395222549545595277231789881248091069935734017741080800087603235425069387746599533329993881240502890858709080081673672232615459880304037048238862220244775940508201151063832065294518236571705220222007362094342262969439265553629527625535257852626847922971277972835850385962720418247812366622140636232226160017994801151779364290090322595446665507835565783752226404211875547727287939193123982310849015819932964592016766773466342574624373017151500901192527172200272818996061286993830076130709077278996639636546925645847030844745455656525773204998285191218375760404608391380525297305442237910841706144156954919675297004104355516123611240995684487753267338159127458238666095604248017219709260620815658152712614567482213764564027314389266503485735409627506176037753760890560844366310957987148253386531004801345038896545919200418076267074381282033764653324169099187405777390151129372851494202957457936657364439048119734092180429020071056990063854856607777854476958972874434220142169471083119974660317764489139159745422546797332423287817283414563599351659177048394395524333445791167183809801042846664502749518147999149185234442486983824079231218371456877542992982201530401394056397926287849468640297401375234724925826534082752684417605080656328353867581404098581695641015548825033335844446366262077034825995164855146878532612583376660582764626673672771477453945364269820403817722435869803553261345443845215142698849217163667947132615978958731992119212567731228210015835528977009265983885168254161367103295118813920910321004987722518140384301571706121867764754908590915706725921835680915605500479671219174868155170843052250737870684088198237236943657150508365589027692385616530335509820947980972929013141352768594183118186942964535912187911699722165378705814152041823094166897289205623955758931637978371414262734990576012793013614353877957919499300238090903781509568610404259143164482314436860478795746557900495496245277813658159570398991215774939166028967526139590136913692018419141477217746752478042847585121442488780208638611419424430488624402455664321700147109512812887804604787601921481853023953020725743533545660596623462844351239713365417818221986530277884566679194506512032222377998453198441886573189002705279733412537690253843927450068262256429494609358285646621158378315605827859347817629222967165581704799764282356624888242360426000743230441777387295357720015484806507811651572323187397561608376212984125982628097919000561039308364888128658358445820945114600434007820199367462646581133367762311645081650941673474395446979261603808176289726507214877404210583817993812882740066546128166806112316457999410200308073205102681625610624383121546250210218467228595583099784606488282043711591968977896699402310885215421806556579823458716922559347516806001991597485529656275873742146106502990495869938449639830819212214831199496592268277430801136466899766210824528363385506146467653500364880384956145495273538099281124205689709457211966935292911488109338973756466049788830783444971759703504654953430867473140430712268400881216486213072125496174377587896195979559841297535494014362378665745904954209413620996090918378936996)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [2069121502376488532259658396730630276261377,2900654636356609539,23762162853617411597829,10223433859156518355135774653359623,3723878398533908695342758241800,308313424697861878548538889,2535607095586705494855033202187,309521317409670403855230476,259942518195924151414203918,696981374102832885625458265680313627584015,85080734133502650473727616095751120401,27666474501114692461457323891500569,3369037809536083482,9817686608908242480069699531580959,295011108088938316237153825,20528235079903912113953252200719909,309518217924320462598317607,3909592909584803368,4125765703511385641,3050430545678742395942117090860,2047284952002013639084030076255025559807541,32470161148255189771831,37783490024808610932281,2535607091159018465829089355325,4486128434318419519,3763492480381300687475947513409,295011108088938300935808585,208709485307637860243042913880676050508,16771407327461332594139393022149968706108171858,16771407327461332594139391546356399613815596633,33798488866542830003807,16771385549389606205713556529441638531110544994,137392037848919196018428872005521452389342106134117,9318321265368873911149021615724841558600435135439221466742,2387020436816935488611519833720,4323721752278640249,119370508814012087284666083545398795776821472250181371064697178416290214893288557524428426,217135016478368245615740994491429632739316959190440431880736035044735378925200,257530865419563517665388189,1393964077190173596047091837218573157541536,291385068013400438760285857,199393368086580535796344335724540634789,2047223800130499298846135365848633000634023,1225163417891516476550006426358509135177393,10304702164991478401066422056658612,763324407358723901855680336057015471978576993495688922,69792279033161853150525412585753539736988023596811,2535609509748473419240485955341,3367337155829698741366789121806,2535609509748473419229479872272,37635573774458804381458,11419310163534727928392218196675337698314856219,7700179592930818284975712998420560121403154125110058297118,51227354421148629341869851631004975380721489610499285593171808,1393966072005891313583303992896390014183269,251480184870609704674928486,37635663831053085714279,20771713134087215055784415351220074,27747505066844585657975377033471851,302259497341747723753039724,3098698659208013681,305893801954709855540520818,3050424500902124420003460687731,35274444571820121532276,3723869934872273547238477408118,37340191521519122229113,8609127665863885164719243376446236039901226879,3367308141019678125708655863680,1862074615562820714625625532289,114096777090,5174360963117194696409208404110017364249683844,2436534410725430145578361464709,472846642587526,225993748123297664182642430146966595465,4269801720039974795,4558164054496520076,20771653705711036570010122649642896,4486062439458416529,3477168185886123922,302259497341730100159817619,8362062010089146492956097422327747212515987821978509256605,301058983327531287866419103,1393964741804221002479084519859043618006949,696978715322035523773821349377396588554153,115706865578,3050424506805154581182138689451,27747594198527414205355169770416044,3152895787706754990,302259497341747719458072495,58441194949686898075568,3603101826064492465,512428528084916,163513948826715592325604758328233830329,2535609513438380744113234323389,35274372424054317787070,35274372443847674570687,20528264782001781642200043429537754,1377620553069836808151753994113496923482098,82218789905788782762706350968488053650607574001655,416360264059462832608889677157703256049195078319090418527062894591]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1057288904116235761241995420972623859811197010761695362082115091117983025035768085575108981482372559210591699115320425345296277991141631950439188252576050819336113598848982511494256369797173909880261405186303300076279459980629207763076133712861806633369988732967710088925848017175849994073863479051329233045174657556004601979792303912098831778584274574685927012975019004024304277152033212195485817442785024390329799304929621817583821682136939191266480793045829544218803960873112556779444326491224426372309409069399201093397058423260185093772827704326801974022903657505284066575954220696212574078231513448664520200381079767770581258583489800631962923557986786743225543197113374013107524537059489499018582772722054531849798368068900559575815895858437695552429034271698108125873154031124655640670927183957460238372659129840613765318022717285091371395873095890658748096490663723476784073584322148328944560734454695514168200493649636271103558974271719175774298474183415052179506128128789071339456651854094930138964131664199453065460750360605857363568089838728630313623300676887826900132150916173691523206314635482062349769186934959726660038297545862277469721315313115593666313679627166699316175166889557995196368464769019054208756118124133532320519353642181958297099656480830676792559433959627893195993626765307748012673165682140764419499059970972665991906797807316347832646010300174979572493803983608674034310063613451378795926916548226206957226123601538715834805262679198460204417882764364981747394029952196550217848857208310671726580086402270960583822379885837490536294325166317255623770915585621517782463634986666244133074194333410290607540389759617073391451245271227605398311154221831138524321055658239914250229452723233994594231687572382894382998898547073720313153831172649597043667597580840448341661355868499751562072931296358425701466305235290940141722691738714984567763030624377372775943274769648567339759058486920458931702581651887347531874153717289111020188254633040479353249660608408167442306688849677206725765057910609714770238213149700947506451630297540358646793590026103027702316386183950721278322577023791920131897651111426224674440512102060030712533487560897952161968545054797326028630628680027832395188181335195614949845267253575388528289524121986353981453311250698587294014611329239797379825073005414937970897567060591300943986969440009461177519832360613172225318151645602115815864811967003510739027301794799566448391682972185929240797704289431723711887333576864235979010132041756281928022711337756275430664545018429470284619545050223885376085888739624736088541175079056225847451405851561729387364931400033677201909040929459060178484500251218419174796099037668357001482829632650402072438980136152316521493712091371601227970232659459259179572393461801327079195968697089188708191312810576471623249570180645814510988518451017541744584986111689197076596654922608203732071265176578857327710436413947787643074447105867895229954635339763387803508958541041882293424148200652571137993813553912602987637602361545834558841339453581381204589754552199259402251358315825179951292103589478436289815795048)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [92450550317709295759357391746805328062107492362311,11285489356786677635454836325847157588269606988,5397422866262004092265109251983708565042505805,4594223630059448399,8631676437802964251497802657233285160019610642317621307481,27747218134252147845211,3387150244924393752633693907037,265991427100954327112656991,308311653612226236653709408,19797890041791246993900453969012835,3723878398533908723930865870948,2228558057861086761056303720549,203564305562032559094068050191841461013309587618372139559736815205042312325248,209167338444060561628964994,24849158393802803334874514211015963442153732057176487859318399792375277700,3723877190198438995841274095755,261155133526670056931207332,2139353838155034741221621409958,3733781919438559667073520117927,3302963748040808803992796493104962262469401116464839747948266939099408,85080409416835059856608916077070035217,4107742508908587284,2535609513438380717723344644373,29856974738307892383735692444313893,3109852876785534289533020743974,3477168185889270055,296222099457449857416767788,18256278286563715567167150199843119,1334048453120084128394880946381124938410307,14875226304894843798670894114848606217896066693255875451216415110919148496901099366911]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 297281391456337150055958569682214341054811808983557534285576431720504217065188036288094021345791222073419617292705712783567406310486055067646938195575814610335459782778923522402052756933454409066702271389450529870547643729037051117709344827859104667793168197734773590500920167079276066750055623618062499726440392015551643000443452369966990837711700429568996101515958034707965319253010215042612659626680347124084956948467062264789025641657944626248370066112544689845550906623663161579248127115781032565539907467665065281374507463845672975118664629774921491453382258577858372363936355289696764043882116913098747553428217693054589143346110661472169075472269270392154269479695678340178986707653093520123087908067251917491763704225879098207038367806930611667192173580920276270647390853893554974401896978148654911954944023399382619815909517454959040462048576639115713667839047904096310296937799603250385779316902152853169451158914530194832516474782505796996213773589143243087364221475811701584064957502591640634867750695142070117561237338237080688498495340603605377012418514874583839766720433652949401262501309222843181825523279786560673477642080570476281484210765995134606086315009140524469894801446151248428403937437075491319958195560169320858378107280529653437991602228998205592662596174376919452315522539524751315308708133928275294469970418556152283231878033859136698867765383261776829747402855620622682208914763549591603215805930297457024427216965549731890450780396787380396624469246092549586562265165564767492811767046974020786322371557273111842415593707902543983315063342362046085563188566445432051444975314272053311899716219193533721466476914440632766431478243568207126231493788447358898104409106735184300255378302750191671546014055099961759965790997188926580886201071661596133556469108413574006029393401536907043422070830360142630851883863901445584236980107964200787315658228023152247378530443574154108783306381359884896843485934642269000324406032001258772679137590294118997166116332339759603507718542957358053628327605503016141526264097244264637160666521956722709540417036146948582452774445126397488902016621076883833229822238805844918908761067133626664613147927988299242446112829196061722084827843018165142944035928821770177138062974539241047970249064602763595113261335318629522772202366091846540012390384150783907821999215842236493163162880928040740969504951434383580821021380594718601063317112596897503321955173227086981228451397655252153519121515448094283435076162870076729706299438609313858800148623556016987014192217951235819464498898672758593720290344180670421775642536536741497122174169505544342263987776201007512685676456102124102374848385709823186830050990730045125561335617829645327236610368977135384638686395511563959065537708635801440728480066395877510583194991679353254811768758106735599289884401303422712)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3773392363734387113647961418285,696981374102783347463882910898697907350064,2179007819424666690570567658047,69794999740409627498753726189624783993816627358420,6008056057982337230305426808043289964871896445146928130817,3050428136091370625695794998026,658573108305156260400954346303379627886815133409389336,502932032605588156948687641,2525689064472805861821340199707,696981374021653717518251031100181190552359,2535609509748563508813944892200,85080734133502651802055275002784918314,6008056057980686975160735541930816321719720466395485580075,6008056057978367697660088357124096607019365036798863616909,182569493682220904999791505,167896732495091891739463156253710014515273953907507479630635839423561899406599445501445495308791750390074752039207986905961606143]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2985623250516471740788099582631242007713305827913778252556766946873057490800083529726596295466109236378025838695849579875695846084312111425130376789730994729368004075852400474244865624411282411204494133822501477060340165491043054731038964766466286561103753593552423831075727762242196146324108260348652575686204022384762035741060888724106749065316064451903090772868902847099742727294968458743139027034722018729280613777964508234779331933211491836244328517608728672771128023840001750409648328467769144106649214009425745012758746872178451157702550724536396663355428304122603554803488164882236671364364963190894688307901436117388912261228352126975894138873563780193529324035033923320903919769413586930215870113977740673439521645945688056477666305884798934500377371240014813048316216844026047346419590745694466942623839420664790045134792660123809068046704713024572866270454485838392337300189372206384567144038516325424702497190627076853003053312632567591885241581416628261691813461396286649227929511080018384268989411622519448098249874320726020772187719036786438183467182084727512456864389414448649999282761785747049423741967634882960583926473784835654157933257156997084863142245433558022127651651039129997034397438761968099026897666363880688391342896093139236345976504257590790534787410765774364499095858221314753696012705411324287047640880926999485507724822638025031665652079167071733289061868016495800309966639661424318605984342605798737992992862968367010927956200632816255418577945166181627521402864011609127290485938516415522198673058324205994078224781825844822781221371293269793102572819255398518782387203939408343150495952808698308124732549672584078295810729540207575628061299049362242320180053923302407827408700707796470972029098098750178974796463435521618601369077076668010000396067993398938935926702546602447174054443327641383355046509901848827568415959723077150881052022662705004649891007925099065060221188887237668037322741898812649303625740436575420729193958010053796577912774443461682322091540286177122697779452224338647275434776193679991245167591581475202661900337333231571344177696794556344631387584469922985037756858661833223738735556070359833574219845482912799154070592093474516821579902234764520047303181013951399827680240644584202379285326030776088944201020741616608901140237884521278947938750769094516592430667497073385126573173233140762449739705440390783150391910144098423873985242638555386533885723941723921643051837653719024825156796110401773740816862500487810459142422595821638773009758832553149339558514061740960171415161758019890918592085734374856940526171812514094877956824176801256312168222639495104299833097884200030422515351662413357107953663278934509866627560480051823635339376071838818257054780633981088390531294267860826872309841559063116916405388895503203703293)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [733405280514921124886064081541950918679186612204743722,85080409327713050205361769213288131629,20771415989786255937234159414193204,28162535931352711781764364554245568478073643849929170006954385962550045814,279557502960389980726667779759994857162363520682935006264115543587741478562956,230707494349641416322652271065731562796000556865444971625941643084972291140825,230707494080038657235666286645962875280297116308126111256613253548492395261170,2535609513880561791650951245046,2535609513438380735317409574150,4053699314449919279,265995560126508718927523183,3437809561731836819353493646822404127496899495835216554873592643464624,169497097697633707674127224990917897658,742390227964739044278760025600407528111622956007992767,573444381059212727132068752921079532320930436372342971849244814942542962588008617110982838989735264923135]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 7289009626579611785113560129912580825751020178663749858228452780169258795793099377450743631982367325758497043973350163986482768905762006094933592204547318227806873943046491906276538582110401103306769261830875868594484914687801849535745602874429318992584827870493235083730342987675060085610621377016499029555639016532571071284511561287510781774173372472017829720703781565235411319842424453116222362705422456612888522617485488058327833985418899085618283863555782575613325739070379315735629827751499447051815815885605338906292684601162069684733166739143147330294553991808957142451010607735852304542348694145014461403966569956501939001381694610430954595912348596565870306281862213759676289193047459670611215484093133816765049497684956768547216713110043087716541316103162049763936419768308596930148607417823960584866174084427635591869514147812255150938155118641353690091347682108361377229194135924616596696867186062472493404586256677886578860893569778373783107571787235722733541040597158066161003611797570112563231307242842426600132620304237097277369750027657236989681871209292918038167653713171662206748486187603685769960217472188815856344584345337456003775673728155393873484556768285725034116415023285293625812188435921782290347156986096897658451036280288147038987183922117260977121097565530274422056478682157476790446865250381708416120304473564521276070196363638490098892497723205726278280168644874143914420803453838119867143584419725010666872093614975231287101223703436357867639247882792331412880845380004715452069616613437779044537434140708957453510723103075020935477103976988148054763244353149704169350674852658816172232794313569420858754531053829724763008788482846464432216068169025114948176030979945479761687475351555655143122221048526759793822879192838375437279868037042158175283066096940882778583369587928297578708279161415310374188714534025903581252951856426235045470335614900739772295982882230143121980440430514970328387024498320195478332672956835819645018548929594668860755859963578726757750015498245360015965172500480233418645805116447565556167270474915591869019007525676254516446246995103887779740126632574142992772606546121273946269565736112265416205754080752665259368547897051135815601697866335899490700658402721340118310385157681440757515704882696246919984794633652188960205537272604073528173203369678136653441827702380707603192761969182781263019818354664681783341930224001037005062768625425278958440134801668376104024537436921763619764346583516552158755887752682725735109697749939972569782388848741227673090739269017732343270359640018965918900616279818511517958991828622965669966189590881764055533344265419848193308574588659735842767685259797363427114981633509002125716020442073630280968310901123434695220720147822859251830111771544822339238090083653460583963154078238849892520)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [15209739850620408682285936955627833637412155036,5397281291516832871669747691206351211077643937,419654487516093361737487017434375260366774929298641830137049526020,3525801946881099906468214353700,419654487050187768685566059974529006368450481935945701253074530269,3437809559924031519595013685975195794615131306833708146135694754066429,309513495017317664118583294,309513495017282452097380351]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 16552298946017562514983511194468949870914847642900832323708829283088237336724097998500927390914740213266021813661416920958360174145705581800129388120911885651296968625387238483046788310943143847256200521079875966566537584237728506966364126190863253964350331314012432505459935968131186021781455091320486625872936790056284516648261394549102512614374634968794508305648797297876754653128933724359979683641856803262703337098795173213131617601308136973264373816866837926159548092648125770235504910193665460274524568955216769049206402552416895694112401057238422103325414430777585025744200168630132713610642297643351305787847581825941997487626070784377902246120206269700710499377553103352407243027834024109040123674037733348788887825122989573070053272718731834972981610873777614406710637006959639075233054297400902710481626368341465122611755758344361183931797756113081027628953259650782179371971144616505447733064410740131950367982152958809481005963504905413549184583493531391303216237817845514874116798764785128160397424222402781862246184043801933562484773678609627383707308305185812018562146904380172937820935414991880206696696463985832783199023155676209431400885818001791435858300323839226407516279122138250418514158768246565426777967707274605593302405651655339437451494753547241692068929375368263434567400385785784193612286939452514739998312068137168375320523050085992893955473069081254638901688537440948277276797849004663780517150516635585372835919093471388906752910887504720544970777713192021907663446945116206249307457510392808836434014066027142208489068213711258518383985582794863163866289487779160214701017776419511521897876378685407131641032029321168106277945299821251552326409964018557427307762079997011670371357378518170947133655620925129226893829196814524433818066096399789921619689922096145836289770261857625111975838463732593117709713482910619033373495919909317622497816751820522620786744918661450811219440669232489924380077670224299378765502354864706695658376471330475607157017177903548548254367613869416613119941176284837806883790966399074391700020769337509279157200397182324225616191250021318442559471964387165496665757730128193587427807538733274730802844680482527743989164095377633666915736515204538942478861629937650505469931938320446003041934262735829820443833502091866887202774905761581241679496823337237906580137939642063702118819799473014963365831451080450669126644695494744673769166606843625294976483541967646282082967151190262039159591891164425820673935478154912793088442858558543861677681156556156189667177076059695450328819379839774272851126101665960223197892251166162273392743156190631631724768799178310072209661008685144881941718693593103930938476555875135231747832672194476323693817479677762657044145706106400366988506145884461)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [20771713134086034446171294494175353,35274444560822589337723,2416730996873926539914798477462,3603145814046978209,3723878398533872664346716024996,309520579431803472500273318,37635916048028336599224,143573987109859426783292477270082629819,6253339157256301297211544967765951857973764738089121624258,3260969004756775107,295005056854177621121872075,37635663806857926160589,37635807867068273144014,6277865081356184566142751337950961747344009166211897372888,20771713134083672740419935598293213,36011359356102146699494,2228553225847157128276899803367,261158970827684766871892210,5517630535909938083198826454054554396179700623822472261890,261154690570570116933529861,252570844993723508733944868938359681288,11374605215990840502853081248421217295131259150,2535592584787088904004961874197,85080409327709419738482046385229803802,401548312415811247080607864284368021166755283802603428242520158493,10142403241435730969096997116260682,275160580959274943604685319674408874350,137392573279148135108542838493700581331660932133243,1388501613280131897320932769589265196331392,3451292826074526781696164640812936020567034922043017038925796273697253,10036538716708847370642494444669179488984805875,146889511369394916912506330647872025076,20771713103860527412232169717477881,20771713129248412454085742837117435,6253297250523416241548708562023835954598385213668497469951]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 19151829765003832652626466003849410265155041932489653645704982124337593158469657176594616151518548023279027413720952795563803540172323522070290051640441904197624441322413418202339644602693311279285287437135965232816302079137287743088216815556472768514264147894287841271024078238028867002925792161826024273976970832168020600743396139550676369643386182779881151651563611333091066036015901500682424680951142023148487707257322865402147976286628609770652144070364016868609623954662703095981853681189072421070223373083820934929877956816640398078460170104575767070667916613826167864105649475811199812582953224082590897548517828080505307299904354156784038520393866649933163462315249832578928106813336382920214404886346513411695380637002787060104941417403627571442133248828354538142468356331628067587688639015250091691005383422309030933783851475792538438708914455901256542795993321379158550268505305864610622486969760053319770727645114407743787563007287487610964302799039604806710168879964481900516679663139499542264570476731426422774254150678755536856102816503062755996530450425151231477547008632609661547764222341489679669488545102707160614606208997914791805509823038483774728447672614206968459886120543276134315311133157530711815321169996782021974438375850141141615228339206087462146937058320767168887384782119072355718245050074538839326755455276145715969249619028629733914969990285298807090920539288812594781212840663725578319263301295523888158877765411684164128442443544731768032106129154770815488767673740375148422432539064590317947778553765609965713851187464042267363855921426446992189878498542170605171493111016379271209313254052722147983992328140061446517717583458620333759807452891206406438938559152736759705534088312224552981262537929703898777049236887838156654411560461111459879173837181798956178260952784101521596087470475585397461228535431381265807310039315525550189924682347998918870823734187339059627919894705737572196173031157592610163279681017434817233561943829394433105412009801275929025274259469357458105389524026279049403509957820173894091999887070765879474263701474812269201507018892006060014875129195709756921534023527018010914219573347848524795713774908785632435426389633612915530674045091056215329332061775492240137146900719859261632275609924988193148787280960159655378126893594944987775091561162958929688986463252081228956798895995910169847714649815247397042357309977900112335772292371987156744146032815092847050215161632251578667022513360779060547081962716899508650666551209525574268248184965447211254328841871732851646210806555350462701124675541476335068234399438947622380806254591692638489084846700216945362232848542164803120808875628300483746878643559649526542800753847258683872163729176915942472107077065667125972149584256467763386585304084226043064342912933775525348402221075070538322016344604136625193016039065154209899596786180847054527100644628045)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [754355902382684385412054052418853101335654373309690474,15482480807717672524053730647633880435937986560039053192665157580115025927429723140732,2525686645587860659281306333823,2525686645587860679074663117440,2810389112850199169,1393966071437825365387176421834016080835304,3773395991840173693419877053161,3377386961038708142478320349950,957895584603745436556448337924702371460187154923107127,308311358410295443220345656,27585225991437814779633172836823865,27585225991437814761618774327341882,170161873994446093104884662605880505151,231612340889211072662130382096728422447905934910422628937420058901343704855446,35569538438201992590231,37635880019229707383705,308310620360366526753682331,170161873835960750757325718839895241631,170161874004320596100137436226176136096,3333000207026238370,295011697790203145453450149,3763492480381300689676313408425,4100212171066924124448875197354,231612340889211071657426305505051686908173623910679928156974690397774118269868,4594197233455870893,231612340889211072862997637629102206890651196453067954252695433124192809268143,127330230831248145015192239977205967534712084262618442598178826129737292783660768289764298,309522645683371894986716108,58441194852920746947533,162181069709958823165982806009686143950,2416724947079145512409830962136,84369642360467171517422278235083732143950259862784110381315048,15543241085455704929100348260810703422195948201446719228860921188947788671459879891967]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2184866975673122384783429411770184193157626147859561122223567776821843970707144147978305878092999634533646990771236597126890899538633842072563518352217486635609063008083358433658279713054304749462591101277507674799546317706050859336648578897466487293632532771799321428229351234729873937355308794766929455652348907911280595678952428625640354830149833679091833130419431923798303643758587114277404156098478940392040651500070463082953473045380909511868811922555921734533075209586254520385326245958437653329825253119178471625127538949248267437670187865364666871748912687674452156496932578143962950456444735940600596568150587757580086410619678743351141094373254694958334611612739763622505438124412668279508440484662273788213397332438838116784110430988267763283949604366391980051877134207702787773131603563068605548068171906598658735435324158277557251306559773511280699617390457870011364893356638295335137883189808733858812059650857293961020176101198877967944614477280106126907442362022413544238081952894865631079122924105346575799503440052402696737510004065924820491523238518505596985856082391865879375175248296456217968022369436332660855961604574753001723757154586990029515076418628579369471641492226255818468738046699402113090948388439095750810987243684840016862554353105268458748378244145255326969084867974647705684329949151684108942687113618634879393988672138396988161853106016623704032729351869200994402773053773435772434706162624383899391548183125108109183513545272388830100348958303342678981136961899754813951953720406982537984332370796435674486017310196364610309552946493364955386881502333858556375496791529106949390352239418325363781312335854682269186815120843909766470044827707676867670842658362494686404386440153163051115472960522122238797737562887702548069135398318515234804780605212777481170174473836176813063768574556305304758051982784235290593798911010437184963086213975405340480215676006450409574169568722260888540823694467595233791377820727218157256797588403115810519410404802299034075390102483770453926595307556488643644795421291263161544744526018299152018993558433922657245418195283954906008786925231237731279597133185881070351851260129888035781860511055057888629115916251265143718157280976893833885358026352883631034021298662177838746176885551698716084863345066590966254488799776309092773548916429028151079026192735044645400199952225763432899963217594715104935397619653904105107423513185626785662011160235847922556238832124657327935204835308359389658418670824743509483930026728368336082377073370512251128111780052958543491417100833054822253603668307856787002119441810006728187243143939937403289321486188379939021504822018243969468526466509711264576975661770945213291026760901227419229350728831310657715621528310178056161590658437208051003536340612782598376517119072376295013038155781111034204690952372548)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [295011108016880720856888376,295010370147117771401081915,2535609512847940792173610349630,250569863037253999955964889059222500415,3773381483992360453135567303748,3451292826074526781696160938851110804266249368920167157001134828303431,309520136169443359844512841,308311358410288846150579279,89161234958932730654191904971425666479394146497618,37635699906023689303124,28272990799936128412753033696434847272523791624059678250506347716278367486,1393966071762264641311226637231107669406996,68333409204993591865947891653189388019452130243883,344690553048507643490771229190345007144766310383805683890953662676049732973909,3083080196195222584305962394593409269168049309170874699246299069824862032959092082,851195968728356029918745833635527076819940068127436036501059882405303094724246005062358017054615227479443,3387244546008696476932430706070,1897368296674845040563472977798936515886515155882247034552906971905454618458600931,15543241090885778233683318418990703877489549070899894662524285264385271042478879847926,343799290412916978192280776893523103556902932359233618752748604868264877503993,124239058466946758735945223899983920725759326467583]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2518160728789727590345187427853120859374418775622867570388761918382781962536902963525973573825358856658953095602786918312671270946175630553249447629267023045999553919479475806103472974142408806475621544982729165607013739162367486470740730653951226796838535660943105999363522122243298629216953872989832002537860603640714397521113399812571532517605010790904516909335772086445015043585944846332886487492748421115991073715471211546982208310032936435229732013382118767805343521159886339797536563466970422835196991170678577199574698396840564451138054224425500514093754229052306587042356047415931486645867120092355345182477234505298495705850521346367714080965410024778580961928566740788205971390029945546242290883355978257338465879402115787372511136842798013922996767802257650653706797954735587748195295114152614666179410337662763672386695970855329969917548920381084156195446824920301857802073196446121738200332620493994317601122857914601215114441688222118784760719558941229095905395418788596253464816155475797581065422906808486617653189159646857834913437092008353471365516716866635994278158837328499984600228668489039056984240078430209642209438819315269791049339072210623916873972649228650382183202170314693632270265232410631882765262710522529705783237313813452806835049183977938586275800969856216660806289726711094227153968093556044173958672399765940130277409597522690991015286253328059598976086783400920254287883999666250358399429973404484071165597534931815022774196114748408394511706545725886347842358085577506123160190018457271177184192720502618055136965591816182889570429407772706304357261957657498741105168730074388738694386151305583359782932563041510998451940067773184704674043421962285055763606726534717817370213688836667162790209599899574200040242535886317913609203178503122773705712796710690309388136261650131946511121975627200831127518492271795548097921042880553813642470855367864090283327492139935696920975118154278800455422964585069298281425886808532112820344626980568416604843090472825142096428155487386171462431022974851459952255100338990873245240641402968486564533841854286437320788469281211980890578367463173185221794807626418856441868371076169142484866181007254882631116228419287058755195405704676186111359004065244967682817879918060756958974390001897828379802745062751454248353067660210797555726759187025113778841344707513994691355738643015986763988329573927642148818162234234388410157946650844894762916467737580526076887032045353680785548102940542623153557195416836463165349245235602403815415747675553753657320705418237650942315530273167017223211449740938118209036347302265124437552755139671329685690396614029269126881763458011796674584680545700178004516369148703146549752277047373690010530031042272267699398370039764611453096689039006776345821823884016507833026702721249446318)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451292822257828175383426738852147014411501512446781187900957238900503,419652880112143506773179311280832270998873274447932814865715050270,28883300214535773545686455465162528,275160580959274942571667651546674280229,3367337157157936372267916506996,272039155990419852456081270,3525801946881099906468215404450,70000534785044465545080823269151867338333181115915674328550519824035706701122260027748405334987913174,315254382355306988267202315560779894134077580804218251625364607093477497623879717128736420911144977251647139696752639]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 6737049252613493068795359497147328993323876843703789017756117783406347279726031700744936905345842369636366181794048424442343173603432494419063561434493831538158063344218066287520330226115161764572973277673785451156260661873470011052543914154850011580962274330475554469947307806938616422675885366642492572684990433264629486413129206683229155141473221085168215779760828714388217328737698362307404487938267472971928266883431956213448365706038082855851420940390167682708403132567723894810687926870809980861764956878969409587236865633415299290552711974758635967707923400292890030742450600314334370223994645146680777500187033691634854470057734211641904738258530347676190516712693133651046593063598241746360302620779836786929071436861311625244125140400881444933446109883497998695370210198595606997867187313367772828966024132299914557992130358117696910799166694971645655913029881592615897414148695909790230186409149899902536530017113841740210839420145119691247869260495237167855945367887266317614061124551899911909069208321877989100752104279211400892268200994641336463719173896661881124504694555305945057850162670111821391284457421086272721224457152347299645566421222826351156711755082415055634012507069932831043966666067059486264993293465298691034221469163235635911701447713216523938389913373711068268103275527407611975966801664903020140214709746646443184989907502017250600183307544697989271930130715378493351617904446777644846949066084635696402025626790079292666052833455308936084633439648375347166468840227086020297734012017686041805206682120546419529479145533946439428297176938802543067214489651978436604652174501358852799236122365228834174643726143479856164003979360635121391900955358865331919563490644947834097941740658845772857251856693283593415088676205519891998876018327984849018120880437798994523877769844067381565565350544646970192151726007578514034304283548273683015116601812295871459120451915121384342852663154353232070721226691561702358426841648599396618615851618917947556556524913602375753391744434415499760201811912593925672007055555536424292814252212726987559429877811733360647798924891712824790833019771723854539224906538109411327497867018822702473605039298034318038654090604547219693552270611455599182452725791754677095403263579814818463310980720503979982890132409387327612725060249098515161598404617242574204006752473464935947645367043760428078883215198807313804314673590120499902658264455357284303788131561096340411251705915924781288463664483439258249853254876328884127665714534922252550327487304691706408719016693956213914469962206396566898013798865036314111230178664922568295473649938742049813501157742908277721443607047741860990183427003022473046530342789802412169453583853846834546916302460719514458985004026104759120995793385418408332568937843525069220157680911330)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3763488852275532122107911190646,309521760077484973330577569,1290433822012900027748731151259301368969385,421300393342020040936791551978512360298444038868629451076213553475,691195078513733810633897800689387654422647931349475066992523032909,24849252798051391402430733434810026820240208026999450921316976453700696405,3437763483385798708210850668303503508679695420438303509328443669100944,5517630546505467858773873224170163827869650945871112714651,14571684293200659119877708805882746191464438067191770980079824547654649352145499994544,28383014327474626359926215703578631837383721317173802375117431613469899198,28162252819000807674735863520031302205725001654222708490669856776708569578,673538883778155733933437276586771028418717333881502191,167493113261079051193628032943840442870,82219369806880234553461669142897128134830392752639]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 104390411302953725120750819315714306412735436870444434764875788877842664227605584551376281168379542301496684424980931384605809269585212638386253292564184955367145925286167142349322725014484118529667419176210082455766478635544050896821654717478218689832052237297472666996095999084005204910188104550293417787481929900572739530272131400541096871262050789158520067579216548673965701158434823065236504550615925879597438344070240432586066961574499458158669705674730815796123469082381200209357471115614179478388660374170379611567507226985835560213797363655995621540401027836225713233239930585639376521685965419632889760102138644662482859337136829828213423812493602646108127672200415939582912715772407957616115396099119981299380418414044888402966572777911167440856353402139901659400362135371778812109223090919836463138315209570166647271269586799086041625314987567397077406028354414994808823006267357298004562208732822971182493107532858124454052895032727324171077659937072700219801258141566839650117678189508633932640287424005527170293338655127543169396553319457139587628158426122610322057074897565335285134547359711383411314203239850912499450269361651995237868368117226773296905658158317999017910628641281464677924027807431229087087093244414086996682228957494538180562288179768544004286154195626132283059391886400641928569165254046095702011858245266653062062860708061255902603333723552963441109448545375763764487376718475560514112369414296763615148318593287545814733123344605960423899941271947774289048232299121369014435682200978355079759419396168466285082785599889371714029807025416140185706644631722486903313134829453775801621189094963661417520975047602039174555500748869292220709057515567359581374789809198442363387056448029434794935784879198702444630607175889546634100424021028297675595989307209344119298334110180476525725598607802008124303848965419960980147159950729204844963190307437432924056345030393864004371115525817717803365031012853362088794454628431750253675728668744631931145412161250666145079274833714794334428829612564231093000715904519476645499215074614329180164798162230881669294038959523268083778808374076473755039951424865046833418030423480378586300424032642400502492258924479951808069892787970225483919969031626452357468559402518901504123300912835015849509418852886173272316546346040135048724394598970891125587875396163970093778786471924679719824209449542380313941041471415589376462119861246789942381951506962780544731920857007224888171415351624940504707845541452918637406102775141247214462812055258506380833917367561975836726739384084981237255865518539304562424126235229415932359381640587633419655302197996926298626599313416879675389338900963592341007394653947475321859252985002778022087698721666362121615945932256140792869679662764870135630003144485119694794911115189567680)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3397354828373543553939303439249015820029286486966197521197041328994826,3289483775309614729994954834429863721736191543440146367595242311432729,2416677796463207175065404619294,252568654493521373645191966818897377827,272041074794409155326163493,236615970878133726837543396001729264167,696981374021653712680776631060791145675305,2179001774795802811204803115710,28162333710361148906763267141783997451073017211677805463889842637732199238,2047282292328552606456527005912323101604688,308309292032646025866492754,16950417572040057576789808327208887007385369449,3621195402294606698,661566263658693110365322996757351424641196974902492031,230705837755278532849129712754751418332873037506904123058373313465429388311540,1667605126526036790910676534892090991570285300497966386716163707000911295338920959]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 222916480781390350227809418349059610983184747001813935027160970093285024764484512665245509615997662497176518184501175508236874437613252672053554213755889820245919420070742047033844564459681290171986817656206769353642619971159641403183035606583369442945627363699376475620574830871676538839621399396363796580419972422124675112020174612802488749544526236079375704476750469218328956927167051436688919372848683810921368404834868231408645241895630655315396729479578780521215992748508538907237299666995723036842123913924136418297566820671214391708572784838499182419092588838797087838438044732276490252276376257121127036027398825342657543292000311552330242190674310448210613381579306389597845045660410222265988707119127011846407111845986823325854619946260007179444835835350637725435466754880667549796084936898775249807958425157676894773210776901354263708413227269944245885425281606198132003134024473573872737720623067333249187835730668193948105800994206957321977928618264315355361668944577535134143644228445919979314025580165907193242862300550889653294364103407010451982254033919587519591200899371385670074373382549441950832897316664068166933535376630604886418869773992922876567066445135021693929867301941465605659985108813232449055027564467019949635466334495818236019713211355246987174210919765620119506137056059802419095004070641669653243069054128657735215736777635207647797450733766403545931027928554141047768502599244654897793118616347027508214672292944776752563772419581952379364512139131646342130355316809184654829164252420994712752326579224742262864185097470224798031269866276170762120776933034890284013595447780499208357018226987239743587927925104173080198184346048543523585570946030250232714763236156927054852404742940176698543060825254990619130703288266974272461830994289168572766578655256609722443585348205679878197966744305979843140410058180536542430671711881682301851756076217072733138414002550556287544383956577140561074021488005948874476659058490603007210743750053465505363260494898972032325403291369115043947075427964806167452671504558613749558450356124832741089732539480873066370247752218253803481425576865306329003673506216549825400206610055073386622988999266541569922562894420765142232836115478714351793521828886039907536442058177848418977768294333775025057628732177270941967904405668659762549765848778835541563635611344216031008790853650950222091541060687720381195840077991905394032335799446626409756323785382973831481259361891617369486601082106677223197407636023995987363303312649774289636144267603309490411558773337917585805478501461306579559731219881115404393896419698117878442514254756421139592730217540415509455952875735207984118621178740448538726423562176355507442353687150898589845153169566928559066316259999366106076753854766363256204261083133206651395676296898023076)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [327668424522753,2684411477176925187,261151591571659518334745604,265991279761195515935079434,17850105204286952136353837123189773,1039000259016229631735865695609485988991017416063404133462681467345687463147508870361924123685,29856974738309073029393002677156978,295010369138117904313531516,696981374021623998492318399273165942963329,3437784876753069934907625383518554375459102186415876609228716843875543,127827129220007209756102225497732961129563135812839291244484556287752301612271566753774813,1889942222118124795939106535602590785489016072044227393645359040409231966752357611,121361441368284760179981868211060458244477491385554812645931705365203079290650705017322734,5517630546507028910937770367790071328148736331176531344625,2525685437252084528058115996921,20690543876752105810274801710054651,36602664210315654479262,281711595204945775912861089,1889942222118205710339526736890185597971498690188084230365449821946109903702736371,265991279526981916695608820,1548330378579830581350798713496445432919754195083795005176635409681842434336052935565062192639]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 783587284642232170872911196509100202260295606337147992287355746501563877478956176733034097620891865537174712129088825081476798076375671222654253373986797471558242247292872214353227072695529518397379560357947050190961535081434014590719691707507193778993680662752937987435780907881410514746649675378445876277465725385193165200729752858252414465311325861184497984755618340210647029763204147602921387549263099385015163410067927524469833682181997984001043135181184698817557022218920805358340184726430400460807274541830155365264372102919401419120479552266432189549489903693854096730619991327702204504139744158231915230751706988411245971926952905245807865676721879134156621089439729386715140688539198365178528320375350452071535884646180320101690936455313235543628856423432663149389397584038573103008346034638147689525549631643047287307016014837642688891572803303520919968594668057045801367383603156984097761979566807273789430929197404411899414896644591627092706556365036158622071737625689961852057788989564935915532457654301102227299301603880341252240986711494310612398334889451919338340137891787623883916637408065148124332110521015148766324402727812574906722821937758254611757468348504762881335334849730418910528224289167461879331473350218076868877162326500773504162098531621532947697424873436702532414614298826221713135852617859724552504309820217614110394129513018095063224683009873128273910782573208227672730852663460331660026594939322868499605422248741550456843056281241795624786887358174389440700382670773735514085664038620565150547353155442304033159188602201491495479136568381831016191196783108977554343763756247143780237427200115956453816686675091192818135025503898501457410132479637074051693639928657828753939104527330211930411647385681588581761858011285363176227400526192913847051358887239538603226888048981278858225471398704269113702153846534699792714171615784494851592729608458303327474851371505560517035438583520815075291508688512328686450287139311923227220841084666934576477118541806791814664422326417071072364450713154547272253356460510189568052228984635810495737876584491176238387589016954220476727574241541619726243231944673343072778233774797829019089743833380873022848834754830177547731360988710109283456281071869189472514662706877643397842738936619155027679465429724440007460175007968085286002362251695143534071649168514679781162800330323490870872746892865549141814335360137524231275655958913449074173775770576827897333649362504739509428215359421400916146566903880827706893273114497825174373313668831542066879428716539034926452812486143115266538423443604869010387945190174143189418117314211437279645034900343709161129422429221898798127088369863370942024719600047219900736375497766945552159533152109350636718766501172179076844329827691262106596259902100178056045058848258526974)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3050424501049752422387882278538,299847991454552811915329163,265987294813891301225676428,151273627123537619163955136656000814971365221252925,3437784875346778394973146085371217403688672439896781149665136979623825,28162333698840808611464366095274752823967491523139955541763509944221581267,297428516934256610372698068,537600261892643047844767648058012742703910970325527200127507015438405185259626148452802099807036324855794,3653852538986819089108832329654926385574715253939585564671]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 2063849651269552373830169882515026185797223395495755752609047520169545143779031954976228143660439742630406128707036988470265088409977314140941154106329199671152563285112766705142438132759930279701507041482066011697414983373186767976146942383231273595839685223878028355632078279915568698208064009443006092767306960838961004868955860802647218129791989687970065722989605726885166499042500943299914931453235540501032429303308156344038905410588404139110592817734182538631858266826692166890609832935802161464116684182625908042086953033077486117306115945222362774136400456698769196145565381279570696071628933249962708809767269265681046194276234099194828293897256602109882108247649126151057602316327112990394269216921592140128345722309099852479582757844494505581106009632781190300942972634958691731594279616536750827297122915569292385727324197685179134559831012260858832429642178155264538598194915889538184206649341721639603977507995795241125423656685880917427846457634417840773832580672611651711515786419699844008274328035352510932233483878843983712577480834033534751110898735989795853243251757727945243089248820230521012797709205614453395997874393973738503443455062870380548600515780599991237860739970179635313347703680285015715873329958311614241279915771452127802410408186923019611486660577571900127076369606150944133787112787883895215953024973784654179446518453520070904983512734467972384544344498422111450961821337735461803896359965582423482301458168838766037014531101872962705227889937784464319104461686918749222639149910794583213762831509550266951618351461111637975761784123429306136252767214797863247938484255065312755605532944550901515101658635482022443133072141764634125067974874272258122358154671143023323911400628950602079844857331324048764219883192801795613277668473386696139678580569324625382816717966829544595708223645677788177588004732838725078658681523716991358978959662367704394043883051000013126163834690071981629767245692873724411845079350923418587313177603707239847380081788270530356185623243015445955997888621986059612485120882094337725397429370944991888039884015269020877916356967368232378288875769821756997875705566502147602827986287780994940999320129742925698297536470345991023091854403309011998382797017421134942648110441266703487356705444066273215509795777829078719034059302157092776395696053844797786080806569520804129544697216880739015453139088889693354143963867023388317170362753096281225856469584925367626991039057808095982342661786146935771469370641557677850351762110622888675177420187113742440743025926115521534463388869790219768180082719755056954228534922690653885257014965796667070462524260137900602627584371661896139589774020729207602353726617077248956511672254319212365831377157411910226630738971612)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [419651474041354784540301056126508784822930943321634082778089930832,1026790477939190596678750709684280771176835573017127174742596958880603007980704727030084812934,3405101791461589227,13738544065498457930364320006780606677332410608,3723965442225992714942181818615,332092512813304,433248119996665,419648862644433228820462011468863824860627092680592948615448772862,419648862644433220411832191769440968261677110052270055965044392255,3437763481979139408271832790130211079495275083270022642686741847359880,37192869922289237246346,37192617700917553021324,45941461447719971708499177968274669393182047930414289243198064229255102946,272040188702045547884986851,10385792154261403776670171677901285,1252388665944710725471565893497861246730730,28383014327474626237146954611198760688907440882381368147188510014696473071,661566263658731222655032139757717259121210248329576948,83567080596672246945791935094614563303181993980298848105939448,2047280958557069289356041803079240921432575]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 43364571585774482508918589275375284520827127460968355604586637669580990066116343126037152167214233332900109894935667658533427416139345742505815734812001936106477014692573842184632388605932792488903217042732460777906867888422129601733265370330508886505630485206742417773976071426618350021615816648969411239277028604072540872367249200179445189216940167595191514511607758125592327963498125328945103560928328623680272867932002802405739155462577271642221754406441172616594035066178185626245748475272584275113687040619314227975962969917058823384755753488157765474227641022914661652979104643095976934046421699971640422161430439349118746488895551868234780163730232656310910393644034969480098952143969353263562905845491359426204007428538125304010980358594075985534349885066698024477015007005888478864739883265377714912195634513288067870893810769369650693158162351144516584371745659098523386367754510436048328890229003776646932032252358146165448074753785761262418559395867626848228713232035514347050977987857748380331344300952384906297083744749767102382053572577532120708789028675073034317625146659583131991311949412337913440475093646584550326387040822619271518388631345191041125270026686877550617931419375927781001328457403839889910643239994134435114798100583470614390076847668035466209465442858577302075903351811898445929421845811770387501045029652226467332351788842871347996189511269399258205612430174953841311676028699232781195332324515478513855686368661416730517082348352121155340225945280426649577058167112067612796561041098245889576612391273307456339102538413607275031004671265150442037628566149450985181313740162821825734118241138089838056412403052874342121963176600896506148846004491086822626647188850090384200167999827462636973558919031262586743107551790553534721722552203641509621869028443347748654728224398890273751079894714493045501429262092711633142697094920126996764514641552929855196395568375934076088715911386140112275098446492899670908976444862924935145729740205924266027820873264054586716786937056297384830381086479138411322595691193356916638667041478815441762584611023993149706571627568525008156287864810792824929103644552670602199632743967497408321618510501764991596860084565605842492418266063413110131730002887600504184630975643792584720854782418053723601594573721983492662998945756037809066113279371483325735606702932056909647111810929340547174700035692907077477352262212895724076807814588257992612934971153428525340889693820853941281569260188972365180595454569255903391417556592961118103301587532777585018752945106235255981589100016767706460879059055664075011741581762389950868936723547200017246048075940653259781407310487046107597741240744750474869532049674241265906947540470778157839663451647517650669547222071297865939926897896892007812926206669087873508185345982095714707837949)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51226667791294145119441243830631022863657266433006058969645769,208709485307637860243042913879870751481,230704401976339062336984559303539073027538356946705012322692548577101661487955,419648862546344493080880996933236660370469280892730557058290697071,230706168944738427942861768994999489235562903574692294775383482937982056547196,33208084960996975362942,230706168944738427943082436368205375708429850546835389816124749438015659721629,35569466310229545763742,20771713130459698934467073844200353,230704401976339072983611185497641831769395885777562457110282767045068893340654,2582563900404981577659748628879814999198974415900818098675553657206033467733708097847807496140929730477689269061635163135]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 216368703557235733739395708964986139625494411503288510023195586180234709655965335614852231249280405298315395185981886088326602873890709962990947767943123038130551531303726293488424524409917865062126845639194183481559822295715716347010672488156204588307859056611757062695880660171767172442359189544783465122838110806017030033220443896707633497444291667594471485667094650497235732444704765654416923057517159432208200434210392641882407900590377782980940643518413271934183361819206535216841721212719955184640855413175858822378742130740736761853793449626317377549161004692979425958282507859586387822322696586945033983268330530181014558161043530337207038727973667849406293101305991524946463199002239422823405213608953906213428977596570926539081141754631100051002878217164056343118201330549151853160813141342991144011148594749177863034585788877373495111260401899156315779775521522263756009287690000362989247223747297058729943811470222846882203843308686831847360713770813618398317613926768054113736169012936935667895287515300425416306280358350450239490335312073293529535708495824459355486743513111440023571658886793166159410890266547880619627521015066676481181038783515970871544307078721481430418679539641026863145973078966891845395390797433707901634331579943749030526337502302557189269356523938532236972599055980474238082169184636772411561640895050599333849953216346627434811172868145659402466867218330641638673113653850969788708884195823882630615361919810644713016636332565897664906370252381266252571733479448117401465480754387730087518136726969919350723707348376218221670708003659462845287599098439748713475373708315832493291192331171701200379026578537893348879789111900948947315514671705023707892359399731814446963030439202422124601175925844469762944638329761175733780474549367639382617205191630514587522228681716107080129667049269955033038718472437682405006248841152499880470546456294291969431426897752352929224858024661501494508748255000749740908060009751400937040529770161449696279701343157487153349469473033738132443209436486878300105812376333349493388043354558604901557421556875831970872004575190836407727386583413459818214244306843880290742001502971745279133943176528369850345038338953494200190025488557298243867927984862331060337305903913310246069880254115542622854397219196256745086913653032879216663136197977203866849330316606262484978175401140024628896436233416889237512532643652911497508652737031988009930373879239847114386771276620633704047861120767927500377889685702765791110856933580486377679040255843712639565661115210351853353994388494218734417068199013343136411853099924468750196787823601767178662529810143564596819077327771065708671137186524472554481293231561807654433387505145642615032619192628032246252447442940610783499771988356893508)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [419648862546344500388701481143450516969039332743774387202947171545,464029343237338,464016995140827,3801475731665143004,36011575443127452583135,3909335605877949666,3909313611885724901,295010368921859365391844584,3909388382436476139,3909388382434510062,3909388385120896241,481642735682802,3909335605878342901,4017487970317321463,2720464469087765754,543190959211772,3909313615106950398,3909335605876376833,4017688096197526786,3549128999011894532,30108635386924524422407,45941003082534824581178125067225321125584455980032297308494924236110054666,327677014590732,398126569092080754440498303697884601365105918284547343,538792912635153,464029343171858,538793987556627,4197618765567116566,3332927621004281111,3909388381899212056,3909388382436082970,3909388378676413724,295010370038993982719673629,295010370147111172987045150,261158675986180504375543071,309521317409705596817261856,253900693057180352771147041,3404994012745975076,551988125058342,309521021829217316309452073,309521021829358071515530538,393660598142251,2792522055609632045,3404848873453012271,3404862071351166258,3404848875600495925,3404994012746761527,26861179837974454256954,26861179837989486839101,340889142707518,464034445018431,3188794843964261697,1822441184408178196353467172164,3404994014356587847,4629973125887444298,3404994014357374285,4629964329794422096,4629973128034927954,227298716170479831587112278,2900529283439936857,2900529283439543644,4630107279459370333,1584749446703605406305039697249,2900458905031951716,3332927624225506662,3332804475701970279,3404862067592545641,3188689285478368619,3404862069740029294,3333066162691523952,2416674169685748197033971172723,3333066177724302709,3333066162690606455,3332927624226424186,26946952265777174287394177855667832772745382962066862166915274393430148480,4629977526081439107,3404862071350642054,3404994014357570953,3404862071351428492,4629977526083011983,4629977527155180946,4629977527156229525,4629977523933955479,4629977523935004057,543192569824666,543192570938779,551988661929373,543220756858270,3441027209423046049,222465965343991384744150434,261155133526670053709989283,295005647204097173703247268,27747218096864454395301,295005056800169633320158630,37783111678449780802983,309521317409705588227327400,229723652944902799149254057,20771604159083880686265386021045676,309517479982482315373725101,309521907705524752689808814,309521907705524744099874223,309517775202462693835425200,309517775202445088764478897,309517775130387494726550962,37783219778036588037555,309521907741557939702285748,309521907741557948292220341,309513052187373504032687542,309513052259448690256659895,309513052259448694551627192,309513052259431098070615481,309512757039468324679861690,3404994008987878845,3981597723841152446,3404994011135362496,3405128185109562817,3405128180814595522,3404835679313479109,27893656907024627025351,265987294922175630145373640,265991427100947726281360841,212794558642941571084338634,265991427100947728428844491,251482546378114711788471756,262354761052225871796815313,17525487604537522976166258582242771,267204780931709796950394326,267204780931648221076178393,30108635455098540312027,552017923556828,552013628589533,552013628655070,552017923622367,552017921394144,4522104459341284833,285334240503034159461451234,4269929250501969379,4269929247278515685,4269929250499741159,4305958048057804265,4233759698275681770,295012584026615990945007083,4630221644776752620,4269863279804302830,4269685155697149424,4269863279802074610,4269863276580849140,286545526587043738820199928,4269924866682537465,286549955228785302863791612,4269775323435255293,286549955228888660178421247]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 14189678139359290791672723498056737139961842071272738042096516259330515770961569169650783751926224456133658698736014578892501280024178694348157636872332310979035098045765123687580993920545568011658170120262969022697998255765288687198844203855348677643777911896880140107466749117903039699334550739016557668254059455975140008181652923483652955578350757728077043563922157511421047650899431161449914344551917871424643966803410125046357299165571823641840539161840611497171634159242799393470021065262083128240524640234630457694637793424332674478170311062756632507943173755477721476983019945061235836966718277364710355048011864583445223818303187259224941958333042605028215626979508392861074820260420842147989084872040393397852672683446543565446179048976993360969002782346294748695603687274735743984949042069254293054371713835439762409528967882778318511887082358508683882638940212861860102158816312644328389835694008555115465078939373759720747171332536067441364835464466726701712688433966345200572211330320679650583856003392563501820528484261849016608434335327619737122552342865153913138036381121198106751976617231377070590625964578861894149270068935634934671375119231658180535787409338936843119919214815550111059466594296800342787889503023982584329364046163925585532418415668128518143932664010109684340786265000445519671376243507849438344160966426272780240516074603260426274877459936613438095162292884945690498652288780522519839886573898570689131509184966812574078433246304247487636826416963939388039345328095105499843497078368276368557628244725549997470454323302706816701092338177646694345789971711745599377403294029180990368881300721842164858904945662359070622907053955156953118033080736335233564434257403133472391741721099364460637565074756299999267739801378733145429657026082663926136823849573544156865737510789118309722866770140167770596805839152887557627473124121512746911085393043888810238941357730667767957598770882136296428364208986253057118480533432954431783871896473474828766024295445876063545725569531641439243952481732273600444480641372656255074331597100599450925050887502547134062015473129010501128109940874488085628572588520843755406677744882634735873269022814212891367386452972780338193547180593921124290386675116620894327037353438324690365918428948949744959074455158323620715289581406246837889884830552531091814415713174083338997842701909092589396641266173012455306818065648938492182816490435739280637303240070624639284959312272757015857765473716305894116020624254402179740439112257948200614429860977629103818022624898544120576297554525222873850722539356010751754412366184416245597727162305864330140402823546431422367819957210829136754122784880878971599260331402725694473980740134180225287618466878763239223601663102913504509657162666130030284517790002008461628529578989565281859522319687014614610890544584363583601616248546498498120439052674929955554885331086738977816579931333411512807544108285910578953591765371967863257209117047906876225247168373523918573563134216968007923278714032950277749870019699387039124996415116147763525021858540087663473997660698623459259354797400456236563076774048493754386794003819422087589232107033019429046819839828812002243410769711532790120731691524291030414328079362862127013549127711888839335984876784572768683788909578993127015611728716313248083201434010102818183723828779730569395989118627454132852092295468392)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [286549955228785302861956608,286549955228758911361664515,4269801711714321924,4305962459794523653,3188794838594635272,2540322667446683145,3188794843963344395,2179001769039697793960267761166,2468265085219915280,3765255598414251539,3765220414042162709,3765255604856702488,2139341748600321390945778550300,3693261764239574558,2900458905031689761,24794892297952102762019,24794892297952102499877,24795396701117885367847,24795396701117885105705,24795396632935279281708,223678138114762767284749871,281713661005989285024941618,281713661005989281802798645,280502669871779273676965430,309520136601859309996361271,251482546378114710714730040,280502669871783671723476537,2540322671742043706,3693261792425690683,3693261768534935101,30107626648766975493695,3981522957050463808,2540126954376939075,30107626648766975100485,135596509685301224903184765609305327177,223678138114762764062606924,26861179736819384501839,280501489100014571170842192,297428516826132819005359697,481642737190482,3981663682461058644,3981663689977644630,3981663682459223640,3981663689975416410,3945494157615580764,3945494137751357022,4017692479480088160,4017692487533479522,4017692487533151844,285334240503047360043435621,285332469507516692287604326,227304030166014491901707879,4143764709392565864,34386910944130993800812,214005550966207418919863919,33945342142012089976433,3134881389465749107,230931693140550125918078582,3711348761387058807,288967807336567059718850168,4215751927169664633,269622632606906276981491324,269622632606972247679157887,309520136673969689182357120,309520136673916904034289281,3134819809297483395,1709724839472539217797954163102001209886341,2416686261009979831313793173127,3188924607005869704,23761586234516103382665,228505427714204695943628430,538793986377359,3981454772028720785,3981632903649838739,4630239236962797204,3981454775249946261,3981454775251781272,538793985328793,262354761052225875019613854,262354761052221473750304419,262354760872077488655484584,538792911586986,538783247910571,4414040056906139308,4413934498418935469,249912469606897051128860797345250068142,327677015377584,327677014460082,327661982074548,30830738376838321070445464707155637,340888605836982,3981393199377565368,267204779508510738827101884,3981632892912420542,3981659301863245503,4630186457182521024,3981632903652067010,3981632896133646020,4017696910007617221,4017696907860133574,3981632896135481032,3909309213839214283,3909335605341079246,3909388385120831185,3909388385120437972,3909388381897639639,464035518760664,3981659314748147417,4629946733313410780,4629973121592477406,4629977519638988513,4629964329795471076,4629964325499455207,4629973125888493290,4629973128035976939,3909335605339506413,3909335602118280943,3909388385118865138,3765255604858537717,3765464512067815159,3765460114021304057,3765460118317057787,3765460114019469053,32173914188804359440128,4197726519855433474,4197862859297277700,4197832090420266757,4197814485347747590,4197862857148483336,4197862859295966986,4197726517706639116,4197726519854122766,4269924875272472335,4197788097068680976,543207871760145,543207871956754,4450033669553014547,543220755547924,543220756662037,3981536154948093718,310712679785004512639502107,310712679712929322119513888,28188912916191249418022,3909531332636329767,3332995813542217512,3441165780369033001,3333035376365029163,3333035391398725421,3333035376365946671,4630116081994843952,3909531336394426161,4630107283754338098,265991427100934532141827891,265991426992848141084935988,285334240503047353600984885,285334240394947768404559670,2900529273776129847,2900529283439806264,3333052994590623545,2900379739120748348,2900529272702125887,2900458903957948226,3441156977833559875,3296967015181076293,2468265085220177734,2468130931916425033,3909456565845641034,393660597946187,402469310056268,402469307434829,309520136673969680592422734,309519841453954130643535695,3765460118314436433,37783183744840985626450,3188911412866336595,2972668238117619540,3080825021809444693,3044796222642997078,3044796200899725143,3044796222643259224,4215745300034668378,4215751927169206107,288967807336567059718391644,252695900208876776013219679,3044734633616623457,3188920201175385955,3044734620731459429,3188920201174730599,3188920188288911209,3188920188289828715,3765464516363569005,3765464512065980271,3765319387536967536,3765398552374167409,3765464516360947571,4269872090124404596,4017688111767111541,4305962468384458614,4017666091201021816,4017688109082429305,4017648513778927482,4017666099254085500,4017666099254413182,4450082058265380735,3188858635233544064,144901349133823219849134191889670358916,3188933395314919302,3441156982128527239,3188933382428444553,3188933382429362059,3441152570391807885,3441152553748613007,4161763684406019985,4161781306925729682,35274102256442300450707,3441134978205763477,4305931677227501462,3441126189897172887,3441134961562568601,4305949251964782491,4305958076243986332,4305958076243527581,4305958061211142046,4305826106662471583,4305896475406649249,4305949273708054434,2139414284150363155545570822052,12982267467400806311717228552013734,2079920626715704056644019046312,1584734937823747352389596235692,33945288105411482240942,297427630913880183925655472,288960574339203587943450548,261158970269240612908386231,1862017788374426322114429470650,309521021829217317921048509,2139411874859382312565744093119,227302258882196275537266626,279293744088092273029695428,19797097653767791632988659221415878,222468621639056402794039241,227299897410698060177754061,227304324917506126621853648,253896560878381844193494995,261153657138559822728284119,297429992673582371053258714,178940503226575527728793566,215210638998255837792585698,222468621639056406016051173,2139341748600753815682359773161,2139339328978659500904604518381,214000090081355298722170864,261148049256180663871883252,143569605772624238988365413941470873592,280502668286327467560159228,23761730499256014096381,166828499292906827820227497280958908414,165506411458056989931431408945264084991]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1266044084898095605118739076735096074028752068916609276496853450500626994421440640223133363238145209224957618997211562709911974091510748494522774123622989318420772410074193128564168328979287045993980180000603873536333017249973293397487804777191906978104145955153138019661990784547369822074597272358378948132660663699132638424843324606433356135385134995890081315851319269477985205090939482817715290471235342778559638624751491070187536673614756086976407496574586463494322570140572422947421799055447596196751229100023067896868803282157967983019668651783338993307138915018797659414125254527534296785863277531540828992480824210035800714038880911919682678667682657428866086713268237780619883331418394907237877461413631902540737732959397977555567257955564969714492963680784468363332355624770361151496295938253612848723001713852196214967636800118971306595520947723470843478459881877814273073233093080513068172667383186008003588306929042321405071515100740131552209763531068979503381101922893766984062220048306082607692348036301812431353806960852491606746332694257858181208406416528846080875663801642433165869299877885149415507918465446827395159626075910006664357605752337389469893372808121934510593499240285410463708370223429875348513621767990907597421862940826583681548536966307478740150703321893198293906988257822261962882825939809978394104308391023827490132599434024053976550578205255778789810305718957269157214331840653257940276163098111642799440607914045578394662898152962532710753343101067987221780232749179343328904842776479584912245255403965073143775268630841058197646165722846362100446863037947045619543538023656106048156061930799035516510097610431570126625579803874228203074021159561533750233124054636069857467532730607317036876550063096403413438192504803359663365907378077221194871281622193347484117119611923333805630927347441915491533109793981356943592155645833907547519590653768930417371585335455770847160635428978207482579062990468087424907452188496372087722718815823425390278927529000814882928513641310887319160938038986403702068656397020712366188502973742690790465265007718915280760260803698170415376368612122124870886145809520727910368528804501019580651592341619460144063749047758722297789166477631430445921638911276905779065264304903510949193878008745587525532650317797491850144837358141532494466503903251210698907909963774727778669363331142427525846078982872225929251881634122896056289279477110250593897661298242913076122141793342021532935297891161181190179733123193963211915797915410300547133899907692205173687739162470592209305047357848987911647351420572283840483764798543429239237643567326882631619909527270486500119607802163324746244208767712516350384281690974696521407498552152039041325030474415884899833489493207864724839209233181576908579924544664566468653145121237362608261151887900488928212184017750220717520175982672233947406813933414649740378384753630022184391200292980261632125521689328439225607874343984194833647607965186286253835080338761323653450892941823753779286606900136866666814750411524940647959249831719531229364342205039244982560369197388917886388948162630986591889817130931084215129303791906166658110779250107243587304388983985463094651214159238820202799081683923912842485011579243383665311485582787165101145788743787762514561382925147106728774160945412590315766752906941564332676286558969881638247478759614367995397932754883951020452917351559841873607836323827098555113978703073772567525741301882158926863766335610369073656648115990544335371698001094859442346278307613285058338417361814387274727472311098216726041592194605195349041727664210465205076247253087665922506678538352608238696845432246980540301311943722616757735136498351192626178980770555500368406285450458760648654199703146556790229916421670268098534663397858958938152156797890517010160)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [143567333845580147722294597092966451205,2060181287704068120257170524167,17526062023222714032383129681840137,261158970233207414619785228,227305210361248067991783439,2179035627817570763241108293650,6007684863965195240801884962756367376682558662282295003157,733359968745751372168198828160291375630793026455095319,295009779653006064391702553,5296681772118077889846973235573236434688567132415726864412,19960307770096206695849335431415838,32616077380309752793120,571738715348881167388466147784695184427165194318923809,32470161141624292919331,295010370038774063212283942,19797810808792143845019493331159081,261158969818808070590875690,28041321078955369515054,287757109908769475543451697,20771623968550035493797628031813683,2535598631334360073257549318197,2535603468218824695829374126134,20771663611648611601989458031822904,37767556009301620366084906144187874135361468352826613258405951,114901268664105979441937213367970465405570563713824822492273871548283403520068,20771623995127216659456479262951498,193440528647535644902180943,295010368723722972020099154,288967954964510066754930771,1393954106114065040293544507804626042177623,2367204931050850553443844573272,35273904049691459274841,295005056259511152869820506,208704292347160039917607896424129579100,295010370146974803480037470,20771544684762912596447036462614627,30506893262560675186602127021328484,32616077380309752793190,6277850110828690433699075037393116337434977442547296258155,34536322565486465271917,34536232504485276043375,286533720436622982919669873,86603829616421097645305627977798080501811306645618,10571228424746867775851237815301226152680114292,2178967919116730649118830905464,261147459050506075830667386,1214212565989171578701220453029909023639676,4522067079435602045,34684058707055683258497,8519837540881466072062855913547922577394649218,2535552680641041085551484881030,2535552680641041085551486453898,309520136169463166354868363,1393950783449644545547652123200559959689359,2139382852079341359376980789394,9946829340583293572720397951166971528392525972,265991427100947724402313365,2535567196014765604528758212761,2157001441731687857568393264514301100451465231549775972339185956833437,4449939106989623454,298632867258570470497601697,20771663582629964478425108410550435,309521021757291681923483812,2535603467923100116571523139751,2198842661361722366229431208107,20771604179638571621174652308572334,309517479477901026290976950,11596609377322719030504063046916628600850054928070652051316114985902692888214360967385,2535523666421370264075031693533,37044827386399963760864,309521907543375366842173665,309517479982480116350470370,3765442532842064099,4269801719767419108,35273453658931121899750,2535588959633141468272687073515,252679664696085744502950125,309516888839801699788671216,421292557091237093685654565523019794927599572255778827961844779251,5296606933003422810523611779691363487968397566419761514742,13738544065495780246155582180547462574132316408,34683860315545277483259,32617572777710674954494,261155133094205713235593473,43390417008346893982454788338065652019190653582382944600869124,208704292347160039917607896423324272902,33945288105411483814152,43390417008346893982487464085272034713636311419442286171408662,631592686645868510206027733615314516057023206429706519,332092513110296,340888606001433,2337443590205144230533671569690,287123064924724094276169424281807767837,13738544073474069125600190647202798552849467679,29856974723800044570442618959874336,281706577618392367849556258,10385831768338971542009828029909285,32617536546589020834086,19148654818123022965204587353262378,2535598631332954807236491757941,85142328420151976891135888296754555392821335935439,16877005108871725987103547402504656,35274372424055123102162,421296978794757594123740992011902180550518596406463588318211394018,383446958546452816982609917175775257261311835886288587924009929215]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 131860638427303092454670331464074408631288654803069278652415147258464831984349879978276935773287528969856211722457775716930509238475397762910116862065004552686446319460231760414230274912006350223106100978576961042404963050180176630526400471263920666682303103883683236741481908680510260526000170877004307043382320954638635510938799300078639746556689393350953305791897235023165718621357485631935958518033092181123505060106147324336478502422928825276933277710813282296991976039572165260018527985477754693750305920226991590240876345008765338531361501920913702733423690533314799116729867334308595666958791891128731289837055464964332958445814757225726490687686243820712975692367860772985536476797286170659401176053146963321078202978655930090887185648333959451716412964926675543029551780580179148877519390565558458738379012719353667184583859941907367326105362555289755134623493232817449900603773914609460126647137657929812159441985941158633140465845245511959247644073684254383935528071304509619407597503022863839056451826021675586991225292140637614444258006408382559035292657128864737987780166596977421475622351547788547250264619161806508495283659312423898734797282719790119931088939400239858232121521433094535152477968051252248267162588390948108633756943468473272871001758484756391523396474225332409567624374857438508165711289626200622580456966467119886372886117344970076861564232652924056041703842583525303054103475443170930804153961517084983147670286061823760254201651189448895677904612351884232598566759065271862004875958182674482923710621986449762936605052287956107264094173462555443460392055402122848319892570984900731343932590999620283464849461578727129356711563873369220930918841563479205993868083261601537752327318622692428205038530666631764081604504013761757855566548311056294254926317693897528592625757983439685436537703589191823312100002270729439152983411070820191965336413561162278721211272128925389471526852072389217833880529759834080750620409198732162109135771836345638718709296767082426073949769930352019538518672367895269082804002581020618405770767734728285664954713305095569964169958046750274229848996613781581251421082096660996119362561971484618053950687928909866625082230453481922996352850091618976761137426711421248188282147846279339111906395063050182917623441095777971370914277191477237283201753901867915707475763873707368504562553111214327798838468056282174491071019578830134276667542740734714266898295351074993471117635001359290625068823847336984911766325236400532240052056219000921501400503533836081467370295259855168504880332770363054664207592077836203228302960166098887861670318841506368105346582627453243012397597041777773416303466120394702161710559422379790943946310603314732828944471494659403430561426010750106167088927423539606197961976227990094296099547849916215070657176388202358702278938640813605152870511572915032588547210505316735438580800712289768147358410678889145695430551028411033149245011717718594198749624269481289203783751788957336045789615255922906690387869819978407157591098674793685438418710353241814500109894372869605803173523292880255111506764179819694950259337408614265617697361904202926238683250196537613429055814242301)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3723878399419406515654096603727,3141197484412541467732938613629214758253622923050611115791591210633865,2297877871589615669211180845706,17850550866327872476104103329417871,1393940811561922637386066330777558029453971,2535588955499953958034035722904,2060145021258005555851467180847,36454964027177931066162,696981374021505145368362236227499430136628,6277724386609967177909765338104595199871036449278501866324,3733781919438541619676507982697,3451235226183308672337691137426723255010545660907883546348092434172861,5026887717811026371452542702912909071651463447720382057408,4683860170208966442979938289851497476003273022943844125666,696981374021534855929304634939154931469293,2047364698541481035298369606952691020647410,41525867073766324295110964122105524112920256946081200588000524836285205503]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 4844977244168149788636077426044276781596656968641035681175258352605440274028250397474556901207918154628434972159902059501799656378073513167377643921713929824630323002409729339462390910692658435794381056106974932043864848704679659597612574449486241140292128637389188020002148437636625034701637737367927881571311691921632564355309211296426855460293826926178713936982445865307361639031431210510327918576877852873684545386094514950546395544347003984718792477897059074477652464717412812577457585704585226909872346159932680656095751112090293267141334044738250623460228540723910350457474576829692830269018129238386218649283341183609546158995400145840552111617630536124066384767964604652865228612785654624232753761900156371313622730910814493312980218403906564410724129137445423786385993091884055802244811307414711158086612448385705171824828600061099674448060936479185616380410286008492055210725030822178202263829670883977637648351737369074809025189253076111822604889336746470170685592709821678440277026161444381463968445125861746315795810099093490737141124283183320439988668534135576367728678680163622864452261773406528220958656339117090918472365927272066310333926755784676099528420419136433531781103410421256819041262385290055453405463819781448979517563349392694412705494574346965846291422260538552377339777936832169697497083662343489212953655204816583561175735495426116057051854384295227327819539965914602426315586631351874172649119106739108990364048543527771727161011317105273680074374997241285098886767200104970100639270739253201180263766297309627384586582479698951930620334105223374622306453240118995627784921451325477325836542780000451091337514312013156305806460182645305093397862807992672327422084837775751628995751496431843758032342386436363893622418901548732154419898316792157698743698823864045788480020097100309467579662416198250899118392072872822968962180195636142085422715989709836222126268727286597470066292000256620898946994972959207347759933156927250746930624822363648788153060679378291501183490846187206587258795110056208733827728641946596204532819611960754985297332730564088491740626707192110093309881810766114201752153403531541280544682852583351385243457523640046706842991193653041931439886481934317737631041632484758109941956950844172786866296454218962647535477633827245387984635338693331210013676091102048779833217502301645634275116040599054018575023592067481241024693475090169131061125337168736253528783923457580734945823182638442022204699902201537529860414528878574723986538955884925798234008003907379985519957468891720602638293889440314120984109637454974915571566018446013760732458562327015584078793886220531908319936980224065038653362530996973288451219237646028546905237223332023519806878324705244429530579842030175202713607231267800194880418834689819284190257737030397522744333861266330574608793566487527164417527463269788422252)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [38368784734734338002407988626715050107700676155770435785280541,2254113484646101083546334440602290145610785,2535528504486714880682568469538,1203363411144443282389293368076417704152103,227302996751809671010339881,4215789310565010474,309517479045548845933939767,2535530924107241687664913042505,1393954103679779698685740509165739033644133,303475654573278418782080102,1393950118429958826380440399029102621772906,26717821779984857949887942153503783191302405805110973681519783,1257898213499792208667982187757,3451143056432629574813918922695877248085332411246061515528878935919958,3451082172764008690190359188836122626116648050019033073073935037386155,133899181367607039001096189925446554832271509152043578456129941657340751269293,28272464959185679644936002042493052364628798374757132326775067803880934867,1393962748367885433997987246779476648938965,28272869498274265933829886854173981019454828033510459762171345881785060827,3733781919438559667073521176029,1897333009977710136071916249859529021091924104658614754603507409872384365670845932,2461491380753517472747980716227253900489930291356091315734031460482376287566394570645699102785999389878703467709352529401,15543174389213519090605232673103946392504353736927893694676623247885639447442386472447]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 39633928258865823040588005362514592879980673332408217396057626197679818987242548376899982412254901529653118130647723938469678317779014857836305501965821799538192992382974825653879061586647727822890748082973199106979836405569628136559916696906230155412407743569653197541587401816067829420659035693430284834770791347329834043396442306355704327647189634438221457071736146447239241961253422827148216832949941515543387490055087093227509569552192459135305397999773958380685172446624824784396229059837882579480749394920213088477453416856624636124668140665684350888588961423222256920963235335038364549017970291686227807890074506382676502370575682850155924278831584344718643230800599673182334674285605715954763012169964446612503472226217541558859938507429565335200374147564316689139931533431429904434401854669277854161746752068741508097330065985051867166824092211604503678519813709976784916583011309170811460221105663412250286443336845271948371239414848845058010444619771924230542903088240141574493246350056903432532093157990106392503510778065704532347778146188646445859426497976590840668773109236520349547024057340426931183923234585319594055478130422857659233885166277740688393243817538987412518747241421468297534307210536845971644507402316027912988315321690271509760663676328869593818888153950618276955811056950048724538640472738375753442973674681333693760540261634358130986576902433833440793562597086217596584961319102850756000105476678435812003532640183680221250125706485065139161787212949160452267636409704866566463637547925809961908333943765632464714547092489218818653288831282556562563254951808480484168747897150035468277865407222332539738365842019642324825376765699801011369410762974990512547838070092756678193078130318563503553152607121253136723205285000530086794212396483325616343385424710601799225494378837500510072300621398666401874608272632867789056588265195924347443608954750194050695925790054438669690495098711006325960319404932163852863331495699117784624954825232253694129021999299545938529551978915712483066514282807188399687006082890609264912726271568955348537220753021285295183652175697096875805478138235348722554476472309099188792185427271057045433571861114797225671550503397207759269794369610155709402344944849009513298365970788036308982151464884951719594539338597069076188143736189910000600362937616707064567477955893598248802602757546581869140820582772641665664513311067455191072780083950008534918595306548716029693697266432000560156892547149600687421827026468574739775332281523095260458072167301782329606527445429822068397515674114773827923108153417785373638039489533714165829035338946820866537238434693127053678422394432155680083801725782409956358664042761766931107666722838442947391963310818147026070911711180031791510252125668014781693218683289632486221314065209970651223267909850218177764476)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [10304702164991035805320445764063008,3783299521305050677263940308769,295012730825764712262684488,253228318989209752806616308317693300560,1862077027363117149589393526644,227304325025605711818477430,93507940110418423715537309397350212915059126111189510126034123250652506697230262901559193,20289897915552718871120842704846204376178727813340014665945040,267203747914057069894881234,20289971523234281341575728889415565086381210491472272810987475,227303144614159761800581086,18743006656268116523824427928145889,11414276644824436728132625214053864870015866028791170766845980633748906624418647789567]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 38988228077760454909390210909955346686692853747144473998754784465497561483356932386315939290008168079687702737219061043081083395654574289058737243772014119757234595336994785230786921616120334667260006605304012802521744678475396023063358315949594802351927525838128594741628851026083007394810139913698528941792015848388593745090729967335693875000267640804401256419925611435828634625297771208817970124960619405240238306698369231048805544790781465382183062851183178001747565186731450432544003974101268007406387253106224282445272571828560374265924535613702024290742198987195835345890776284932764886816584474508356367032428821063533708603525483597550853578209952297923077952060662044200479157683556337721689913951175217933886782344373354333764792545140518007569158001066509363979447995152630449374729027707362762046882246078924023363414547298670225700207967205124263286891707634148598773110788444194160385552683896029549236737301966439398575037120201065840412827031300434159357842679088945419934247212998957668201896895742310197123169105039401329719446141935749825411625088626846433603541363087046896151718215161393937445239041805950486443988101876702052529906170299383253826586413937942530869107516340715714755145799409876240436246724582122299803403104642856480619531651925291246729242204993274626177250487271864971805297697210726137823128524738269693693224651862975565426869619524932970195133633817716650971042650431153328023864271688478464317827053019906731321676823352937424322709730730766919133880918762219815376862113212116182687131422360046220046886357465343550458853709978565576324521012302711501585117215887237523368892482293474560197830034053233851446073286742755554693050233968291270062223309070452940624613791391106170523513072683861744370247509104083698116110374110868970351030152983209511295059639208994864466782419326111878247614398602744009869946052334335995561614036841107368924824967634726362448286762473149173414039473580758353127009056775325659629960478744993004748723533942328385319613659264147594633332752773104399111217478439666448982243524603171781389244540415381969488368605763632846048183488293099822329103562655066227992339046350189074947668857287166192027612602497103359897452126042957123807481309230552912864659019503969671183986683942122450605739007270399159105042669817117399755864648113456099329667211618698208050363964414436830348503858325342364754085225546577336384877232053337602183368622244368936827352972861189363558332002149731090509414937772582936015540785112407851034864292468864644879424892798968098979154135988350758445283532901339030565610024629923966844832376445208711654493184861793293000166310079283199695113290699275699937581954972410494320041357051079740818120668794224612520498337984635471693564041330879271929377058038945039757871920325348545974136973143686373778490812603732)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [122302606976210525231227183333777133668,215211524946524076824612966,62868275123024976572207210,3763492480381300654491941326959,335712661284277749999379424430401189725972722529447459995569508469,42186385556473070173842299791113695916719433003493207073286357243675168886,2149291208982562845188321857656,3525789856442185996880531574913,114633658498,113022587011,2476794179144529745392407818124849326149294268333015847055,2476175091301586310109243396240,3733781915305984538622388883602,288967364398536516628861075,157523903292698228546997120399262109846,20771049441046023515519247469793451,261155131941134673973366972,263574018381736817709797615,250273620558495683493515532,2535528504485741876639500751157,20771524928510009045533165497110838,24910016480193493800613136402410271165187310125235928930865529,288967364488604090190811541,170157735154665437418877463789403132322,19482031767178800026024,227297536119247087384547754,13915551897865444084387880655145853803045948128535161558677954483626070501,282921259344760264836665830,253228318989209753544558128860113293799,24295778403438452020689753472010500083532416022679422937642390916220211702,843988009397500809115655253593214241559036,2243367341887901970125616010932396893065727]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 2179339189615366869587537655096160242011754704363650008030988586733856851685044728021838605382295988494451541011748760239109633367766673261016828247377820775166641514801148796792080271277654587225813134122939392167636581477920430386813493752793590986000736659591322759466048380509060181930088294848433733021590890481725727395686638826446529100402575359261245315943747732413197348050555951954354075303529349189004516858221456558201717657357258466127255890967657504514328567780890420995602927743500111427178157499103016862354291130721649811900475894150806883970303607259064091807873158494137252095461472631911076712946513002679600086143246128432787849745995554760781153049528739334160784885712862957249924112222560035077262197458526976417081570798222102603148918026630888439276097758439101236361992062376587014840164700543897135448158309882369621176787601621443643685321529283519806253463207224212373053332259313901124576216955112090574811743882813204005071174786247493686493031575932080320330866188839930763754695245773562003759755423685948063588661515776511015531563367867434154617639850707625692236020596532662821119965038593152336909041379709152902588854521276187017758540560108981425147313522591855183371070093126259966434253477486872899607233077896415430702696108148255154758671313674760259184351702987159754217659067045190965621504841983607951101558336928452157565710891481932313451022029532156459347460475273729511846199562186672194465658043076392605727958427343781606146929876989221118941020952393378764792045294146582910801559656339834098514024945272843391531918109213537006966083585906929850667783500941813632056022846545339188835155114281947813358739057446065179415677720242931310390294133011211515577380096572865518834012678960114430403410802678974379088609729498745352068705549602097167790750652755991886386669042021806731151208895653400736551625974607263988632093286352347385925290736788550143818688788639035228276531385879935526436432789261206459576530546966115728480794521159706403623746015666348091607847419623031025819281870197626567184466056650294478118072413295766414279200946087678181669629261672540397553702814900185352150647769194877278366279430156456000200496230083193693939834339066627976222180629962863904268597220205960676155572789635945800625124606927046071236606071906372004875540971762834890842324886761651036949200493814729557837447374241798913054813403226817208455819672887400204283192487679597949247265641595002130602765565658625713925339437975682296815974616040478575109805705878460610748957172016682941328885778219505430531181420454209051331937710185713764944819720453865842741614541358844753031737758174618305811437459914581699151894022396225616326524104745769711258790150446233678494348541277736330622846610706601313850674882999776069588742627793209541299496635556695992412331733523206135052776647813506179727148796948258103449748115822090822024113456773117940297324225394584719977884449696142136627837453852857144381)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080734133473633745173506402570392447,20289897915552718871088174268150330352945742240674321633792926,20289971523234281341543060452719691063148224918806579778835359,2476800171302224176451206020259425337632031988477520401312,2911873366393651967060765867990536271331171166875410510103279929807871]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1049456417275347623661149051337281172280621440794440059693907867179722999761105548469108404893817668547511960436565096601278303327999858045315077512818640662222410181135484428626579513981040222972222770701554056101088866883639510004700202635808996121628210770745925551000279773506480121582098085268659942293929597312159343431985258074302324057569622211855452906352161108352977639432271120989254007316644181538520420865481721681782488534786362933936085063353056033672210212910699285164272692320506086170950102306777335462573307436710944067967778536419164835735055775003268296895068800959066884009375678143626641584910054872576696339944560511093328552621833112849965249511638131366478985801655551223025946116294677088431008586417570611950676448965567016757028954983208978184799837618447656276019578249284267031197983355788671336324073566289386000032724029963535310584029719709514832991617373933821860438280549510816873145911287290418867743951581568054115654609669187938929711645389380514494330928041466337390735271877775328386228658837673133706791284916443568018195840434651391469443987215866372711096019986768878638002702938549997071553396263770075148298469861612344142506973075761497999497729181974828602229038197666192648670715877136027547720494083033224270455101071456948549107287917604498320909995620207779116880951526442589996924911393392297382259878534352384292668560135667139531358739541092510455088073235231189953249453916931002220670885404791155975502243327495388263065768208534920915410454856789569459884220980247569981719574041312834859379004350912575951134055737811579812329068573633285681465239697458821031813301620666895256396839424169847521050104263582642794011361539644142631529681468787072003521838187206204002700209650844675164572591711814253921649042623516965340518464767050035381599451555638165454343417783322230295700901278531784710512450576141662715697918354110772932767047040476082084569725934394465550640342828585171734660607753587008460187737529760740942985916016259263591137289659938415704956446008442052349040826610222960433181275514756710992866227948933094785025455258854290774555255296249153010849658491489706301101619017509169801713981174457481518454760907799005896995553155636423637918780463942325118591846054417675784001288832108988493107478843416353564749306068413196053662987469480714801438572377914602728056854971686620614227510600962224427629572452862817269286454137032144632251811456176882975583367366989949852599129920772522397215058616513481376991410904296613857153698798699755552511061237045489241079403743613742131901578075488311404138209809492110614224337687884671640321449010518351405702583950655029088514610791959135090916772931382048974148324589086398569141081547159610328001799050242277363764495153153365117119147335122019290889852476)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [207357680769936017467615743163703020020811714587613570572063233105,2188925842863928054217504740435,261155132914114527249060959,212295199244070907662999345824502686748767505119603394300686259347,170158709047117440191325819968521393302,3783299521305122734864689222818,2476794179144529712723971122250826093163721602639983695186,33913100087572523981766689873876308,85080733846266708632088552369308718429,2476803164457309734075080621669884162981961049657395271006,17850540996659252407963183596754272,1897333009977386536073950129128628927267137300856591249937113927099791284348540270,146231631844632595875175642670782010736,1548975216868278385250414073999132178552489597363606751572850907870727859565909405,1393962747637243261255917841398660347647391,9947330288072729101806140964998766930301015465,44215688136759866990823098378090565496151040742833,9714493235364288892125966049549037938685606663462865345783766269781526522947969373695]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 35266647334342280105420879764116418401892848562430918891226306625600114723628558217732300904808927589068593551716922393362073610810911285916888439215722120408095793122374379616629514211771360686373064323890979457028940999317299704392348928894852184249651644572718747158184241007659027491086861904234219842676786348389899178259849614976172386572642515117987137391608396096545271458537723487153392682825771707979239284783949680393101566629933136488770915668450576136331194378650078817161172887586638301880453527644383271540898672499185132535923863703363304678423280015684845384492168419550322298272935192597037364384741425973609450379444398365011635729308072993233320256606272295312587637778792745873972485554869560893614189405440274389391164649483721565761758072874346700055808717197078596368003667645543687154053491443277208139622267993625999658678175647650144650160232717430160977730298664056287198766366553593476800985753366219198771662022996435306798145693560202562652919860988040854080841860010860123275395515258948886521305977638327457452336439322459641824285245779314934987716241125087042315175387662318923170859401865753362131793093097726386745597857966597527367081468567715164857499232417811451571222587231904181141422063483708790381779610226895291692948032976207007728148930826653701518889141212399139427107546624665435888082522886729728878913417745364525167018640833551912541041164836938566536486335371301281692294865905540418106731975782925749123695104978775314936022599042159642618478570692314399734802653704388268399737937314908314971727498616374932046463619602574250305637255929147776575352003599940716992048996283431091284747710517302445874207763291108045593864987831230522137631724624554957589846117006421357445291444813987925520431695810600393806081905084322237597686902634476154710312415916444686594435080497079855773886884865854707638908114282669617297988288312608695974504336870570158961154137146226955665064238904287930905218041488180780810865035962510722314325029410424890638175985980612620978823717203524380322410068814437331145667193254293985518889557342367253449202774331359124891146795776901397018777277480841698021483966784873979832174468778813101425450817611427829727641417019488293928183104122353991855805545845466274853932614524756327986340102650460279495287984094916509046219830822757293161502845840477195774778625573032853786502299252838086124331138450205657144245606058278407935637046996069773156952186873968068900904093022365240049370398737483351180956738262719275536326505297381308099731751839514030619467639411632380803631423069915218358357439152874176789636076369152820343097659845026338817495408224472926447164264647353576654516913987268542692397611113720416467335056834261403265939700919734068443785544066894280573871602104485965168926353357110244649853890444895161503356)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [19229903306032594525466783772104194,80427056746302973590760540080161871401,13694426387326490942523892359385896580628164288551855837800215700947752576,227316080436576925349198844478668723849,1023675710514405512932405553099498145339024,227316080436576925349198844478668723860,1007320886982410251457752455051406848186007,1756518964348350353420665588203616705525634041354904111101764753123217106385655633,1399324177723679848062619240578382918735722,12385455455511207606626987911881864892108516963701942560894264851111445196725754681227,20770772142470139824442782507390876,1393918876865766270613911727824380323846055,288959394504172196780890024,2367161405736433252528250476457,766334008129285576809480287614196562318130034286057395,170161143778169461150926210684360349621,93547078051767582522187787124387058048439151384506,421296576741541313209083568463366148923004082764665133620974737357,15543174381972979279888527165928180161665065967838189916357490816525719239660759734240,127324766593205907089776936817764729346892175945256348784887019538992782127395514949457919]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1462145377488692533141718764528945791843149931887235442191769950624527040827861745521138049014473342392039472009487571974351829639251921353702007159753657099940113882598183642655292065629722096963566986949562224779337512474224225434491365305673452495998941893556621680962836065934444814826763472218172057128042839999521680013206380843227830845890797327291251659806187341318958219777690241941178714382410160456451015677742346789904987186190129722895188551949527777672969906810231811383803947869817528491296665777219453159883676724464907346394840511876708637685644558781601667094028336750798788042368717811425984650215889988498594835291320143963816134947174237109671052807889649944780888086656076839698717438744666915927115382611474835240552921050973255663733016367510191217087867751356624123492654252142390812192199916849315011005952902417557734605347328550491112963594831303340314417931830144133002252755488006956977469775893043119501340161701017352341160404388926960830345141877763680172534540789562242866344790759339623081874511821233053855375537001507774628906880599471622465285237545809694541585254821046255622524399838787493489148500407431199413917292585819941331372235338424134956534908567686719628823999322452755658408796172995394751235495843106441574324409699255639118117913082127819381278607731529527119453596804034177637089150354261932477035559073134786053600043712843508125731549565998849906318821783408558942213420466035914282835673460363389570253609797690210005585321624501798304880636362689488038840995350499470102838045839095952622658589443340126915560020778482334589272465045567630423644965850166378445807921834758487267727170315124701389433643577978556935156261228496311743858499710145145261587580764695479485626958471312738332638853059564991981195530246789302255205249444304469344599709956747730992259776626485540281745299510678188394650048672067661088116232206383604476872260851497097229240905640580525673508615062570232335562490657735441600276689520436784457580059440131838048102696062304028524210615035514800779031712040971203616472236587321740766520309867359517676454006196685699483224137256158379748454398734085635667348340333367683239968739834266256579823205616191831337631108748883329528942988805664419112465346361738820936367187662006885527925013432873346686290142483506323188456287017702410738138395722941138525358210231181701701193490835668471461686004946894459399584886682791910581491414234437721373164677002435334636373041852387399990315785282065681155541550031328732196266414727384830723001145544175623224667821427630945841330411613187458250607309348592788958359733918712031276396013325977839917927598994397146974933010729468544942711052877651454210393423006095296773630548752071295613064222758399681518237829134198381775944058276704739897064661605334836355762715348283203694138561892)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [11154516328549484571334480922854093764908407171102334233366678144456742949,30506011840789780536712614140762151,137388290844547119432824893310978871421217138432049,18012364437589522808855196717832250,309521317247553995839920188,658863765047480833564429114803056401864777,309521907597321788165478547,25953572505344592733751932872049119048728967849831345794488006145509054676,29856974733472189069180194777520347,13363142562680543880727024077996599358910511057887677283152414538205387089,1279545450722970522794575584202046189525347,204716121522546432317279392719275907431,27586226269962689858565979925830042,8251945478917522665645625362517447894324894112,113996090557604261764937816435911359460014312448554263177439329071940111587839]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1363590185120982372535027470416720111902942503864155089887402552462502589210713384742309636448703848373955432436231195961926557793513139150134455621903942034806715673036256510715833644173916121764881444730309101685812457082569745333366906175590902574642743207867025817563161143044599356915203798318515412997513119606400829499126666264398253184098519342516480317725670045499764270319977968336738508069380783565206070626964844250818494917597834448293134359688132961342746029587738834581359291867265141791820780088158019015411515586960019006419886028855864433663216659489903283994995675197726780207633024196231475758673912006068563506199644319403334133473005373899823684060709485388045546198351439949910827518234036050848746000875361618797396884225870396602208090576110814374272853619311083586399407501079235759814106327552542484192995435848246955788135780950729061227413442972849912413501047914099615121445620748772623575015134824436265858584128296140926940850794120282190427825119561260581298269443489845690270107752117590649133766389611177784205604597096636834454633003399007400514520618559579538492503716609188880911763387991494582659077591864768534224629121847419567460066601539871631869370299415622299098429175079073865951316569247722619562833108561836771118898075501810316186462256278406156631585832448071207184577114286703323833038389400666452130230869078777870698111540439056109257269831785611450188299741828575747120705276125025970308887535677667378861044152310555681080020515798558785193028407697768858856288937896770397229574516960527596833432278720493895773302550080336073974913675119336812558687029583917081911268988491759229800830609017033079375364063326299280116236390229801199594524504843611524992514201306323959828351986590784825952959912876978984210265364574022543913736116001541637475127315082990133609300153554116419190520921283778346535595923779838995627009755444626981384219224087952126204577793738364413572728951217451247679675931258052418672404378855821736541984301964925390168061103706918178809259518605756273353773389570975104611838253167669790936765987563011293269256716309896232847094362803911725078843161110160359672581742429575175498393745021233265169968747985226923650054239835112038759126042937331263010902626594223903136341860703848263695851485246777133087178881523589304165565420448318805627740182586125617270684939526812782589453104164244596735254110714551699422747223636176166710154317340873991280707334656974927641785691741140922601626011766922863738246795237086922253220327362422956595670531677226720419037313109166911834279944371558746226324440143606856212918585033531523024606376446771763050006205038856978390993349346152628873886290593327867939412579651029138738546933558917508846537343556873401610665958208638657592610291655529445331508526468923740697991925179891349820546985549738857891847724)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [236611995357477056886263443175060724225,1938403226779879984111465297202994679831043,1007320222206103540388153522864312408267279,227305210901653616742783566,302267613945190943207283279,309521317193286483294444113,20771604120392349878997682767059538,20771663609223527397586152624806483,34643504541972847946087474830400084,766336930418577009546833612619154280552649375288711770,275159607076763946997125635692680600158,85080896432399607344208680686349736544,166214844067549736255141229504402897936886149941615371225355410017,20771663597138697861373962836728421,20771663597139435731136911218793062,30830530401702795198805484865247850,1862147413749195516107245573081217633114734,3050424500902124420003460176495,10061125052635147214813601842748019,696978715322273232442685178436080498793178,27747594198527414205361766840195939,262354613460140125080574906,1712122828207961516239830801971873554619683435813033243314296153332681,93545918293216596827508197420268712624887538703307,680631866995914133150873128832839021386712,1712154094200842108196335743212403838236876316063518425150561835965418,265987294922151439010520043,691536856232048346562072438830242864880622,30830520495764186554722439661018096,28964152526570973050110250131807217,10304662541237633958188501883739127,173310036818229448111160520229868408207145995263706387254876917060245370081849702054988286503889478176378513367814308912567573503]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 70877412908052385861744384332053809520107707544582828933622572957982886515383418101243208283441135875506678240794825368189496607773907786861665010578720146066155908876488098034216461587012495479743051570574193222345364649716641437161882606997800179691147452598689341994409897890614568213085671657120154772370636840547256420267184864648476462562931009417667032109117130071492847664273938000125334599578085672663565076300026786517527321093182123805727304854950057470684011355814570475507817647307220305592733278436022000105064714808652322097203200715157206279354533107680692626588632351677445001215619209226264016061073801512304263761213118923297211970017458657642508591102352086673755550320438579120124909187024662350653442235162846890208267639550837859286577265948108819627444357329308487902644599155747420339758443143400140830527289016377541181601325106004921500762946259379651751937315331794609904618884552428162902664262365826180605723467098910670640467556494601437383881517589711005041627992988511986973466169661161063638504334861117420857725118305588719122993676088834738889615265315222502068985789400356590695281996005673854428512613380398912218791095554820566686988326931070877489992689853549377756945250560737836913465707779117293914508490575059801021712666579038112063551425597884444674863684516450562669757511367515788661676623404685142093274217840535431282013610732327714265170428145737697122910805445144177122442183415746514143917129796600494884092912656167734339881415065879726704395072026498751925115343632131170602779472199553225727682393186582090041385609332692146314410153498411810721922151638238802649045071161932249590335405614187660229615654573355563366357045130485704556577136045636949714449500748293858999539589496989210677591440421597313049539511945071148671965227390150829858798446397948107304076564070798320235289080541224024927614265207795513413022597656850754716217136067684449352779981605551887001002440935474751023936961405683403465283178949765306995826538685240345582924263742771592915091757117441929339816253591361092096319824819429183202977319564178735450574126166090812301797285861017824579016757034344457023307787717392745450489481188110611995343399526434539140324796211584984402456288980710676325822752165445562278104708964450109918090200843690008845987080995409374666664119320250979322891636617185722652224940363056172396791945495151663411168137739528354205270702448203901219001249208364138596504839167875042639230106317849560771063715049115157521134571127723095684392781452951597671567460667704968874898535113563459817895389043400791635567384900306910248352048155955497833895035421686593803720307438628276776266959179408107444625336695490067516247570356728653010365430177034581702454779109231723577143972108223661510617980325412135588188525646057205972177758672642032665629210362188777590525990964352593773189300456739194627396)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2179035620733156281831045225510,3763491271455481086040643918918,2178972751277585727135343860807,3050430553942991833956418378936,29074789135630457396409,2178967913803419855137935219933,17850105160760309445463618707545311,208999368677729677275369970935191914452524383251507659526025403633,1393962748367875472442148667154574142266657,14936031068509804429885108476349568353393796472832975987552917423677019557239702052156,204062855005766059148905063387519862937576175654606919935979576637,7553036052384052405337149813215043434320528370988997303617,3195063055204025138913888110902897425121258085342112995041968105086389,2561504308525985103739213256357936104290785191412409541736033264229883,393317575507890483087481141030638880603379003637691407943669964287]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 36332486817761714908929839003350926298868073389212837094931679181442473976712167219506411569698772403340772045479714258143736757286913162035633954949896496703692361105158694735927805841265607231968852058250477208434041121823284677857467395603942505413111077076664577228749934901700725291820337892085482798296601389178213964773388756210514303552211383887633383303962913503804273117682109944820607505023215633602008419802226234390349893918608210315630405757578580583070801058277301587214053118587390766294801850983078713387012814005083979726480431083576189029817833346534574472163755513173702499955552479643816030637516277145333060711213142203132482533873385318659897899219501930949517025348460536359745606831616300691243960352505979822317131357957911621021757696209880631888976732632191375703692137830725265405562245093238632159128314802327309146973849397661493696432924849571994551985572192880959998394638810921450765938676752306286128787531920095146271212902862396104219671461388810149704590668362778626894801884384045151068443070266279140270961850251368570403773152679709196615888021417613565621273936954445964542857119170763493401037434389074216736675412405232503896611629609618755618879072343583602686354044400344265852631253550966841660975330569613883747261052265755758335901424332834903867288507766871239893809952576417552899994995236747892706786724540665075408074628282829220139443252892330219070176903158472670987202792789929135781701042797664530703608308899669331379592957157480114051647602147263390299505774668656182349434421589592273610994280049120807378223327260437327573493093993239579795560922004865738747577821319631350432453273572395372863729604763547297020093944076057912341282691772676205619622569577092455354217197966349915984331588052403990385591684042801956731984615726596892093009515930124165732960019234307782348257515464114565043778496807978676015181465749287340581669263451912111108434522423877364226070736660259103667916389635734313507658768773030604941155354593271678676394244581313134358211778381012293137332213646504231848121311079320573840940164382148552869465000105829106301534693685623571883559802683073412668298206159863572080220250680062307555868871869507766798640590573246160990097362412438103044645121155799077731560000212941937473298752771048381278071496509764003898724105811987366481623466110324469623923365361501097478314119610853096072348330769962697783402813821720481657615602946261869239925337534347124067455066079990318962689752221535513600627265408934479627217108556144515919422220188984215924779635481432973957131070275959914109059234421871346792552770448655577536971557189441940662893923605997701564721286893708381338480662347532265997349626797455297237107448585990904754459707302320273113240034575446663263928481110947889891480112006100390329218238265678191138644)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [680631866995914133150873128832839021551274,5174360963117194666684139023187884317865041666,81484336727851632778955808289993254564726821412646,28272869465364173046263322181422424463315694796415194222790444829334724508,1823230599086309361424943250741136946037871843116898707824507397219788007267262380,1307417024586530142936145747886,261155132914114519732608944,19482031696802539790257,36962051812138113833355708087943934335357681909199314098479026,4100204908213838509451514830771,23070378921980217128874165538460952083969758726327770692948565797258608762427707383732,2476794179144619002817715790501531340597163588954401955767,1285044473919315515213890987942162798763964,83086648750906403705342397664388898755,896358002338190416936201927841314992084046234903856340201954446395174584310576487843512868818,9367750238351931961673881515684724932446988650798666112982,1257898213499503969488221265880,60427207258787530075142346474127403339469571412872531412769484000538888923358653862944431976623529983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 369677015751718896361938984753632935998450891906500067009970043876705461767116342994604584146119954080515691289845088897395839307793234033936594335805901635903927965336822799352889958558607268307199697154013126412842051466186247365986002713538662954951942475815374507974085138820275416216364870805693079542398664900091098019030037995875156192093187375462654775336342479612906884747256819503791600547639814718171608711779560103414317948097565021967992957265754902454687273917340159979977424911801508312539926266232639964395326056908482867385669230435034148880400553487235985245469933540814423055637168163569280074511025670303611772198012234319039148696099654984661891245829464596539471467758657283453252859908422139258669836192521822653383466043874215761551615805407080891706299059016722274199945683274976407908208885543072688398822066410769214653528005769657399854796349892308716681288762052454875244696037551398375058076552782515900328563211192084361765994112935415384296799809959993356232663278120853729193354856770596478175158165483029336007144136909475314984135680946902353799602515874121157077400078021687907161852462425650139478355270195115519627820624963510410766615751100150963125370183631853979168669278771699356737082964656712336986477578687365766993903048039206536668652043177028551640792059313001752800639513942448632400912953696561352602148823401892079395385956575951915253734930367387442620077253114840018350845728978101885441427092605520574376751731182000323339461066529027156102179184556885909074512408796180897785109391200613748497910690105136236002297417180529035446929139314923337802230369010278944387994916254459436069032116507068996708433048570885498733301590484013451415038692981388733520254050885455267333721281621023298015452187278540054714989291960754284089215846151774824287874672157551030687243533856247400540640663371116927906592997768816952609275715417192639952573188887649608936842864580320353824313381001817195815565203097174227399067867349340861747642524197129918776353898888676549146676752876341477969111086716070385062084312929580438849370769759086178031232808920817039933815786496609740698623193404932690329463102880159500275011574195171930476829136629250519741701386507084837829009781872148374862356501504657145368743573345559410493893526695426826224138205508822698882007943113944014672361139777326837271070014509116382714248720069690241060367927240913522381936367718539494698589022715345194971291565359964579041887284286771444797473047379673399252698359539573250611643026804683063181618655128851663924189090782325879518977863152108774470171228705588913366347812066035023115089770059980782331473825364307505364397727329787904686297245895757951070874522852434763273586242458704129386558217363841187628801669430648330496886254894295970192558730956031303491450517391565248021578658169704368571846678357540640932904972)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535569614457565370476894117892,5395006938627091488660001431296624598710370755571721691153,199126341382869240748081816935779308552573394291206386409120358584,1584742191379025358923307442469,2816208364499538223739522160456659189268616107736933518216382869802784222255145254,1685195793038248768650508065352441785221683760909073076468588640100695,199126341333814413643853170593894630960289763547751173448683118936,2060145019929353439854069309792,193445989334196404470047075,1393934830117289168279579051821067371831681,205710569274564560277847738111330002483840079433825609850070131199]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3461549396702441054128200020959286252359686499581953294407364525164373210322991459143549316796669017653019795457374443966614521985629859215555761689804135520649433453657033831008101378718474702893771566885493783789720445928276341928148197043469178403536644740913310972649348998811072630898403223989777110810976371063237856852534758853346088140367263059971140437811565147229770980898091559159928064231880971658368038054472940063949093235490039558739060926160246418112370308107673617293062533034128355704525286862756111915782626087435096161913699552357877599487294064655313504899990099910048188040208814107488322103995919796652727546495817434020433057565956210571619462096708974674498440888764680777349153655689369816022120905067160046343695262403567892626180016866741784259125958415766399477120708387045066314399100744253122716074862893682591152025053629186333348400057192052239360001135079910090914354484298998700772441155382012708750060698561265327582777771620975783004471944683573255854311567827261783441525867307792130632421468805987420070952768297436782043865130312522325451747550207384551472222753471754706685749630806008707656761581724386795241924586699175486583354579755505047699662367815457653141023825723920207338365908546225603880243803595535279329785065960945995605722461162745899596058347658556841474954570800569006407970004103096202947397338595112189608945160461736228522636315436508008787430616319314290522385286801867206021268240496190321794948441829572224180545431314251739985003674042950502344491837940237284389095147617621010447604119757344353264527453236630968784951160666595841764301180857308886752481744798102959127631000519885645371109475643179878996710195407023666830582714273452083671277901051454610651727619794216192413974440488696094563737951381374145209349214654073055687768203608644665432148722930723808503380449851040108060087434514373421896750251209772066810641697385011304876441862400800172157095930584119290334438869504970145974554553060651190254712327976335115532247704926569196929305819264464121708555881510525469121029245043884627129231335409100690169783625371168473869309946148520055992249781266727544172408973725170065726191340808986621376880359678295437175355689934860725716146931725378191371999661901464216587760248908108378622438322950286023806748685845885958397527098216219334754179487364926914599495728190726163465051060792794168230927025671240094289408759161033468931646412014497894283780795725322852596056556160719258136493787100537815471019881364722528763015730275656013331649156460138366786678599460295917686390878260034168538065897272375084045783289495439848932892026218146238338382045586966195281862937566648643170305134382299259021702955241173473751358484203362627330668000805259589676019794896047464164924298024763562340366799311027133062625332657861)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [222456519205638648858436107,199126341333814416202105467691526879747391652961002438094072472252,25110883735725867674345980061243750227194809493023969851368180,1938453072505124126963317885601132298527477,1938453072505124126963317885601134714446582,124961793134527297363079825343017149224,2942693782233417524085190745988488581930014274745748579113,15700405264262248925558997399857179481373959000,30993968195031113955200339623764839,28272869465352924479953509249493630728669306658197538801833965279487615852,3367337155829680722554127016885,253228075402195085529418194936757117886,42075580170734567421362456808885062417395987114133181064390996205391471611,277818793472779713781462465084008489983]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 48318569575985685744365447091733197638701964212387953026217054808669061667258290286792023237509304258681357373269820078074485636634989327634734125447614046382659793120339773709300802777089934153239438978464536523646133216148868218395791914753544900704664450513356045248918494277504521192709460549728340236970226335363301252295340994356656189195081102275061527810789828014983093110384090029786779939135770339021597934898797742376733080207004022192102832579151428928330101196644359182831574457484558468646659136383470717220395867584862851093084305115971182140674355833963449107444929893029842788296395103433953078640577846688613942539939788341446703564313447268419874538427889841665980437396953054486929262284259360388812687698435408281652063230333561992411365023257159063534840085840082081151341975714512029571803633012663375935606934860328987915908454001716584188493372711354672473853798895549858747959519603911606592921489069481130333837981718140721480951890553976189569344794921129839496199816903350796828494816336936703651783717308662771895882088133947857862105869907972130067155823492836198177640793156056511473400051323196133898075995284634497323379256119346321034718718342498144025220365014462929065102127838140787048031103907329702650577303635993628634896757887914632102066852678332730347192910160998424881681284169799150816982647800073849699462650197829045644648142069357473671998676640400437602919310528517231617598450284962069877382446237757357552688756604294046795524618863045630754747274009264966189642605218375338247453786597952449730827395656351842100146656290229102566473261670206590867023078552077710798881549729675986530240360729083093499286733183079884060451074324544220108001010890242307673524747730185044582037845238629256492795524659911808936206375220227666266491356825068707192092047034989508976445749557615525956438907401405946508438431893676609962106085487391514684577982376245599911933116948465317329004717223151793779131448032970871143024973363203980945526446636771645692957559037981233501229399480062404441433550229125285115692040371820586379002039638194294145494406807329071680486573978009429285533065922574196628163275302316148072252765080934015625116091681106301848551809474389080969402626057821391685223400217825372198406833627341020576865960988224168185971133407828135256547477180610268655313653140204668798579005958460937023365753387681177680399019069007253050666153791141674196972290747135104946337615290012556752213909034698358332050416383449937140093864183189029006290731561342700078597088048863959368351379335384134660583128590106158435573778749094971571339952249009581161845539813040083680012558048909692261474461608404842253049413780618025914784028538562011522704070621729303339331406369157965855908561952639861694580266289023970506054671457974293187541281385095642333634229853913011573107432552086658)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [30911630298118483628291263470298114,34388009956585592350034,3065293424771224081341061451247701073699953484063121237428,2925366508585113008557687990552745637820803088923560305178348146025964,170158709047082378243504050724152305144,14246889655568761906060930121730806792885101373585526066128662515738109439]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 998569993325578463278800321355880708647461182157642937328107791903849332492678723523067307032032509824637104944077788948249957014644562150449371869090824158930015964165395332439973136911905938884264451396107164284685623715554402207599301963231248951915247747544550901186395226749938200546965730539778831428723680044174675848331566405803838643742177972016250731123625496122840275263454935137631822471144689402904448289753843723768491932392029943607031839357965769568931538258871688194196338774977368127986932314737905086766197395507801714192466902195061336568871906767621763552624786791765376919003318787413726638778910339548323104271557038709328128369093929044241249911754760555988945764758642500857244784839262629849138509725564515949256560153629877674252555831866450675432016494229492731279979614438885661009892068486818601256680311382727006008132366096073704976916834155926491951836767771336805663805736116818215698730371272269261323196530825092818839949237591797811142917082304920702322689264691958452670800836089367365019114107492381132335242822207171042611713868152241368910889694193010777216898167268013217219616978202832583834626561079844593247320141844221854954795587167758913096024225128061220253307831524490706229670585250993673855929201952674736850537073447701910703670232062760916514485861496574255435917974500348047731903949785179760354909628432364051895556132425344796536558196516088184680337264165448583422454009104763448433405554634586981440853249750592506778146873137921510420965906195381317289386683912016728001392401357348672034265192389120869077839826516109327386990643268579745195332832579643375959334883387093032607136836115453751634141996743862074945619741119741149294041425387554941953135545491965224950169412544084725459657263953813369448344159261397082187442467478092063165481523369573112603168187051961607660520182799898748259065689538541658576749398909701832272256336345821181635776931961315788064104261838010722619114133400418699129679950295187789682539204792028104586276188537512315953256450970126813503112210366948684344181581161371660711315590053379274004546532911774019361859695718475047712570066683416769040646768914403270033015680877607353172682006427882667749816838829790015913662657301471675445169915341712997165427643504625092812594902707395802835446376000482979065293137359781417207616646295946476022632567602675798352107184030646458362796503284857251134676078477241504669016101878211519730958167015655065164856808922764769456649390864067332651570459656900642926269515541737882977632556698916146959705488664738022580375230830523624924331465270174785861729599357238495771222212184503848583384965203988917989597855010545745951151452219916438063867152603511808124179160044325875906954805973395213064860004558810348816436043558016843414267946384035475389991755132)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [212295199268590836316853562113718368487780789602436568747448886816,18824235340775347997534425465775687,265995558306801545015486026,571738715348875703594517844012390626240761819818518205,2139382853850444941256790140608,143571552982918521759669971539892659914,25111374155256878862537563820153345007862935704766375478322982,295005056259517751550961448,25110883735731348929917732188007080225895365267704913806387073,5661794512679581476766647112736776707819660051000830997511731356526491,309521021180690184077535133,1608233624694509467188328273153056638767554735050862113486492427166412628950149034,1808404685000944086647624334207661584468468131778419297747767821292300744976918445,5174360963117194696409209141979780315047684016,20320426407833362556274789054587296213622782246240366190757994851798771647,127327862899640300838043050027830409622094771100040533309455064496882501460620973910943697,20771326816993160454655685795014616,2480520801737471015173916714290139305361405916410108299196641415686137,5983560075668193943370846589281114768643871168196397295615]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 468210297884288543787293722577581682853761056146723395775633059849077871812010151957807429646352990903619826602108621538565517501967402815048457892619783878620019462707959710132762904609170936168317611176991556318218433023873845720158725120810732769153972898541328208639761533922168472250493673832944778567113605970015995115791468154746833116441694936235126281118577584825010438058169022357216426823970034563491699771490314761719948039684650010476813453734722041550445346719734758326075087124063070206055661157529668226775511353172684128441097836506948420699812981974859073293349468864363246495879570430342344340438934466771035640956010078258437033140695681795411045846607141819245684137955769020065573448649138436348083779401124285695965299436236000975601285528200623919135178276281927698553689396304210378827515304841495726724062750482500564747625895576943183635251302479366116142211105642709546752196951198522068223750000853191546869685871868314292675387118817546683691767171342775446292305200701868363007157681695654653400816021142008832962422743260111798314501759268861052176688859550439306896703124227088502303932744362287452929227590110943917008916337112406820678180179252592969484747453962299714643921714120107994803229664477711574502801816028108617609581262230862801476884756916173159709384420847415470450113629767220394597613369918359831844338144508916725588110642644050860998502062098192966633830325417975014634066986226656579110435541865600462847347246802132572141800434747489422651892858340711620960492713508667579363455793023667921205968765379288806186762519495372670814085975021230910151136443719894610429516973391413967646840943962679074092564783528861324308174106099178807938508995469348525981206207454905244765284114597458334875565172671673096344246911116483476111022872019510566205385218144133708951464220346075588368467424303234012486594421770428777151550769249486029954065147773947172682683667248635658227327825423592308573417166181645625823623396471348879880611673774631387218696118191521478424611516892159976365902685245468418393018175411485672290753859609844029260562929963070737660882558372607289971827397448876544369940894960456478299615934249720546347623628033623954757728870092483009634006765922595002471935186824969782813850199747139140600607052182856533492101517469746559201045597058239357922609898027467510235082309578804226905866679845529760300914409881060299942243124926410089848214362857249424019706969701012564984885119542327797632411567887239563543635317812946671951095445865381983276800591476312348838202819534805830497792937104488786548056977255826132681486038965994989598624314960242996485137279218089425185131307474371495444585075204162527830549406974235232043490505188646238457110899234115463302098913245359349267849412720508271556527157118144929474186167998937447698508086992897034954412291774532917217)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [277818063226809448945831058095985027085,3065293424771224081341061532416963241265526214057177278610,261145687928841642823149715,1197938163022808677817632328079687233104046,1181544793744917279282357325100405435984060,345591312190401812982985115753424896919157210578448544210722941412910020323528,18596551996449538074915,2535528505667036179848013310252,23965343830276556662634029586702164641511691662549686439812923129805826363,23965343838508096966020139403677954487428975600178329317006614611680717228,49016220647280794266641809072446484123364003667056392689609150,13175087105235533488902653887688253721582565680250096254868107039708659984469571299839]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1241259386956745663342425540691550675851317442619054021919974070531891697581352123616977079325515743337638844493964043247386524729873499592375916650668855208703010999876227935909702847444696084990554275408867975440101353621141360299006883906288285849727967674905235203955997290817351549227842515459143678055232451606220991553461690860183033242740606744857922980333214191117348926545167416947152602775745419332948157843097436077037175807386804821661537178147844759690275671704321513900180985436997283806913561348243289798691077745218520731523415685470069338937480559263280521531127399210750185742751454896337620776239629803919953086506970870022519335488504110403951770094718048038010584703039896828970938864480519621583696163930023158686556108836170618414776099699976919811386876410066841565149748183697302198436013580496560231674949113450936851042553467730960312891370722707964819865119808105711356186064197925900738038596977961707335052202137188691172340246850711072221901162175761727574404380885310559749752098321962222936290683887211857528613970430455280285952672310623132795349538409801856727885778607062612735760581652573850208825356855647979523907928286580775493791259875831480020168925811164795363217473430515634389773757054064212054425541509381014048627765831480196623089615393599425982078761972738361521841611874685824597787808744912859773338163306067745138043630245521391201346123280859411563033338739774276376812546678008578204910819653070875091884068876880263715558988660326085792376902191840307983425493474242112387679418563925503836373249659402834434345595253265979061450957682054486813985161242558906334954880649101961950968355354847414873688739507137380210364007994637855331702790094102656205599670813504439891680175433374856400661123121370080657665539642603921159360579561126067807374858138571767094980504743687867187203343045714442169606877882443709234932941393510120545024381421563929769074805403858196827901565507701169013803532256418133234702159649171388020292445703547681969131461925248551154042514686898568247956283180057432977882230553747362545668342075596951511333063084122102849512990203626765219151453728551677537342286802969251434729582563337913297008770071158907896710664423745962630754592085353170712002713839700955081245055604720017391214731321595781269782004962527072491399192794361797138459476635891514550560926440544864800075993231206837150710000003911099941018289250504839245567602263584542333413041719365723592664748944101700680262173430582917648013324548446027793406040353260715244623079497217093274161478452774301787950562833814386492204646747320984256595122892835244494470489666861650041769871489151188280639367165546758847855332222932540682225947020317197434494125118648138814832115318728156807030706162641924126237920037190510469973455499337347431510450391607086171886705691855034564)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [1043071838341732343068620776298086719316711433623544325414873366147980132233039298125847751191,5174322840856977451371709639765039052998994458,1043053937072997533308532486030912100912818608763682222037935993291726685747251226004945005089,85080409585220295445897991634620672549,84415795537805400529972387965500189229,139583219716643022757180117654748524502697732762204,2965801487250690764927402056815452146212941465664529124986535771531937,6277850114117916709369285306512331933640334888129493658278,3089882205865034220790378797467198376924171395856557697705,20771604043012242986506035001092832,24795396738501280459491,1862084285050087471287615646437,357111451480933378079772972149196229000455147025270744819286829852,34536232504480978463518,5397422868256819770357688302587926526751828768,32468539656637070863141,302266581756288517379812146,357098796353415307520164887613960213919441784116055692914137918261,357098796353415307520164887609972448762824868931789556137750326206,1709748772392066084601252692777931713113038,2925353339727227286958099866248453739472658240999591776782642699201517,287123064924724095604334960205500673007,1941288267277288304173486992368,38482503604151073010662420372470330279086467143152708969075379448984142072147552638187985491172650647486636125183]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 59615131970634976802815930510253152245624837553332478273460492081302642736464769173559271965197550257525195621153350127988445945107583333866666748380696216502351735912701108724154935641398886995910480212317013158616252786961814134198371557533609588462317626924478505447268096246377731462288454094399283959630582467694763905905544913782008829094516711907972098713701496555317001237649896560081618113175495421636675782735314354799540098999533424724199867557521506167233784663664963962719506717362513763243162588118324663699606477138590341380139212156118374641436452789588396168885776914167182763900510416806000547654880721947624205348795654360569868252768989281990965403941618973358315531651712846446960501152246101602951153668504538044908424741729280565270960025744407244107045508181437582143366642462052718412754995298200244893583592337151111144056638849153621877374211072736821694614815604476812851496119424167918605756963636027081673778472143736035020736332705756952130857308024705185065877371150076496879400514927121908986119168761398433889466881102622539001523462616295030464982084396647618398547810320312186893502224331866538509866137695433327831524460187745416023352555803686905453590614607950126099388374010911441504608370708729821052172541113408147116992410179585178172521355926025517976130829991321720214775102980352926434777241930148201956163746799154208237156261401496908826828822470736311404051597186235271190867448084074619831722796420029748443281050213708652139169588043372073426587039567661624641324494403697242333249701548542018888782264473276026526438361132838517156925901049277852413376066259527750758643669874559873106601389740757886107302811898494338949115237563972305717809180108185565000053198152842876507717424138703834045637328533115376018660981446073198536867907950081998482139727213641712628419621539377689936477962163704405976036135738241642673764378457569902856973571285906945163339145250358202408625865487373591501930634600488590816757274119241731252356493675502256431241779123532656038190800053632051990355128136519945716231987212559895800486543407234977227560634629213135931722561166109864755091958769267845422319391831891572503001608126927368819672696300784693653339742215435026095271488799485522788849383217366663411357846525221163513819580417479776906553337051080806716132146703000808917529650392267203197109781974363643234002463290706825272241545397852873630751145809488197965753400777357535519366964406650316363990849830995476163882530468794802303536728697075863469906232450179241601263816987400617842142870893567583423590407448096773234535403673622518573890903494270974998593101100604748025386116228587688031897493844814044137566889570866578259026586684755328605800268456738305571364285041301782571560232770788504146840137847469172015958253460529629335779499560249364810688752192336686771178200232265139374499299011275263591485208371784)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [236621812202202102685812492783981358097,43591161664235267031270127882076714936868270133268493084290463,261155132878006552507346343,207357881637185557684062692001241317966012820343399925349414497736,766339124098781596247067614757545962562179412978855384,1862084279737208899713297313241,658865095573719212306296994030896693800411,207357881637185557684062691997253552809395905159133788573026905566,207357881637185557684062691997253552809395905159079743178475204065,1698675768581535586803420181459373605425628479207508707751384177602045,1862168683344358253462653626579460190662143]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 411994379445887944093553389880254905489340626618751765372692860670562717447782318262969096890766388019660581333115904161532835181900219644472439371239525377386335957717240737848100445028087063098169682516679039092765775376461012396954181643869392645743954801332119887234445998386769576965537249115255986749365766700841875084244322822943233701076340620337633117632821551584026799122495635065723485348177564267012260012733203550307280469515183181336861711146563650918489930136157106444549740055088383256260553959997151265581219189265241775083634251110534432169634106877210378739112316997706612982561346485959466686514973791628679262048569258295515847113017557335440364589777711185438016799156160298799081572483271782443123909748704096008842953340610393661859333691039033562403345145312226164181509372850718306203335468683988877264297487370568972848862341589410620028791655430925786299565809794397467585814693044892895390149139967481960007883526591435551412362787277172565654362640529615855013010892434235004697659284172888716361858527151964732594163857969477833467034620067728245394643894444636367570026756793237624224351682070356335098242391574519613457425525429456475229947982325582651001187937057838400695457689007510971776607447287989086092191712956710977234265997151554663478917426732325646556363422032452618588388076462364931926407459530526361725404749295164547316084034064864428416758166512245712670253810101982078565890078730253650194958085816340905361536871143910761162984145762418993267074564937654617702895632448348607127808653098286900656787886438631463761702988566874642546975968696172640887881788336933273263469511147828575582854216453053528841088405346653490358164047688467047565014004575101266517250968736097041791182496249658852367376412224934210614222631339688195088383010336143974496763873710249482215068813213367447652319899475000513080467053515332577842377002264479835347722601394451634702090538594457520761337081193497899646603816904620772272864651524172740999080135583373992773464167421117914381716894759345361908609836846270567408322053626693927818569083931850405752598533970708538844526702380028195499205666346867919690680941414246929876975536525783171359229976194196705653489438307550213176670939125324474251061431595884686015058199771832009463109028366219658676041735325723602614514743409623548294779418765020841044654939991999231226988334391384472084081839842760997485122719855817943235402629015439826287235956432926282335962834133015846144482368201093902326100941086843762664171256072112886342179844280463534046963880209970762510757966015702962741046039538338244854280062294601136785907387790348918459097493765495613747526128542498490106893011084873886982789596711651024846941783677178514591214285445736554965034296277670540)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2139382853850444941243904978499,2030448966096610019133438324293,25312241410789252646980309081695990333178211078989224582737550,309521021829408666232450703,20771505123888708074341511910157968,20771534851374907582130056791617171,3109858921414632362678894292771,2060145019929677868381021695957,24307414713596372536574995027389181571186089302725791102169046,24307414719588529874063462220528342920648338090079131067903988,24307414713596372536574999015154338188101273568862567489761276,5296675777403424692038299493816329796659109214036181544957,139587144321126226396159828152076869268640633614335]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 102956999661004185619300649499947562717713247191894282084681984577913388476431560308304823913469761378579188913500968482797466415805338037922826036973542625409060410343831721917249080669278060653913604870669640091935578918938350637659960862742961217415761518341105230326881924951723805085349873799928443105758049081488608673199305198894187270455441274791372050365457601032555962257079289419654998107538724407999516956839652826535347733031646449546552226164810673096349988047456054216874027231541737337416969157938833003099645190348562715389505193025084259820682777184499558140241898130486097782292360512197171421634451389477465372974251477431405537131447472336848362954179161602507795945937140385590880732877171701294254515335133452906492233726903405017151649791271716094466516974503270352746721232108846494973063159266875501225762029552400345223752385017100134054663283788153419972896868135484784201571835954022567309593324056393979822611517479386569978057774036774557990444977094420178687650486899325709512860238936619190098012263245910533256946860908963767908667656239089676494710648167530602260374231099059614594779180563788751240723513470820232257540851655263448746175230316030733204917876576969128329675046842650233470336471189039181167419093763916983005758700974443730221484156907258240467138095444544965182195024445115263247386008625137209882364998166390172604349337001170792802387426302405769988859567636087328823930566345399005364412708359747941470952250132054539952853037553583534846772399025453407449444306150747760145920675769463085306911321627328133006897231074095996731431303894870790044720119765867804878862095988127568935737016989815758704356160496373239959042411050321164391538870969081548678967396287570643315995543105997110519655284787762996874923770548364259838067237216680731811905825743477438085385567849482113856370683143016694379295888617566301884913540977373002753123320100081997294049254333978236511646305475398006200923134571821829379471096357114553879105988807874976470300721870026587387546675979169465514209078805416548796973563604462386048057678123664837257854022128458522701604551689724651704902842570961869195797974456372227829457998707527310655702837449956738626061490200984270007959729243347471508807064870492598661740020146438530795771944447944613563881129491740774684737207317218935414338948829387323174226477581684166017335184617702369025961082306877476969242012058924568644423629867914161478563509320055762250060964060097676562193511673827741454832166896935832467572074537042297729683692005289773292335541652206940245786440369116590818718389023703878307863789376328373644081469158352265810593357785370301323933413185141190590996402774291068329493883309287964680596598907989919034970477239834816062046746532237125802300381932939883688262838822879318109423552947847591137906934)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2967213710155807194406127322679343453513926910237426741329,309521022099644417903718484,20771604159091850724716283287859285,143573175942160591869517693272168624273,2476794181337495890579963610456270612331853054549906583713,43389803989171882058635798861705644093052434120033232408965303,2476794179144619002818380729097208037768967715654916534601,5321126860925812480844548356382218359552310201911439684002,1897361056466304573083881404040715486100877691590767263034543595136481332048327104,7042945537841808271902736541512089350375905352297383438608971034851933879254613389823]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1904539738138970486970145013265752587468895435114057588009707309929811040699851132171232784762094454842979347730632665772640661366901427849571999349860859538297898547698081080015915688962858113543966923484474814553216519876371839331732311912626570250335845068338239197261700871454437150263515684005152809575988992527873148921924713663808364295442577031609005332805998990769056288462265379388329026926286172787222323923966032663264891696732920786014893396208502999719159470345544771636175514548608264879585525699017301725637963566947317991040825342425124126703165308305115531292329627968870138808630447980703594974490283078095743579440562919533296834773503783019416992369488835584090009755134710081414456862664659858122625303116801592863790614487794301822268101844191791736094620265904480289458517441817596417872047868302144270164502021477678364664502075637468952720918988380020220543546678730476873447041753358862394712738860302935961151351469591935584410524054924448886150760050274190396660833870537446562425175868688682336095295971206954179415277027025151750591408470433848353758922744181189944774756647074614424108625811491090513859851150206348196142980103545841897801719514431808508111993073581367956916910628556233320864484472961360401713839161750671860793441103778088160220574526360833570996361108045844505862254846111179213526245383510630471063510868319945389757254405778294690332606097385233439464864593740766967728148959586587598720008926075937913164273404232177280139003561473513615599246000402383924581839248555454315014148381628835190319000168557391530082940270128053489081313135665659596295292937533136674702482158222585082017732217962623481388120916100613720737033309772007848693527565184392490234048785835804866659117279105782324153546678649659741348582420610067037265578384594127630651326872928580785639433275787009685285853897752306381632401331565514546042778475619982680547577850419736357666198921975849838732970808025548295828402554748380481021971428799716278827262477203793274598259122739588298506275244166198197854220957884252948568455371285667628697425091322020508822713795937809892355767317118339985485749620292060129224426786778694568314834117169303534909049651057093506741980811103274879083085468418853371035504293456128312058368367563417648617846310481840940908440092682423443224852070292417408809676764299996649102455953232278912123750616121781818733397760318843631944541333240129209228936025958449666504992203815347171434187744156877510710012139859007147773361201224771573714954339500449527761214292689815472902817610743205884087881556706682800277022182630088596084055691324974836515074140013280277258564779760470014654825479407680882542092490278102558631459388549808920474420475861322376802620508959564969806375947516)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [302343039446364624367478116344874028047969689972929048,454574999820965605759808025,236630168396481928782963299904695988775,16714448743360997212434284463813161,2476794179144529794401708799011490600221366910182521729578,2476794179144529794397721115024135852602655489001680695852,2476794179144529729058854287049441494513958761007673405997,2771054280924973409638583179761471094008866118889520656942,302343039446353726691754673712090026185785981567922735,4340533251894006427759220780137660368402992606069307634224,4340551210826125949894279667016884786088738138168395723313,4634568858617894272300008888179256092332224040968135012914,2476794179144619002822368494214201199994396863620804932147,2476794179144619002818380404499423798533615505678950101556,4340362642038870967476161354785028400388410051127970787897,4634637703749360672551081757756336599014699026785398583869,4340329714771643611495206258966396729077390083119141515838,4634568858617894272300009861784444340885578466840440631871,4305962470803567168,25914941257100989417200924318404359320574243867613099821527617,25914941316966654823834662013433681870386775418165270759502402,44195945704483312874884078749847056503166923291604298041029187,27156814112127991050821,44194155749691581516697516200519344942040456604309587593687622,406477995644531163086802949426193423945198600377374884352804155975,625317445856059864635145539195141230650222041361733305653260350024,261158970233192013135508041,454574852319145377717318218,2561484574323200971433440053060580567643052780837126270108747067191888,3451235228192005741595001915319166911782472827402623241800322906223189,261150114426746624975336024,3387157494937410473054398378585,5122598870948652945688118719658478564947208873117296064849812339716698,222465965307826231103484507,2139411868069124898237791007324,302343039446353724697831510772548651221299007617921629,2535598632217677814875058532958,1267801729533547841065360978527,3367459261470054914375728951905,4278467070700948196155867689570,3367459261469784698387616658019,148219307371725043276661224443210330724,1040019230171691080839106987120461500543589,236621487644023482079281198804541829735,10385792185695836846416494389260904,3065293424771224086785580620106458396094028411999738819180,2480578399218183729975104357616975416236810264199769756338243909087869,3451136479436204283934521879373056857228142127682738958923874537992863,401540878193847365609335324113367322787266854819235989258426806979,9946818448222859322386159841424130367430652628,111947936469,253437432658078700956581783230920693774911782596571773107412562649,3109858921414614335079802827482,1267796893830773849479407366876,262354613460140125080580829,44195823179679524526380991050185638876715555371871082881250015,10385792185696870026214208710013665,114901268596706113376784980120232050476695366287162859809057107650385172132579,93545249053028080751416586306079157500159229194981,295005056259649692946297575,1671701010163706645653896745442846236677513219814607322163454450758384,49618552503083606454355069174237352680496986837137655544836850,295010369642523277441135348,309521022099574049157313270,3377253974623127430855205384951,26946156858497264764964173821246115921056051120582221288274721089523970809,1017766366024558415000062848292606423134966480504517373,20771604120392646215853163745702654,205708359612154060896947759244785352342875291321909738922748048196,205712377079870343799245211281889341426138878583414542243102618587,880093543457619187394382838704297018370450504575082751212570222261024474524179188926824739839]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 18572094548252055950627865145607375674687666177831975606780395601897461111888394306946040193755604464862796030881080594918209895986373046707011295537015146643470273077901033120184303064807014050789890223992199194390083573993612835548753271648493665668394199884296380921411784071286685457773773628810021186869394291847094831885013274132600272294267104560897342103216956699779213063624469977513439378583804150149164837433471830456168284912305080197478602315718583913308792898217781796769692349321206626953937609220881703952877998375803180746725733342301139431895583823463539411174458190954670675263209355165923227168751502129457446239047724047520037099537366644626783287270946536750964780957884814933988062375719725834737702452773701091718271027428960904613867426907198532343645005226393066847138613272953279544775362511242319675693785928066717580625055757548318663931566778073664649111493054663964712985423164956312685292690736155258390250780257874401852161704481351885491910976414235519089078127878837082663462804776873046304753194728132307290657052716445044029251601725028270872617229023311651784447375014654872567846812033377225604582581859637254874611588695630855614966182882191537082412182435964944980836185964261558916104284838833569443870828167438489502335014487003289092725457139452527358750238092409140641873797939393901259932376159474048654495634451462181660119205014190321700253658209688954881041769382782922638136278651290517815933081430731292136816454199975765876042528062115411392268392062457448301315495174300175116864099124506102054238219511702694698687783223566687045084573206489303844895544484885120108272897660498414071640589318074094663148148542954396751646237338460675146131343100862667566873777486733134750283261233246858322302113364147224994817770639238105190807557011884390056739112776749328388111151264053552658850917198534344486292282536044521930659830677978544572718864287543366283950445198327686417981460385158107167283822180812111658937719772656444229123018161635047109968289598787924432077339647471337048370460563826273106807978091554660752478533570676946246743838727912365320928278490159146468977938046105173254824162987496257777164777435488192682207761453267206392687379930942484328552418673416371476296404262086715320704729079438712972541281869457123583336908528458909589131858262462202020506175005194897651095728988136587765223179829880305661683377779441314219773278138130606827387197742300713779481844069976599609078706493985977084871484686201798809662314831571415363377519068785943931067366411195055851318683468693524800802350987911397876276780504623468129405172518887183565757766379452279456568270812899897339950669981820224393890645871686684556037599412993956143909295869484130819863611486660268907954617322807206438783392415676382300947053837891877315308462318879244889711125276427539236835151912777571747108887198674202508596200242040837114949153821307170541034919253806972265615798217734542436680763853616952052125453986849279369985760296426255556203210014457592092338549868501267803952735573290370999701490882846193873894988640509190740568679896297627695141881576)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2198847497065253061516075758876,2139382852078620761445294961949,36907109307416226159363636839393257256230934705439,3367308141019678125708656047395,249912469606897050685832703600873993510,3050435389646270299072333772071,171899645273911012010002873214385994270685146216192332285880338710209451160875,279811905220483191107787495941193790768,8578325284180245179464961598543928290546019726564628288072946767867636504694211086074110200149300,2157003091856290141720324317358417111891099131750809189669849184499000,85080409278191818905044700130189014342,210649694220850102552513506203504523209132272479762532673639314876,1725634067534466494892664141587444464046286681126852852206244712314333,222464194294377922935289310,19797493822388461071114506871928288,7343107361102166027033310024073182864241028208513728260389344411371195175705581174103257951401454,934086481649918629948507604415770165355176378227201919697186163168128473794386109678747507047158226515455]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 31418626081306139944745562282121970283739724722458998103097604228154358686235749923649901974404819079216113815106070729811213181543403686786100631953561281824300764211254717023192974480510336532135324792466772915928097371786971360682949334264605377534422756386991997629523951901058786687397934675407421583508623677565791646667069893139470066200722753123322389288422678979884839702858228079840217453143467887712360713069063518072860442468995352666606858277787068314531941834223196995144907834316365608242804797564888306195072283602095778933758009273517504674007489578521732133190869287442482988153712664753684326263021362192381532155212259283406666341003204910052416807436630151907280715782684794063397284508615789972781254127080402992865136018595911290436795893910260635694921065523439647433255128500853741661397038650909319507337798702413150703582495110828515535726824054916102182208049497350391133832538995228247088795778331502939465510204486858784042948186960860840850192784726845673666611022589512351934956478306359728090932662723003580251372373077552837590582756675683925408014812456573795679598463829576698903633849004117892783004466917708755736371760046942836048621932490509483765615196279822874028309043393422644099395948339516010084659404188209261540250317131726608627202486154492774158253374824855320357884188826742658002513893614188226942547181711832306409678977608390118202399999891938028743428825103930512924435390058863198883592016056094876936681956112942608359247404075825332640426674009374131781607596040958658663386995252132749770992300851137049538987291344230306551731475560701813598989841647058175413488817861348027907140314268636455845150816054348169853303933299146230841516433328692794692185024384174390133550131441773276686050940815403203586010298146411303689510238911795076827367283412028593137189634023905751207515891253197748932917505296051878561809271246238439336423304170492444620779404243073854150715646105833359689835789705628722217046863080042225607510459658087899063052435076245791490392158593137883069855023788258752461905814404705106275116928580606825595391103861221439350339512198246971378876454743141940859115317660580736417932167272630580917823549431433261507354778798812721199971407450788533381620246693214614857580809994128198972518367103649521541449419352267125444529111310432458168211804206645208902194138659871396416694366156578187043919343047155029192466059935186624635521471225963352354331509891197085575360107055955415079047010952197846837647614434991062982519950933339694293709474383773394502756415149156694152906703808805534539825342055810381335695952560356138082468122939921907069723479135697561762327588916985962819516124011968888233537868202990022077011632403088012241305588119694456134719328266061719090593488732795037273222293233179381295647660226180237549422690002575981218961129)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [302343039446353724697506912988309415869104425082713909,199038747486211618409517294706514023926690124242501719152367549786558365333309,231611899083099874070482728539246170744944033591038026347899593962398004442979,207357680769930025310278249259967459268418499727846089476100224945,25713951401925346673930721900847821152424716765716539966126064,302343039446370068885348811736536483150654393213417457,24296304135562497916735397816044515762333032802827450244702832108509493245,13738282728637984965474883658560854718002395135]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 295042048247428630570023149665225502960608406515936725333374841128793698023205117114983743654793170142323849712499145025500499789391659564693145596670387786786371095007740636682929542140408470537115330245422831247222451584523147779193563627652078076565528348059661828908501439435226887673590423518235216123939109464414247890364093783630009549463184167288879554174486142711511601976493275284212463686484901373914587964106149498846210167917253925836993318339303859080633964084000497964483961645323658018382780540643465460304001051994944394854283767158336192624755027758367635656091526813078471378521095983001530216215927544198876325331104268744111843893941351415790109680996311398440677241475431474012484795492080180880375872579935955279113124043730668733325864068298691858682650432576030661738151868133277762263912731111589062032271717817306224036008672356572182259182977111058779432557566620562263406094566595906589348773144153265157071400608137163829240449808416829560097800516312205469797651231388027573220984148172780305805382799639691568994987308212582004095650484051360661334020232253127011450501479525405345518037843630215885134666428499533215694939424685790514303116820072839047223308371556716320654474189844448321643461483649814019893901564987747811276369962610448424965201855175139625737851304649454019306045268452620022992646102837498123026154137161731801912309488719609479741934634990148674818928571848292936557526925195315657221308366507350658157068192143938901345893851441663100280248323738838446586043625405739637714056180403145510977091865912743393520585738500698220912441303266183154228983488822012159165641056886572178751759184184487224109557461312750276421506166830181728979582164530773825331483803349362975425477934341174370086314048716179408209271524792843669902254019398379418411253071723272060934443303949172606810622388770285729393119122452338848516628077169980249109296939157497602364651870654109710858775876779480351071907621098598062623938589704306984207840987758520042009194025554411834308794524087224076559314871917875566505322304372461813088597237783312789489751199178574554054511735733528265527648220149509895235508670435963675154685858170926612392840555027342412927154559319962072181095188722854753967878744029650654993917521426546371851793765372668269184807274534345810119071947864990387957549506866466331463061229719619908331969602846676672803876879931786465605366900946675377939503812058504737725766027538963899103777158571686865015035343013706458053854211142377463545469569757020865301664803009115054365749234826212035652602206394345839479459570486084751055499667987465841499774172990016805419049655667535950342890661078990668014072541392191402196576976904988334873304114152911374587071216001717184537843930997750832391850276795597373215286998190151387139545080326971411893817188229449085)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [4505262366627957294844193950121240624443324824]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 409 s52 30720 (Replay.Compact.unpack 409 30720 306539507967037405476154096851155445177417779982495027601116867866621853795704622592986904690851076056147143566699804816808256475800103233898011790897016906769285743277015639465369933463145194593175753808528667132880468652683682094437008095678303421061949312501855896418658369255051364888852084631815887058289405222753897452967861719423443058231018075680750065106814916876838691475461286257998522661517683420333704366397244372006882767571196407714642181172703395561640148425596344929492344323185776253447947784340096464576271617815108490908484124003609885967713960523897413814009076349400798752947031562757218059719684964982584648486309569506132926938753950709504670617286805932800477094453466768737875794675449332272294279487177342287371943452568015644010822449626064008073674947483694818828583257379908537754495985206722639926220242155120330937843016295517520250908428881577272689069692396284929708891941660577641197128035236402346695257424330954117075458967632804640756563074176611596849105389440324455167381483936995193040078022429979157027464065191087727776536960769805496490129727175386005395353913662369769374261001445027678152257705201671408859626593106066482230741338708495099177628034347350078367389840211295804740710740671980460256554576376507472377174403389910275892085427951955291142876973404806084535420081225742276818009731205819134590511499655425275901638231618867030128248690740816462083504069490558722811621433006586911137271128050951008814956006264681173534300830023575765121136456688798845575347701603405570354982159902769424767710293735325649299751725267497942506475296126393859773779827638173022911415698203850617550813716042981616218574154056213196676192566803102044372353611364911273960959479339863980857012551997473226205517365934382550770763713852493462695677866317495494209572280657236377763739574885954109149572064238658645724507191233662686581188966880097342406172975291806984094365814550291307342985457815227409790386755716688565894396116801695729409882846828317687299626977764809095276718300224550624834719424557930426994588268742504170577919427213564028812308098078803917815789252372265698734489275373097980502985592845200674220936942192785818080937454659342598402360616536833467684068213957276597)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555108543321091549646085685264 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 31128
  rw [show get s53 31128 = 2555108543321091549646085685264 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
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
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 31 = false := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 16 = true := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (2555108543321091549646085685264 : Nat).testBit i → i=4 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=33 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=78 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555108543321091549646085685264 : Nat) < 2^k := lt_of_lt_of_le (show (2555108543321091549646085685264 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555108543321091549646085685264 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=33 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=78 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
