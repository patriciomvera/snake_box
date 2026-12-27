import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,14765297684,46981746709,49129230358,62014132247,62014328856,62014591001,125355332636699,90169885888540,230908448903197,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,512419937161251,406864672362532,512422084644901,512417788629030,389274098044967,420060960624680,389274097127465,420060423622698,525613539889195,420060422705196,525617834987565,525613538971694,420063108370479,406868430917680,543208410681393,420062570450994,55572860980,63089053749,58794151990,63089119287,63089512504,178141555494970,239714206650427,169343313154108,459650896138301,486040249208894,521224621297727,486039175204928,521223547293761,450852653797442,521227842523203,486039173369924,459651433074757,490438295785542,525622667874375,459651431239752,490437758652489,525622130741322,455251237245003,525626425970764,525622128906317,490441517404238,486042933760079,552014168559696,486042931925073,512434434576466,525629111111763,543221297156180,512434433658965,508035313406038,525628573192279,525630184984664,521231601340505,521231599505498,525629647851611,525629646016604,31947657309,33021399134,31409672287,31408623712,33021464673,31947067490,31946543203,31945494628,33020809317,33020285030,33019236455,26577834088,26576785513,22281818218,66311589995,67385331820,65774129261,65773604974,65772556399,67385397360,66311000177,66310475890,66309427315,67384742004,67384217717,67383169142,60941766775,60940718200,56645750905,302267762492004626020765818,274910391472251,266113224183932,266113223659645,266113222611070,274909317206143,274909316681856,274909315633281,257312835670146,257312834621571,257308539654276,556419732115589,547622564827270,547622564302983,547622563254408,556418657849481,556418657325194,556418656276619,538822176313484,538822175264909,538817880297614,279308438048911,560817778692240,547623101763729,547623101239442,547623100190867,560817241297044,560817240772757,560817239724182,543220759761047,279309511921816,274910928015513,274910927491226,274910926442651,279308972953756,560818852565149,556420268658846,556420268134559,556420267085984,560818315169953,560818314645666,560818313597091,3723878398533908750322635640997,295011697808224143180173486,398064284766388,25962752079892577304330685226324150,305892473645230301950415033,468440545136831,3909592922469372096,2416735833167861125340178550978,25962752079897299832967334202347715,454574999821002989960433861,468433028944075,3723878398533656513549465063629,130083280804198016664320581103066182614669075943645,3763492480381300689685440237790,16950504684325989337030410764894259761806741729,27585315141255268490995351576252642,36011917996005155180774,28883389355891336869634975299932391,345287726633197,111413072110,102286266607,36750057930947762262259,113023029492,102285611253,113558720759,99063206136,111950074105,102285480186,111412809980,696981374102783361978077160749058582122750,101212262656,3733781917667420008022474756353,236619865813851644096680911161841193221,32470161148251430588679,295005647095979992025796872,297431763849446150641553673,101210689802,16771336546733791791863159814827680542777676049,112486027538,3733781915305948501027127824660,3477198968457203989,3763492480381300689685441286422,3763492480381300689674971222295,32470107067667943395609,4053716909859475738,3909597323735077147,249912470448704741061526454027306045728,111412285729,3773395996563080669823899799842,4179440331810156906986159477031,309521907741522755330183464,3763492480381354750475570647337,2466237714718169757560147808554,2109686798245625031410036543789,2468265072334999855,3098725050708693296,114097164593,2416686261009979831326678323508,295012731510465797989470517,20528215269236653302680787537269049,4107722697297137979,295005647204097169408266556,567352831906112,39195906372,24795162540335207420229,29517817253581004345670,29517817271173190390087,324003336069786156507730248,30107896891158669955401,30108185147923100733770,3711348765417247052,336094070185633119124132173,26861305980577678692686,31584104822205959606607,27451601799733551108432,32173968282603196322129,32174472690159777059154,26566410312165588341075,33649960036470056161620,33650104151658132017493,4143711926126645591,3351060798986621273,4215751927441756507,4215778316257694045,120960507810142,129756600832351,402469848453472,411265941475681,398071264022882,411265403556195,27452034198080779260260,391706724319651455163306341,33650680691584670011750,33650536567599693697383,33650680691583862575464,4143764709665116522,4143782303461773676,48701314078768254816622,4215848693592887664,200133935993201,472847183614322,481643276636531,468448598135156,481643813507445,472846644646262,508035851194743,516831944216952,516832481087865,4215875087778287995,20771713134087215073809799312281982,2047375332365407694500056957029581749096832,4486062474086584705,2436561010782828160068721873287,2069153403604909313644324564816465576989065,295012731618618168333963658,111411237259,102284431756,609134273761679,19798018802064361204413032713818514,37635699906033354150292,2466271571725911845520245133717,4139811735620833014505708589462,3050424501049752422387882791319,2466271564641623431916009689496,301058541002038669656854939,3763492480381030438512956445085,459410703171527897864081823,3763492480381300654490598871456,10385851615283155049269660640612774,393640733708712,2416744296976998177242364416427,30506893365320402961585727690510764,547623098323373,275160580959274943604685319674409390511,251482546378110312668205488,113023685041,468448596136370,295009336769018706898129332,2416686261453242209024809800117,36750256177291491479990,309522645467146318597034427,696982703330798930958641621352487905661374,696982703574227489305465317472948042207682,9679683183549491135212634941889117918527394252,3723878398533872666537954480589,4233764126655844814,4630230433353634255,88066000787961100660617647260485692011685762961879,297428516934245611226206680,295010370129103360006689242,3733781915305984529824146788827,309521907705489559727772124,110339330525,110874169822,4110115682525797128192438309343,2535609509748563508814213517793,696979375635865440794415236090391373353442,2337513710559841927693408276965,114634297830,309522350427347328759075303,115168023016,101209379305,114632462826,4228957926297193634582754234859,309517775202462680950510060,37783526058004213338606,114095854063,112486945264,3733781919438559667069225144818,3525797111177821447951516570099,2069153403604909313643881680776333404279284,101211869685,3535711512562530955135843832310,261155133526665655663464951,95841587705,237277583079404843588110059891242177023]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 37469834549441272136122571064041977241422691768600193237659861239125663277562492634812468657375833817584855377294283122033956672705015651458637754052098923627424281559041044793708852703692004287506206783995313276099293872977423672079622368353442447360779064421751984958190938646780344271730766460517123394722130615374373879122252321252110201528912837168552662514339131717018957915564101286177158304654860833725107464796424218703389334506291856610117030764345648181896382138684106379224221136323604173338881007217055473330331975204376008706073992120085990447697255563776940960845318877417956008071207642401996520895100415840112298459985694213479858630036796097557302141762385933434374421585068383731789228625273761180513671382713305668731949041386960822526632187716735940890492907837953992981903220220151022349830142274184010301119422250457786693745338936565683597024491876851482703204302699182611201525172031908085863927350879413342978643933141468541523592140556166699654519378174393064882739636575603569375862205945240254043606534793329178615616220177693299048325682320561244352374888507278765595287603401995576558496331628388288956632910498444547388898963862964845329640063981856957023983829532699518462209573776417841579748779518101777589240763105333498121849278003104110234866185225835964967657127493499425921234125212752972927845737179920485567114200928288000783348977786350386453250235661325564855872165289901555695991403399163351754826463903675927143384386267764762458812480377575916673427406917209746010973459664344623881755194905342121726193425013274685795277560584732406691213380730941272194707790613822569394202907211987745035934050002428130685850540293177123825052992985060221726899405044790171544887632622070083905083861108880487233993642016745603712134410681154996150069683555654766125647197341220205537122300241956841145105782446534888126643229391697627143213322197757037220643554816560934294545991642027691751514636226381372805070353728272372603981800568384909400828042870447469706305551357245763860173558387244210964005695469464664466315806520973260503354475613100521770720054032151817407870628012107250602829276642401158290661998062278715269979207822663903987854829185801232251768247577338073577789939465224611004441929154299108842917135141670789800953500221998863272547882445187787219601239939467898775462010014575392599218718836765835146717237722605491428271924957251349882346772381760185743978958188394020925264278277745451360673111461957032518786774486429133686496370418548478561871159921859157101175409426199889819866524371607031054164543870042539800580352629776235479157136344292532465922268090421800464819641670654550223201030902714180268250627533361925790049734701145730091947280693637289438606443454162018636924299421280651191242398761404325275654134227207533315025121421230639741345317393333045682330758613433759404253212731813068371559727546979803142131849873257632056786537495142611938774669521249971798916557350006498953292531065871156180984729138178455958366729156413079012181123948582360088984074012670735439035733646130585046086805507240648830870677423304649716266699293978735920211813503681177985473686551054142360517953108539891212772459755472002164071247361652977414376271161416754621208269979098123815152583092828621217740936462495284503638994181008452817930271512817338260135050762385765207831922869450890560605139486101792532163246599391634035232180946217234916914939181623501231036094004435124406998156892028164157578984001321894259680826403514975807192365303976584437707994420286198057391409696810191984673210852557754056493001878146432709211454574795952848024441036142724388063005143671390467145391948102196776574059944562744027928530594235369002906495621162812030158375747733118948609209673316615216637996340994435108982274699584876359574060268613157374509060616764815275488722130052551989460085380041089277365937810037615239532449828003155988795865545465726461991324424301511107217449331352125613450379001224956485144372045908676470603180384229607143414692862249418634820559702979291857036997759038911874989246368840977000580619284678977612464707047883290496838098497830914)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [113021456896,102284038657,696981373615926288814909220071280999535111,2047375331797450693488095628601432407675401,295010370092931609294213643,111949287948,2047375332365407694500056957029581750145549,275167477691614204853775309866681635349,3486301506421700763510507573782,2466273990020326953752115188248,28558900489821458297982288225145370,302259202013680962824376859,301051014243997462827766300,461828554846755158853521950,3621230590160048671,2139420336602033732033748537890,36750112053307322602020,295011697808224134318658085,308312834257920928134238759,30506001942105612290022095569293864,3763488853161065929439659823659,301051014243997454774669868,110876398125,82955899438,113022505520,3909566521305731635,4149686241715012907255869084213,3441099793833660982,86177124919,3909566521306518072,94768894521,309522350517476503427224122,3333000191993844284,4558164037853516349,20528274693979708235415442967007808,86177911361,115169989186,91546620483,111948763717,101211345478,309521021829358088429113927,2900667845796958792,111946928714,279293744178296237845058130,111947715157,116243075670,3441099793833464408,543216461877849,268413411711560621195203163,538817878430301,2139414284149948771611616121441,309522645665377284733538914,538809288495715,152736556182827011896477696010168569419336030360164,525612734583398,101210296935,2139419128709628192471013134955,658863766751302283940482779332308317639278,26043881727981985266321210938626679,3060342529211794655077980967544,393664624464505,3367337155829644656380692009594,372358007887384040822149756,411048357058066173695496830,2047372673909416101696358834950747172672129,3477168178373071490,3477168178370843267,4630195248981480068,308313424607778891958719111,94767059592,272039746142106232361489040,115170382481,116241896082,4053699299419361939,309521760131528172884660884,2386991418316611182935186608791,30505942512520507894589773817057945,547622561387162,85078462236202976420017857306657690271,30505942512520507606339600282030752,4053730104537191073,388074043542374220093330085,2525703575124884535462131929766,36601799413621196591784,295009779743183624014009001,102285087402,3377255188124370147898277368491,85080734143383198393100473984323556015,309521021829358072054551218,116241765045,37340551996459176792759,4269795122701570745,308309292032646041167401659,85075865770813903167380887598541705920,696978714916476474264982386933970236347076,4110115690790947402684741456582,268405146561409287078220487,111409926856,309522350427347328490181321,305885979526554850129711818,479174071467806083448149348008509034861262,24989127021736596126433122361938640,2535602258555117275268959965905,3763492480381246631094869955282,3763488851832684163550658040531,2535602259293131199588933604052,309522350427347330101252823,3525793482629349026009961337561,116242682586,113020539611,19797543371422103634332423969346284,301058836167914263832040173,229719520333741153487622894,2228553230422868340097043960572,2505891698054791874441326793469,115168154366,3763492480381408725489834431233,2535602259293131225977212670722,2466273990020489103136084235011,2466273985887697764501454623494,11107099720120176975757126215014334220005675790,3496097431305398779741196784400,3733733552221550857218802979601,295010370147111160102130450,35569466286038946714389,114094936854,3050430546416612128104173409048,18256347678913287934654244387066652,1125508632103991030462686182256869025419969172814435105,37783417958417406104355,2505862676308218940559023149862,2466248598445738116050577986344,4125695326173926187,115707253549,15659842680596105442085650321675060,18256308055159443653868521228505911,4017683700299797304,1911594632919551361721002005310,3260977809439724351,658865094681134689894542967947734140195650,455778612383807453159625539,2139420337929586730020476228420,309521760131561166825886534,1911591006289756746950906516295,2505891698054629703074910245708,115708171085,170161387157154585189711884206973064014,2060181287704392399250813883217,85075865770817532453831128086229947218,25962752021863695295038106232689491,558584391504724,3763492480381354750471275680597,2535573240645719407059767661398,2822658049934151910196073206615,305894982168248144163705688,696959437215928667055878524734971201327961,229723652836803212342006618,696981374102783336584288512231770889917276,76513317725,538817876071262,25070296340731645169339422460744549,4630261234711532390,3050435380791725033106872865639,4486062470865818472,551988664079210,305886717450398385488663404,170161874024146978508079233787874284405,3405132584231768950,34399838300349620723728113476440954,4630248025539613564,3367340786149004507199608329085,2047364698541441415170712255066095569474430,205376111140952779020607747143664014212,35274390528624593081224,137391190420599654524171460926016194129688696460172,276875892503038181134439309,19960169131705718057456368527971217,272040188053505202720510870,261158970233148043407823767,464033369691033,3405119387944752026,32470161110855148245915,2466237714718043645774659851164,33945288105427861017502,3525793482629348993020049101727,461828554846755164491027360,305894982708768070848746401,3060342538067312797524101567394,61149356139072222536005628373580256163,253902021312825652406752165,3763492480380868238557358756775,464033369756584,301058098532389076026004394,459410703171492704633394091,3773395991840173693419876520876,276877220307995825177269172,2228553227175755047148752343990,308309292032635029942899639,2505885651211994240328923124669,261159413819881673613480895,16771385549384738427408680128539856009919468483,213350911158652800849216742856032129996,631625224633317973171051116414000811086798,4630248007016649679,3377240671420984715371491234769,4485992089236018130,301058098586432271553434580,29517763210385475900373,36749247195020614603736,301050276302176912354677722,5419550830796021552959839837841738820487604361680977531889,4630230441943569394,3763492480381300654496773182451,2525669720921750189614031705076,268414002115584923433702389,94768239606,4630261228268688375,168167706273830821572112055185643934718,363699899718554968494369802475481031229301216681013086883651130367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 82122228096886983557607714479151626199471331369176693577565464841003016151008136308140709905560394662067577063258648534049908693517951767147578520288697895095135449868991432925712950020365603029897744946806196333870572642335370105544772718661095208465128465045879173784360663554867995670379835884134519705443043826289750298767368627226507909831127779386609588137423174164724749948713379120625551542290275740133594595957455998079824482345524843074056079737813133885554330505990475226161395903310545397993474631391741627011254883853985021168905880650588655388542859230787245633152138399490002070104912094593597901591959332649644657044133294217699157246701031373304968884896317126112504065911012161832764028210669023328018778158000107420767402670784489130956427947568964214397007070500936912352266678613389535685624057686390696793774248724058721987773043659043094882781307081778589525823694517413198067708014122203772099586252417017875211981916051687134303657076259001892827269920490604757946420082222775865068042342133339540329601651349327869875593701949978498413530972358930605854063285998725426559100912552081648125483934196574153966438292385439187787733230956095410497396443082505107164840635748407001700512875865859332652286128673405401466110206559550030840121582504517736875600099740802949539425476558215785708586295595017796589573704968997919061687741710117609083309222919063690269685276751123766449862180179605327455202449497181674726784548600501752947899685141703616428591559529596726754954566253296251293980573728931115421489362038958808998058667149237876383545854637933713074643017702065498613571332437439683289010137179193089948806665231061698469332206928019290506261747059362849426514456296324908559714074202251625852253432498793661540355023232457344753290433012980578722987407412399329603375448142551598169566397761947409003286357460094234261508242524771530831210265233427359171392507364997478684999548158479228107717855994739111467101213199384071463733997461692703857928875275320902933518340978265392940215233395222072614198584554955305814061100816347568370277867029222296900010386214238774806947697441592432457792549922461186548245979101957916365858130743375744935044434701414933117155573322199956024551974053252573760910653390283307324721027992573769255341106987811825251473972586265334424741723085683302144277466938199234945172484737775325952743219238115461448981976634486206348737773379610506994995565380390389543463418740709133314014884700647848010879255225139223786103302556679871978471935557576219612282941985960683335759863081927710593157023802296458383960373975971467519379232646589159342910708902157170697893047364816129093585341068279374883738811549428420024001630067752123842760614764192434040535619389751477251900146044678538968703390805579280820627353035545273629591178446633432178949203009889384741141218721003780299130769568639266808745862061332160846826189428052659390664171407994752694763162306863962142474858016981324363715595324436194306174784439976125283736965481780990100364540778301467397217741658866998211469054542183574078211241303825764983163033276735304290248999110146310897145099113042323291702946498092926693871420479802389895355127585574564251631806320869078324582370080932513747166178274150766380848895116855261694767609303863859863071123375582907063199034665630408327461444219207258286826206423719100819582302484633029268909023194274967457644663217685846519033246010848977298818520151070258894346486614564650371511429319061451927194349456744946969967660535764490979060325123742659879307941519275034506516037667583373273863500406403557014456636836268367317733279412684098057562494089024585742751929243830857218064640914721999198)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [80757600544266084901756893431337685036722810917894,85080734143377154207030551772196115465,295012731600610368238523403,277818063068330149456789276096889230350,305894244658814945802490896,3733767402735228284338795320338,5174273838200919420804549104320636114019161107,241813648884704646470439957,276875892503018377040204823,2069121502376488532259658396730630276256792,189425375231147869802389764286326641694,2900654636356604960,23762162853617411593250,3723878398533908695342758237219,308313424697861878548534308,309522645521213707139388454,2535607095586705494855033197626,308311653197820287231497369,309521317409670403855226010,2069142770024421090913625362110526580724891,275160580959274943605189786606227821725,277154422952952317414545497196648338590,1170677028085536417465327225295806397322409,27585275527173273435013798521607338,3367456857047807555323187467440,85080734133502650473727616095751115955,27666474501114692461457323891496123,295011108088938316237149373,20528235079903912113953252200715457,309518217924320462598313155,170161711527160271948743985524848071878,3909592909584798919,37340479921228655137994,4125765703511381195,85080409446555291025315261403993478349,3050430545678742395942117086416,2525689064472805861817576264916,16771358326800495731376374384681169402238637275,32470161148255189767389,3783433712218764044866279118046,37783490024808610927840,4594166460012500193,25963078914196836047053282165560547,2535607091159018465829089350887,4486128434318415081,30830500685096632955806379701867755,295011108088938300935804145,4594096082678387954,2756535063925167347,2254189923774678747845039788018557943682306,137391190420599654037205455089185902875449371661573,295009779797226819542521094,10385831803406527768505412305589520,75531703817374987649873578764861697613608631225931057593226531,19960208737324494452344765805172006,9318321265368873911149021615724841558600435135439221462321,2387020436816935488611519829299,394966294112930717623748140139953351956749446914471575114576172371,257530865419563517665383776,291385068013400438760281441,199393368086580535796344335724540630372,2047223800130499298846135365848633000629606,10304702164991478401066422056654185,93179248945156726300742232150690881184725665125748,11374420037250576941008572817698345023701849462,8519565311665265277163746653534361046068565370,2535573241531163122596215526779,2535609509748473419240485950844,2535609509748473419229479867774,37635573774458804376960,169497097578791463902748609843068343691,281708053610262798514525582,1393966072005891313583303992896390014178705,251480184870609704674923922,37635663831053085709715,20771713134087215055784415351215510,302259497341747723753035159,2476109802223597352983478244760,11374757671803687619100892375554918967401158096,2900667843649476049,37340551996411657491925,560817236547030,1393966072005891313579614427823081800898012,3050424500902124420003460683229,25962603507745050052967617268815328,301058541002001273374512609,35274444571820121527778,58490900147502390790198005455852803557,4594162025190331879,308304272374144298986018282,3367345621852282965716307154411,3060309892199630209352917980654,3723869934872273547238477403632,1889955793822946569889447006180135056447709724316774359819409072733966209112479231]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 20845268509090640814550493257595641620417547668105240572688419028021760150782854660246742287067805033569447009603283009365253458329813032013381499867104575646761811720009771742246579311356772869852574132580109120405933092629040478817516679451955153417424330391214553059853989575481409077074217099795614446178454501778507489347386915308498091413696768707122952292226732029668479596034426202140354112677679802324902310728714468546803084430231486756299421887275652621682688292535760469583669876969918056493177907177214959652608022732784831650122518078910449268434167988426119845871594215082294043522450981394709091771246531544716317866743991450285105804439790262102783645894480217460680489520237366138051429170151390378360624229876327271024789389793031186082718346391254065183078447903818531657639912806684392184848473845620622245485469659640199197035490942298098349579017006287964819918308943679852670922583164931693517464826026315602849389669626533093534706785311060242662834417082289889029018720727841092191114992953492712900274651634622729395481361346517034417610153820782906108429536708977330585889666709282185632825424727179612122349344299766839786017164771869213438136599071159198416131622837139411394619137482067561641501104403079491294563387918744743458255657098067620458095445777582590242670172867459673268273797856325767755667927145167369913238604217208537274251927707779205948966760801059968278679479959506107811771514128664026519290454486901355085684227551742806699515307074980737404783610852123114323870380362499355440095371565281214416541613041095586504526303047596350749482124047790914512019207715290664605647548511570405943445704515821071042912828495872033486901332388263386516988310813166296039821237253265757639951542479509481414504575462915149982777110931536662253875175030782591808546419013769407735955749767943166672484219721042860323739662819480709250247788268833376436681601732246857694811927561435716953825242969157025603797619848353814296450876495771974156728638052509190756892826236366211705799150621658197181055340679191204837733118328022733308153577328258728086772106637847538205731908570035299129665948028929124262971186764312253237398874099212948489317317452279496131683916435006810770213402371703312523187444577491306613000015439228118323682332275753094010434129383232238349831464673302527202750095278634652168664966129051587626634879709762938949204994203589380068763089850299304427689421473979153518938620977648718642443327870092323908384499996295355687063723468794813135816062956456284819202978576302160908935424272877356528510884121210380464286258779018280503913625037397356051118933622666175618140198670279443466028799337222068509056307824367684398469679577688007490202866402556679537954892651920270799300645110822551987120006584424893737746644417899730966538299619787323681637036427771433836823703653512688488383230454754144052189353333764156069214569925807580017554049934738308883557862843081295625412540930076166763940878696812936385748608367063737107124520594666755702128705343174845732697367380070754856513090637765)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1388520223608808888809147902498366238398028,3477198972749026893,696982703330798934589699265315005591983712,15165884363526664913915083203322550568790660730,3367308141019678125708655859323,114096772773,5174360963117194696409208404110017364249679527,757354908203164599340677644407125240462948002243090190,757354908202952242540685044139728064698901144533800774,4159589762029295949456672954183,3729330174547203912,3060299007143878265346250643296,757354908203170043858548300165362592139832127596074866,4120019207563023184390914054009,472846642583441,225993748123297664182642430146966591382,4269801720039970712,309521760131457778637805466,4558164054496515995,23041728506159402222755218484402080,170161387157184811581522937942889994145,4486062439458412450,2535602259293131225973182371749,23041728497696921485452814261458854,27941626115197238947703799624720009024389875049519849803149214722498041855]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 95789006115696735310812771859539692243702510945663477970435392714437204866670022639301312926049190598846174542449240859490313012702735419519687417952647058408997373715901770995479880165268855687375968794726871468076571227818873751338770317791141740351413453990350392013497402385574204816721030052868162500096246959664637709494945338204831058984118286949356439096368448252405214029920334731315446117706186205267910620924115396176031902479572547296016915288359084725948446419499057815648193942119741224934208240463519611092783590197001612895520630511276370360432164486163089914393590186817524741914804408411271810300013725582656640321785333321721418763717362940721752945445054437570207220119734710544098163847524199257979990414070478739402293204503381082040591927789658301864047026559566801431944319439537248399728895533818266367844694761786834698833167437424907464234015013906247269215356178474859115157663385769584873853473818259840519387797924824424623279679719920843740618608951134190501914633090628825653647452472637372562801740019039200194031707519638058617093221962782381667915538443360655207014374703064780934002123045362367147457572402873666121623591338817317444864855703920851127185345335633050202376509443289645460791060106423312803003394688444391730176473125614557509146346874877790470214148986969979653253723183221964092611062069411687515394013896362875543681045437688382712006356112727857208739681735360925868390407731461819901856825497046632486930676241917876924219930326041906614015300914487334720766503324364750768913620062007929878509678997874471734618707856047502116876201994156269591284592661494624085725504076544054200654916211346572728086990862053418371055973559672494314389198866223859162610072425912305146470058183748609795553174078611493401608265733573018373511310128435557744858258997285982686362541482603592372017031162387735577033026146909681109078439379316428946031034299600396597063530703232284975792773169636607913508335741377917280168986399518289263926305041005251888038633431885077602076777267894734449440368406101468598984767793688011380302558046300111471924070311266357068260534698327583749632315376812246234387109816467146879080208219089641528583229468636148088034419076270999868292966555702782145718527941619396388358897892304419476959309320272491867005238445380187764076342345636076572246412891740192612522765062593838362513325360782581967253635643822732834104521616443351737194667954796751878666297400083906012057497440721746122216022023623238243517068213627479593756478539633741428570250704783763356275666208204111293785575370341188160623342484591888791502078778849723240143326146933670464419310851479596471087166243520751320131760126254217575533590064903907759724551135319067798020508648765962802285694886116087210322609516836292820527407923176767359188842763730489795230622438013181162420005941256874167078550250277809459826550)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20528264790460131840080213330139161,305894982114204948635260954,4209277832177764939280869234794,757354908202952226589705626548315707491294271215835344,20771653708129330787032541903132883,1017766367496576415380734752994617890031354273476516056,302259497341730100159813849,27941464330834065646280614755383397636697541711202012716142229621513525505,500954137036009880975372828121846432438538,11419337388782780924555013006094598384403454225,2436534410725430138979679410450,50825227534339389912742774729197511812374473988955266635078035,2773168248785530329362929949076,838177046122818416164720236507575910690925366393575836,22717170354137377278219939782105502,186110175648617515027247286822346824098,3451243453504933978268702630833232892552427342329543322578742944602567,10151923998291448737321304592361317083118221979045138667999,309521760131528181208062432,50825399185820992073577790784561168215245405010866520539666920,36750364263684964391402,13738636662847365616144831857027248774571497966,1393964741804221002479084519859043618003441,696978715322035523773821349377396588550645,115706862070,3050424506805154581182138685943,3152895787706751481,13738620298054461313885115237059477290586085886,23041728497696921431400822639991295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 15911022884074658817113100018954989993169749075479442427049330864596521193275662555436883355617972042841134567907296580464425496479443103696246331165965338670150077663686238589333054412565501616134419173147305022825135742266696205075099914737611158200390866426475912784214926580193700193734446981387247145906480610932237444532431585637872197503200656209262657728040547981273816289297760580212632659108265924773068357514143035257467379766574239265300625714622622087152400078286387816545332704903255306375662569707312136528302156875352242117006473255980873719958112015432846227850665997263293506305291745148226001477852270652853104756459424444130250868149080678193896469409056005315944684733730738629106067542442648156485927197466878477570105884694530690465855532853773775340334410315266308142149935157651215596884584028514029580235527551479754573078237792254718301851665020795839118126925050325382659630914155536472109191022904842970239775449058447953481594890266718233465104500282176066849507821384469147272406524642576175457678284209715276341934680223999278885836497409796983223465264301644362552171193098754438221230757555563584937145821764289798553907659993834367067080956702704787382363911594696152586866354331030639426589130948534445560876125323345496714145662744081428276765852144042652081526242861937233226122324315655999748162022285512195553622075739399046741430274969011918629300543731387086773362114501237369684488721198544520604548871195449338990024157921801884447115374065493126932780102164881968141204702279603378963302804672198385182452466775608544731265827423714524749728545035327952865656581979804173912896757672261383694153984799430247142392874997132931343442822309905391479406629458340198544831269672730465768364157427825977717243291852435444346410764800179481312331679252839478662868798801516534198000357345837007558156285969254579557171168753797012257038082279701841862109904746559210387975340645972849379140285446654577175881888487273200654059394993623107033474203286131960721430125465932142968094571416185827157318614994053604481789382971753695096801251025561033872650990196438075970471502370246543638256928602654369219410688413901465877671177433611974181904828803597512813246822722922356834491031131551492111984586083953943559241602027889481619371567381100852894885735973691648514927107546736306699687957306058750123030737285974975979271001280934290999771040713355737424189683500188535785808722059641015150067744831383613794198711656386192838032559300250977917254874866055208290951311715405915582858886256279279521404406257016636222339212694502498567732925118640871103864675908923392054552969996997032505865244399964334368829686464618636821999973839592850967708999680249021076360636066229553582301932913485010739134715607882446770186344070665116762974480011749742618655895273085750033931320)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [84415795329816962539971963397509618362,302259497341747719458069179,92450550317743191478908002693878832815781404547896,58441194949686898072377,512428528081748,163513948826715592325604758328233827190,2535609513438380744113234320264,35274372424054317783945,35274372443847674567562,416362674760777302383311541166579189155202733758510173055110224826,4053730104534047679,82218789905788782762706350968488053650607573998532,1897367392932854520423123068983719116240914406114526134467574130366801047601159143,1889955793822852187035834202260770758634269006838982132357132400648188837864545279]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 54503448278047698877762864062464344980468307246686220614805649220389470901979842816135369575969336133588193777975250089179667787659862816374864725490490391034961807259081662136243834573440178275228869863572228143602813177180662958547717873043358740162107903223694939171669613085866931669634836618615027163958373717156737278254164684275585408063553684299239138242857296659273737446390895335239318051032475006503959145135232352157261698524158698261271961387707657783108840618912154086188468634402995901602335580824812473003061456994150712576303488250528418328234032601978925034593685505116450413258503567699821636478881102329189754278140084819608648083284609408743514602883997705186651924841214069747415642213152635165328133262473201524004919237537858976302112311679600097822658714331343419466548043256389787021678553626344518688935953123008421658829954906622395410368647524591028952294990763663816691080255360176210811513670545305486796703963806621529550436363699170521771682122121356732717049690925139193902813844017967394818313698518690719110467323507741949274260677611817153174975730668482227335914820374607364127299030520497358015200635764659316899152281799080177012707206672755981185958773728794439020288652351889218246456466465351053498440167306117887394595662418872088879717673045117876813112763948184233862332836710382227740249155034785016201960899353505890101006653994278526978446171944543745004461658212959813763390676684923192570008188676953647406082148957365336741497050266581854482984774176558038844182432233615788194205312073605101019715002571339731031793163824550166946673686316068460312500137027098437515688526214276983088244952263514790186881303338802840366197315419668780779182481010999268270658400641952225544166195187746496172161887181850801781931528400115316138181432001668803740853440943376106678263496875610304974183795893318835361279770852328359420591426746965032295189858139528191953640733053466208360768897650211310186332881487112434114663651839073358052063442763597617828976509191299761696077374106885665612197214735071154441423061253350811916473496843087787676529741345210786754513795985510244148112583891156118134580732609529761939143440346148265116857608061845083399460074803742218575202538661708938381293961173029138077887161109526468638134357603521460811447736506276936130555519509946521836979629264690352834018836956335157087573175276825456338058537805341658128126405434615560136235375859829646368447637807799872723689054232701016671406789750034815719670329138621069181396856855691100749991798739638621145667235190247400091480577592346779612550732806157882143304041914224805197219398385776632657839507136826834277020836977885015952337506647909098299617548019289079402634803176322847576183530924925182008246551128160987855391807370264657920690770229957128072615980532889353361886758165416958)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [50825227534303213242108960615681975871820854711359024329792566,1377623212498373719080254356883194757389373,696973397598874853085415211177519138511937,85080409446566175637804836508893453378,4594223630059445316,4269832506096917573,4288379048182891878979671694406,51428221706615113706693948881168495756991311199403445704268871,27747218134252147842121,308311653612226236653706314,19797890041791246993900453969009741,25962910554358576839112192779361359,4053716909859478608,2079954478262363281442927647825,3723877190198438995841274092626,261155133526670056931204179,2139353838155034741221621406805,3733781919438559667073520114774,2535609513438380717723344641111,29856974738307892383735692444310630,3477168185889266791,1334048453120084124766332600106161297333381,3773392363734387113647961415011,696981374102783347463882910898697907346790,89527011781667729874065666897684431922910458617233,658863765777508899787310347042164147002798,8519897429249222106781460716506925042263465395,89527011819792652523129920685960500215278042160620,51428270671634768351029110999242778773171327516605420558654960,88065510182463744096432509212390580990060873424383]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 18958533370797896170369279820700890310360099070041609738924422264210648427151444500333455619467771043883350920444772962096242193760616412845722659121859229577224042148739412587158162576669341320298056805443100332435241144959435977620560023088282736171822354163071469357037080845529843769988554058954047563628733043843245227539911646431997338472059600364085084666693376693561445906041290918260170108500153114120685399784373250628398977992906723984679283814072985085751766286450579945718375423319994134811897979805886408863055333968415878640792200225957723061962453666480015116419029898995156091533110404061744176425929447763765806294071830037770692185178687700184868161117278860594298345381395872963000931824891504767082460898775714979089969841823843284334646993469794606070386803037281249286047319558427240613606794803809743491790976357676564139040285824390721067531015906909098170135343212739082734705077137961066491750407264634506342923304087576517420824247483904640001663673662327188856404821238451760263176630753597647723084394725785715283049254013632019792122298687727349992140697066365108981961051333096717216910409467446529561356161721447813990307145905991463233898452659039775754069153817403681979778927084856229627325423792823153705489436960376061740794603476188111901288553188677368371511285543578032157115699189947903847420651169857210006896560733172406489180530670778549983068182817515063541085169554646738262594287166194141485284570381581971484242301841513448604289322660858050320791906122855880015239701655327656276411027101973345813702853286707224986426349836833831335444245591202950762693387759519567821141290367549403741055995368360297308016500402571618277631949706409679561424812031085557375546215686217049040007013474348406366209839182392632816576391650404304538633701422367854081392860708168772995484748502516572195234427213677537154164195307239261339984587526377807119633531740928155172709746453229600814228043336894321620748793472901227276809899785747204709616236466881537429728443055417942106906906511838712926690990954950491137202103557551494096029946507310733136487003395659855282865418583623101034051087398119426905807989948193594457055331108581495051907392196860001193854635350588148091106919988654169546335509043400485303321040954800042010382860601204216626215313715394661121552535854748045288512509687424592547765232045352967852162626799397749005112379320413650336762775842788583505245486124693515743434701757398360622233967730899485300486407412670980245157080331728806070841779153690824957568109933926893484530961929672539613900802004252956901511092622252402939728600925584448060631759616819184786408352344368526112982406901952869109882176791973504040217446748868807445519786686885544067761081496320549459155370297686191919534642658531118013212358327701915751419851334847658145644400527537852235250802771509516)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10928590305379361220163415969423732411816812075,733405280872342834064725410640365189033757870928305837,3050428136091370625695794994904,5395030903235840085204618004917285911649257956047773671142,85080409446555289696609179166680162024,2864621454982061801,237277583079410889398664550437978119955,696981374102832885625458337764288428252948,696981374021653717518251031100181190549272,2535609509748563508813944889113,4594166460014337818,85080734133502651802055275002784915228,5709649635920062280552764076766525960737660705,6008056060540991539699641494923082907943925751648713056255]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 179897088542345688410479980065837858818864667761744444248611478800159686376706834467156729444691570899146865756632509395542430627187224367976424758871404795580124233544304612178328971637021631313373032366401668629986629397704280965334022383234649877638095725258010143342504434918558080529837367953366142134743542315846063446054970432973628916399249956749721743050131548657596997256437354119294505500593454166614346643743389925111473437208184280550873288763207980875422784252385934425628265754856217723693378630366530212562636726652464712008940221663209482117773162588515315960097312601960534530217445847076197248592754558332989434719356455320503012607293049652870871156696918501985069060783449441953151248852319090171328699292674397334865848564754371131384314073757107373711020709928265736731186110123881981748700116708387706188291780418970926829788952473499362657427930825465863000018477422391069161614610529857785248682517096541518563935856946468835563917625310918855230538598816066877003551706747289031210357566804097629420270792205433275345277012073388279725985715090948568849552344598073604108963363613596058111733803865902860600890237469175963237632935624944639435891595348249802608224439778853977308912114330916354888434205641761128821364461806050929660111305992834226339036380045106253441709102750531425455531560695282326478130398638446788727605703365727336539130748459756537723799135837334653955206806185595947773823337714270656104783782556855274721899372523981961925828960242999096434175892469679282438142264069116521096578367629127553377591436625989826895864025228127117221552730929610417832841285902644730169602322794788968217763660313838417316649564768226512365520519416946205286813164969693438257274457709206436915063141123064913186022710808424854866484454351865115893612916793270197614606823185628433483584241437828195698753875262123796422216304547905201183202941879683154901304228043567112620580458373150918297341599579995308022037733886263542558910252068173036665852303945121631372635605696628235974253680837057136774110459797403148959133500247224134583912114071278522297094883134242777209496655827502687468788060822876355837844533440146680187737729761665502968331908870430997230450493048751174934913405141871311847571813417286175248851157882528639904369725668334067758794026327243204983542662453551670147201861577177030464829157094177540878464329705186973642425788245672049326619606991032445241949059661620682229498014544579383433597215226722305141539842841572178882620597791805556979275884100464302876254773690884350786901559843400943112312039751397073677531455012089158289422650023381115025956457337881562961449148660092263212297034692047473081288941756867720573587654945469288686730599058906514765151716530935866290715500685345111619934205)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [89527011781601929680512533092348687482329875226625,120903798879048162997313541,151279871043618473493724145106590477321612292136972,85080409327713050205361769213288128527,2535609513438380735317409570839,560817236549663,265995560126508718927519878,20690563683795981453724519863492769,1328619227943772035129683944087328678748331,295012731618618159744032948,24340010744287881665600222415855803,2594321892443201811,6253339157256301259094601662474357969605981078507093107042,2535607095586705459666366144868,19473341764272217500552294321594729,2535609513881156660471224082799,305891440393341992135467383,6277859085910423754082988590049641898964455532243763241350,21156363475812148447045801719540820299942529816385913649424017802870892220126547608920892963192359837013908784228147560325570,8511604202838881862851006277956337050834734448940503601374750640762707764203453787451186867216874,6277859095045790323647010270318190165775545429489395671533,230707494214841682786154503015396272314201408583074250656720639653054732313087]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 13916344870792418899618923124123572578610242400697053431526326829281951816129476144112504122075936400337391744218296078450651247666136253840857437014791918013309985984092458080289647586910538035294946942269341435961870398037342486680222003771808470450878944365052503112367824543211785802350075984638260935979247560039895313200477770669845835242376744083887820902428077782793515923428519911890411493405276030837906279307298350288475957448604178611764136286489533542976893934729390099172427014803733014579194385414371687328057000832780529450131901877344528068114758073909800118995141281729720662309570287452911857457595625307116077344089134308432130003652257485338887841566630319161411396584811211765336767914423914433457119470336419972323377614194640426921693959685579995917176825919447027045612618695128543970683968279927291097575665029808275011883243089259510450642970171196876844640364261479202466720527042518117515239646153955392023606773604465677690496573427025080398568974615241095979367273829253812317903252760256950642898757712243273173776641223008384893123509630915813453378860812852065020119276636095334797022527438079968030558816713600840160109006168397014375078263713441141313969538978294442614548588624689331588598601265412994111858232870949464374323629349811409627935959061947239661942975116360930184068327449510436844404051465765538822740708200074634987639945356191221198052436995463644488882228094219882594844841407347414618812317278582463271850400778777022437802881376322900971320259954655038343150504718638474135585999142305864811481214567905120288900009221934655081543494245867466972244727511576389808537710756862663832671015534659392909763464700171568263645073519583188602584377939474994756584152627784620346884155263931909848626499007510351576247894487225069925803314076484013345875875911185679383012970708283533012925023173375332146738994409257504371726048638454713144573207160850296044199884762041043593122182442828672068741524832451910447636309616769823573578277311883629999612688327983257629318693473727296990024670670870695905692416911163839330833400045974182279045012186758975629764315401408854042157520090872770364953636092104611688319426931523347939754768816521350775026992673880518123807583997138273528379196091681294539137768702013194095312432481254677099116460700614544846350034862512355456187946844136405408279394189776114139255341113915083587878174722033500913157745033035778982600071080640011729599336454943376608306100338631414154544691179774261362322226673717200515964735277944623594956211488627934349611516887053151701504363885194140373625444381005948191817052179342323370163238893690953274990676071629746771866887903724010430918083640265128029479471031675914880761465023500478684035090873668427707452598321053045684281420370699259423328988610674344838186512583842108047106609482754640017460032965671913888053619494496039386399060818612)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27586533274253187381373096031822473,309520579431803472500269707,3179141250915274771736566309516,37635916076618324091536,37635916048028336595603,3260969004756771477,295005056854177621121868445,37635663806857926156984,37635807867068273140409,20771713134083672740419935598289702,1393966071762383533127007692584784856621866,763347065094763337291821491986755667419792577858249571,2228553225847157128276899799908,231612340889211071657107522516541197272227153543378997105723479608126240596853,261158970827684766871888760,2228553225847193157073919124346,308309292032635029942903675,5517630535910651772382718169798828264805483869811661251469,231612340889211071657205602231156837460623356694744411053245397056419015041982,261154690570570116933526464,252570844993723508733944868938359677891,3367452008653097039534465262532,2864625854102315973,4594166460014339014,28162158444377729219382173651417603053696149294841829175651375428069893070,20771713135295107641551540827726802,16771837385879624552580341709830894660703003603,1529994602086104729265390968916284338381785,231612340889211071655464417878036805599487369035077144289545710451415473857533,4149729763782929296989210289151]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 3803453659326148262853962126751203452990297317565680933608900547061005674749730820941393709576041072575673945886616304632306749885725215986767081002311520515653932807343730067693195473812047620880379305279478038364726802088205200208452774737095588268587053860816010089675734065659617673754862112057878120096529600086805432927474001141530305192161603134651268500482005354303475826381914825544558620903934224272435876289471697905610133804116015149732932279195440660393606108269661895571389038979791982496437830814087074850648844372839294995443707102889884114433194014662082583310903589986819192644266630158710620000971020375859332424206863037858165947608314226292863172800024467351801337382747592667502126273204626709877286871143202346545279674905907586394511798555591722500368520572633268934473105158839321165480952321482318964786973234996467989972313759732241295503361501922117680143949620670711053646223945565414709657899478938985994749995493673507844473728552638829058396908531357896127378812764346358643597292802973495071942686001917807546755984471907723675195386775443762226222151564278712356857206874514617594447220824111107669906252595977813535960816836515074012748662988345581713468748357965551721523066137960726485795016691922256062313122746078164077976935731974623802001644045601210120419576221126425544330967937194769139114550308724795699712067808823126930561684689824124475819096983776434203492034176793735571121145061388991030819392575660220824161517584076791073770363786254703666862094154355614733600803079561751517614409686038361872729416556899830729661121850076800122263042994721701839124070498490614661843785752512354861528105970176956145196836087701715256597399868498321306256120185448653881103823385050466706664770894912272789391462189569640093038504214167056409844763949702230743123666829695371906935759891522611437394966559558836128718781118086747485595946759130820381547329494508223267110605200538982011831966883647563722885105393325860179691041149573872732843142389468152086862716864301588244222897770313323423852271796642103758521703908789516005213521136754604736103712810315220817121806414094586890226231278149616418201682863536649673486871251702877966173946037512680299465437303040805183985807372641478342386728681581230739541919862981583575850445238047420111246243127996809960705369628789418434359781843715114115696225278577422443011991962591034205690121625969386058802113851223369900107388366167549677414084260893451856265517999272809001053500329608464063678057382014706402440335884058921732848957623543416430743966484950778636931149161501680116934850281950290077863931850212019315018324736485187043324106814146272089595604482870736160984588023270063757984804782332729214027734180491348229701319996481992257282034359343360060546812615741290099417569135063413573856474648575993060291130692608383783140)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1897368296564417099020448951253201490182217664337988684140685745963361101676684293,275160580959274943604685319674408870934,4594166460014339102,421300393807925632531270097750832406892288143629461207883974845571,4053593748449207459,20771713103860527412232169717474472,20771713129248412454085742837114026,2525686645587860659281306330311,2525686645587860679074663113928,231612340633084996301609281515905726933052021953499661308861692888949624808672,127330230897946197888204014196010667697645873771200448694614260165176143390319651426805042,308311358410295443220342067,170161873994446093104884662605880501560,3451292826074526796670710773679173555532739203955959663417623031457175,35569538438201992586648,37635880019229707380144,28272990842721055395054973741582486982012237399735437182389864416378234292,3333000207026234806,295011697790203145453446586,20771713126829232270789476226213311,3763492480381300689676313404869,20771713134085296324112199046669769,3451292826074526781699453376270736787183742698818535480817164044346858,3437763481977398232927412374653852192192709263192124463968438378964463,4594197233455867376,421300393955036224988692484490620187286623525744034361727882536447]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 29389964810503432988391271351370364470942292022201295507951644236169364619391381913165252518515059206147760020913915485228391663539314772715370196288282412612396578525278689487758903104615967448380749049693510922825701014104253254934188909124181853610238085198696845879435309745329952432406449450790629489601607033955479454333885808809581119701216733707995986723735323580785835507015518768175789604202092510521156644842526444629539516425449682537133150360420229257455482953598655065383584996572240537201643394314473266681778667124783051150229191736792969418622939949323033127925290248592965636039541884307204705314906094313668984485355079460946614263676922266592991272390616801891583779543595052029296648673199195298325724676929159835181427384788528582352288491909034671398027324347274852110994143222860979441555902119139206149698829835906601902729186039446825275682238238907676719390094698609019118964430919028294979233335428666689622736860287101082134786967510009588872439660583001969562029294465182948843109545093859774439348599435539220778050553844482078694719215749259215730099404006792526979224562185699122718461224403935142865433057716125384938610397287044095755573153192899882108140560187035160755435171622892746462927836951601457879431366925692074132729646487554285605477074956197801072488293045576798314864062022075039315406699456300316737275637504459337210712766263234861365866536470661508202809238415763464825463910464488561352010681038155990054572373792151157367484533110581453307524510603112442257547310746026560342790604926331876807577564348370922178145916025065912421488129296171455302965694936569365447618050263922323665028842449836770474557444056723294086389855003021351362939770896797048728290277726508827485913407696525258697644347060120902110293155616500481232424503391031064410542626080803064112216176036235118950007399794629431890249276121663421546575808056313210118793837560469937067148889308556629819700624210873496788817303658044341525487955944458404677035136411071717445451771773925100361626992307769339963723246138158748674422100147206855515025301568835178897496942675369068148773630637131985573578127417862801716643519757555207283163998990632570477166794884964731255955052011992547376065259633294773742106983176263149011414763076415160564820959174856012076626109336758091157973874646727725666694493560088999765573586537998848283007236267382785738163719544649148105237708658317973753797505344198204524730163360070489353658545528107969450920077062540711141881408676835778386145819531215472699582218105866227342984812774454897254303113470208314353729380243784196241842211775691241976764289149739589841662726325799047655506563391914217089992355713511216833236005116836632920523627607453344842044424687556937248029422640942413369185100744396281360900972590685216086243236752353788568764634819047630716469656649971405107262660067172522104947663740439889113255293)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20771713134087657903736380098127365,295011108016880720856884786,2476175089826243235139169101363,295010370147117771401078324,250569863037253999955964889059222496821,3773381483992360453135567300175,3405132584229152370,9220223585974483453653818907815788383893974967462584395430,3333061792829810343,51428270728506546939852247038440573906061025071589711727961883,37635699906023689299741,3169321156518168462776132446092,51428270671633305778852498927684835441247377555914495275182022,1393966071762472684153092237799198435256270,8544987156377315984293059681922217460813095584049948352368384536676093534000564799062263908673517,25135176161464836019897193020745620447604779759220279051456930100192754167565663741944,696978714916317988921749222369419981006847]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 109456959187987251335927219024295638215110441230654479819295278029223192069803840731679224460300075205642782166988670494622339069407722936629546180424271596990265131784538904642239847096416980930808213777159271898492885998350479212233034627928195089044349288106097020332009655607779185347580738745887438841301348419107374413161109164073338728355372002076138384354748503585839303859749833571267709352134984791519161929293156048300055168146959806033454780003031508120762278414731193940244182016473829217281062122209174725389201761874441255335285351553708931064689659631984555250966062564862684925460815777405495721289614604675603161759352630253668956252054401649730117241290665769108435561272101210356278947447380607221667054959729985137816556405168080970451657066206758140704397181560446413890615175844834322780554806414560489948789947525096261661058719908086641783478028320214418022795542469426541655235961381445424421930049917834643932191890325557669392014387573475796240070035191283901404827978565603143224026477690789821413091234003746894089794527716818563563044608844046846833147235447069012251119859559937627594777681771358045931778193768896662083260007219932572230235200999077387296118824755692449050176923880986226619141453044506835785005972240427623398624202473647191037054609287471817434011605094298656237851326763607639808408846486295971612824860729313703943771410851140652278568687842597208815905608663629929782824495255716870140917763446467536036733096975300096770621676326566825349310559371924414154234161586946175096550162065198684995013793499705058434002405889759171664970881081801063670460820144810589089732212955755444552426954019598599867383754896766544999685549952925724907757325766125905424557103572714955580415476258115517516299104578225336021704652202400062021116988085962616282610513199742727618531331814561777229269075798676752368063257059315427928715389177381437775801460692685276412314758370396102719639562059709003865624290331225748252843002693428417374318830520164204769244664099071100904937595047399245679256156866312476201513820364670915961926414382872623379814918512757795604014613758690499520342005654776084286557164126268383792312034049496258777438431581303723958594218298826899277706295360675032039399618497256194502093267646555408141057950437152202796308158911372231720378271213787551985431398964809631271927030726077524726963448900784457032066291051736260787317664512811772154357408210693031851925801556344130958050900896564799505671499745633001984094921377617386118727378502275708464132460878737784078610816314015866987942918912124201824201008497259284380795085526473464420101241274700474830327530413815064300304268176834488761162563347031808405000291489184065290723927582037148011383649591260997090428866424771833109225578087772765259020909882544287490100495737387398979831505478243547906840272)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28883300214535773545686455465158698,275160580959274942571667651546674276399,3763488852275532122107911186604,309521760077484973330573505,6277865072220862521774758368416941729891037175144264116473,4594166460014340346,3068230761510851549282743817691177863728810653859688527821247308758708725951375616,2786624400043946248936208729233732600410066275569291757095667998723622815920171266,14571684293200659119877708805882725236453962016705729775646693061145955638818650597660,3464723428646804975576930627878246303764699207363814929723326579484970,3437775002319434530607404902593582147640186130124362719603921720060254,673538883778155733933437276586771028418638167701104992,92084639663329703523092251314549716729925399914855,295012141214655439283825000,2416739460829880724130621466986,16949894967450083475840103564243658275897092473,26713858069393739000188,41967579004537288991093751526395426985440304273482931533748756523844905354,696981374021653712680776631060791145671052,28162414590201150358682648584844619369333536500927073680646026753734748645,404839321677582229918107689632312236854473783876206763916469873151]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3586685638661330771603938804716598390379528868841859724117200170106023170282068112668336298032990045184762117314224423780500111766021925544405308757191303032509321392235534847662169213668913550498130879324496427953817893953885996150105132610491700427944825921945460181544910794539443945417141399765604673022198898646373372206911412410815903165522073193092267289932401745908617486421045991111978202338076241307419900943012854746704875483852429562979822009780131714204500453346047390717931500164665995427976218506097560699186899700545236359492574669524134696289432995258845546527000310362879424150510483139155566671677481073241608990428755467344279171548882944685732926152032314767558212776290354263488535137016869303149611641002296473590382980951232078680914496031775541546358031762150212843957343157352510878007745906884490675757952154436216333077706940376245033437229840953067377248441609482756979839123786775949632633393426655817379848333913372741951834529498932315031605805526815277455573746286620071599057503222942240103521101953634635408658986965555731013312707833323337830093954303293928861628521397583537805012590688219488716790177185599106700572675421235200690693293758007314503857597113002345573617739750749010814830642126932827617598988944643208249060917931127560258858529048594094001896943176885180370623812576118320050206881403072360188611894526028023980076186793526968705207035928905316829285426526923954678760895156671619732903737015284958553049741655730973748550448284389911975603590403665597258001115143063810438901896804415924195689454870943440711885769218486435037310598441439128626979191043697834869746105299349171312396467234397827240212587611596769480196228402982003947466249948106090741738927599289654833951993877125946494936332056273286130077768003910780136634151133070503546884063295396521936715811212457141154569068979232639570075231304048246950548377679381012790334960586772756463411721171095001721199522301384087646075112544307436806884125666572682349103539409314993654402572400135050735761003416941927137098366299879708356740085894254069352752535492421478005968660983470979488355285045439405619090280921999396253621761139118755432135632052851658588605016085858336840891178253431026116455104228250430688369013287482048158971685999448075785360820769721694921682651593151013880865321536661417689012630304497699435913294090880375975934437938768848387916847944226501415471396188774481652547250408381355224627529322704143993719243242729662530106899685808816609804919501044243194374017973025069832855863277239755662619850668587545004788729535955267104023873296304117333558307067400945462407912455686836241220286547688926067615972320703990267802433146828945038239245370286663844081202845537510625621119465457664420401816520740645847354550093002150335971510089477382314926010307352382525860728434038925590497479099389)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [327693661153805,28883389355891336869634971273406990,419650268837821590297282145666018026931353113560891359656144939588,13884861032079616866505631973285457639228532244066399770731071373774083047244532912174579844033114,308309292032646025866488412,21842746550680366230134,16950417572040057576789806998971249504626453120,30830530399284500837718460707285633,3621195402294602370,33797804233620110846595,80757600544274061323891967377606375058472657889955,28162333710361149029434779388695520169909186529918882454274529834261687119,203565078921635350452963444200694701081302649284099879529653072628015461182300,327668424518495,2684411477176920929,261151591571659518334741400,28162333710361148906775273012359337717711801427146088812290293062613216201,3068257901607023168558404139658224056444270064847490809857690249299437164045675479,29856974738309073029393002677152729,571196433025310131396357161125072571491596852118409393986165729533969466734870482567429363405517148531710,272032071576109981239913471]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 18778278271415001575641739041300397598268539405018389214931553331576873418728898354778134148024434262056924986922378267649267254794191131810383461034413360255463360366170134147787096052851974482022613634120375524523980597395318600223039705123878493554718405503642171353926721987356073476476442032639446209056520070478371955165346506655219282512852619994319779130403947728718713116436030849085943405100532028836845850113050180004430205931822977203564892979582177996967272165257507706521936910258761326256825162066625828536431371906332683983714399413425893225506095276437100548472443607008363423965443374197707646106547468477059226821844526040626198234584085980221507527903771210269089380889941683626226151081470973900085811671219661240142769614725468738168295422609872889738650844230248516643513247929588638239371685455257466581408472365285099094954330052763027026298167254273374350415798681342145214763108068163436096944686427395574090427761817381264826161634219047890058270956022429455198705035996413933262322018774192857303447626757865910692259729357081104951558730073438270216537458424911756756651202743853115076408478613379918540548977052497551704654710399553846327693611974247840907830333028795478194195909605478614570377615691884814363629380423045582366656815226269827258823908347221046269123823326901586203247360823048500866714797301655520510265234221894920290228311066910059315032888137971823810154749944959506072426024887976431317133733177401412619532371517994674838313591326519845129378946301681094488098140556360610606489398941405487517336835401632911539647131301665127601768978495816762273400544487933261176462766333822508803073362844479330709026094134504038931374287830341547291644184248262791179795549752777068344942574390117556103028450140781891049386818646129939428078013805761140304542911333900436137201566841541559219374541628966759511651236359512941784196895638246873508952056815081965949884031571576784901738899680852205018891634279694577578286370276232354376367800146764957200018858444884258394155869253640579645478311737485825868836516242001884064892446731134232880828568679487788882080530711230745542313951687994167375265455002687051966281479398009851402632398471061493075554032122824967182384765219979551978567703979421477889946037714619151875867731941339455932343812282300987317507895499812246419762031666403219679487190918328753539768109270685130753809994926152494560030265985809070257008259050201836920346583022495388447488700044212132041854508227799913230920301507264688931782609805973146658339540693035002668822519326186098129242853470360467563948362245152005303844229525254746842323700914540439474628596676493239863232882467212825424622408180030812556593813243323626297191758204147488581073137104482594603299130360687261489142281526569894929868587015875133927867158)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [538787542871100,419651474213021232288528451082100275032281317223164431827212577901,69726560971024944197241461406066657000479988760031787620753987030250508113359705863805148569027095690,419651474041354784542977145555650669815725851298645035645050957054,3437763481979654359717272135867946681196491452031568151350505162026256,9318336232972651068844007160698746324367480808822454234395,36602664210315654475146,281711595204945775912856973,230705837660913783000430509874289921873391288809996014907412198519479963102657,3343428354628024611539916685723675963668017595711370453584730083208674,4226926594437952361067800791209586667259331017738926978232636192538743821994843616949729064024665743409856337439444708863]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 65694512022586835105400577001827756698983587936112561901229324188462370216080276545966799236261706082281578843366535546807701280772311206823484629326384649541363939566414703525566648233126608680273975482383521694497296567706198868352582945964533676293157263840052796450386249289488572021922856599868155687836795506611744249769628458052212504823587059103606971866619883251075386743343559634883353368403784006925677579134143741049266512299050687698776842234988421125711732441581200509135805168245809464342205201894829983469614690671767909691814606845412853408189273512379952674445553441968925419967261276891252595702651575411276883907013715140057224417385196751882277099353805238786862927999161619440513848546581146262645491515140523468637397826029279164063836998962522320266376506889663784950095424888387968470568941342912668656698851195874316598491331758844603754614218770648069397655487923033304544930707516725198084582097687761278633362041016727125371003881031362327793027959228803663263667529888054961963326842130064296801557854130761719651481782329155137167360942280306993360836293916234735849361973445220113765168254496891834605577054676677552362688134906046634037324606722840508319237500989990950591653101334301916853615666281377273484052062254495271674449835538186009425105646437621506558443509024058929747184803087114497114559323376506490296171837252753548060077886967221386322867095054111710747961748121544438380923133133563656037093699863186540519682164870723006833435945349137189404439405294953291866775812085839230120202297437861654223724691451901477106553759644249688009147965292211331502253533313429163266202256723133982065390292774073484580783271340355583147861564112269706240775985327801669191582644324584324451736131012919488391474680762210824955959359062884213530722306829777751813029029915147626491424010386445841351079098224898061710275666396775267710714556518114637931403768606764775500220463726315023328096419579488630844768416834229285896599779914814049037985158957225208749283374584628143969396433546168805097918801919381649408362703820318694711200010112091700715215245512094792726344044633337122769657343105746668516973916843690435905981036101132320521539339777928156319669896716154569731810935252199818771827260840543366447926295051876972154276107070892181263153519252010046617956296053186923418986274105629625171289140923626342459125941052530477832273602250626662044973151268356463146349589450487860035388716866417257250765003600234042724091353972382328926054390741046873183103732684636725515200581572575600311050276836679837632551887048508550970115215820323613069962123043722824983173061078312459352903542543152581154521940036559213847460153427351052064537860972593375830599506363774663276047326013978257007662780835172093)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3050424501049752422387882274414,299847991454552811915325039,2069037098021378679838680594260784024792779,85080734133488141592878647091749596929,297428516934256610372693826,51226986577313816472166601823435838643712795362310837718101870,4540050653230051184,34831632655246777528178,25962752079892577376412467714371446,18466193160548954174859596292389381954543202176,85080734133499020891787108883482062723,3723965442225992714942181814150,332092512808839,433248119992200,51226667803275540627497799481435610284445515406465943401017229,51226667803275539601015617404848458692387864543296674288775097,13884954733744688753713103623117731609035181435499450746521888603311906582588791693244833254748159]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11110993933392683242441374117167551910637132151694882112471445487654927256516538575762313295806962789885130088677781204585018605197872412952026493070514083220655557137577661005893428924901243415904049272031450019366603448551993905235701635294344548196210241048525701704824419389572880101053494902820294641677694882080060193228189287401460441664505660697444322103526595047537130541187564936945331548753490247348436652152280175330484280880137394279522664568217818729934932426043828652771431419171806303115367407275999569202664931548560336523717507941716672175393293994817002843754805442669477404957255593046868674482531100836880570755791148290865140874407973661616837610808755922257680114842250721147378972211347460804853430892244636279131190229490584336680692791907753005669839014817489788581560581363205655629638934198511636502697173419738687496037535425737353986570665354334312343833908405769607020225072666087297583514172832786593545846822526195234333527959820931745135139099186452955531030641298895998007532090935913569985820940217609536760728217201013631052021808087454846763374542438240223494831384772822386339565065738238096654318079214800477872178687508624777782036935729271110887861904118615329108998149625155784533986115037264353809305867333323892705898226835244078721456524164259157804153647498672749594669463056534439336187734095270481790643878879116778534676957775879313303181776854748885577820336828245318439368709713089523153009658008568626411565179828821023541273235357746712689462132924466889016564429719624653956941959955721095217507517876634913028479527838142653153962702520302380995071754966930836683441329877296231017464684804725193711619677531540483548798040227840237740082896168250659606361939127921839448956428573415064888579230286828782109330887728827313641239137571730628797455633735280030423303689540966581186253001457628286226968202201610386475251813403600792003659708171764609515605528239395047311370657929775748947657270783437361502267970897506682893073736512313882749234066133723735013167911525576742455281070101063581990044219248167843636685586504617602919681775044568789552363097451623180356777913385345008304711993018759823178040230413978065613724967893230991243436160440079119378139892898917239123949205239285843421919463058850198279055825389455984379632509161572717620411347436793824039310950165848664750998103714182222859243307850259673259165818682508737705290294592474813137298189238514729938341427622033782701381360660942362288549030155304774654490160734522839618220995503783014908019442371439832960337846880857743510002407642612926073156280670840890718646224161907437111207259835433045005993086982325656983784712105387190807141879756952982608371738622380470309267464394864116420577781058100429574204876863252378578014125271975367090777755163102962518978440740868588)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37192869922289237241871,10385792154261403776670171677896811,19797969280835569518417393873236083,6253255345616961036033600452665572415519232525550032662881,295011698258590702987817314,4594096082678395237,2416724952245188607386301280625,6253255345617897667331938738837516915686683756733283840382,33208084960996975358336,35569466310229545759105,1941268916937056107964190208386,30506893262560674916353164030259587,3909313615108518277,19797870205722820133627166364709255,464029343232392,464016995135881,36011575443127452578188,295006827147071980487455118,3909313615108518289,3909335605877944724,3909313611885719959,295010368921859365391839642,3909388382436471197,3909388382434505120,3909388385120891299,481642735677860,3909335605878337959,4017487970317316521,4017421996933460396,2720464469087760815,543190959206833,3909313615106945459,3909335605876371894,3549128999011889592,3549129003306856890,3549129003307250108,3693384928871461310,538792912630208,538787543921090,464029343166915,538793987551684,4197618765568029127,4197618765567111626,3332927621004276171,3333035391398326733,3909388381899207118,3909388382436078032,3909388378676408786,295010370038993982719668691,295010370147111172987040212,261158675986180504375538133,2436561007091605847881825432022,309521317409705596817256919,538793986896345,3549056431244456412,4269685152475918815,538792913154529,4269863279803904483,4269929250501571045,4269685155698979304,4197601170159841771,4197618762345886190,253900693057180352771142127,3404994012746494450,551988125053428,309521021829358071515525621,2792522055609692664,3404862071351161339,3404994012746756605,2720464469087957503]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1448847386216962901549688411056847476758519060948884122108135897037580350070548175273135829090386897676526950251599572179462395431495070032274671574429352654450453426479960701138431338793452633385548458326545686441242805211425451257191918636730358391459839331288635828410786431197594060805782414440606211812241212686340503217962444554725966941929475426951853547635910586796881932741313407154784500635574444939837047772101417949141601999628544072737148341911786846819810300840363842267905237383478792818647726099141527611250735405156823303467015801370660108542375698551313973179086250843578315902882137194826434447634889335844378315520207827163744052528381499604827094083654393365310950623492703312348116816631934955136841562448996490214505929685498321088524146123422065118816390097544186830949110121578496942683752565040813224562373721584034621482911099873935102765651844996732456773927985554787179725242434244511578060604118129381306279678517762964580092564397983005533536266903505217494063892068793321815202245356004914343647365615165096484052295726008005253399056679450364004459577611524483058278589200667982135822726361870323738363793980939341183977834667681700428765544829103779784174598951696916093888258612988227337738505026312056019378456440941859390105952323879539555502425537666104206174004155965374288276771742429594944979693046106790671255200051785901452081265630789668120948727840603566580368688950757853413217835479103379755399046001994328470931091239550729233664513676486610740327288535058523620414442222816887084580278840860781091519532792389153617512122333298342139674412748364984836578956204120280759859256495690279215075079637563430927269763370561879500730915977530377293400516030030788748676071043930047635607287360834227344430383856034252685300490105153917063299560738176619532863770932090212310252029562815026969470320115195238201550885790825121990582951138288186031208401897506781576380663339335771828859809094706136209300357250253705759447657185804668724690660754906661965005206388248020168280555428875247433705146659890429270997107809807792805776767598664445902980802532276173726788366763439553700343740262406392178150641362511488618553663561732533667994414823307211827799314898029313244256556097444868152180017660572965307654519544301503375869369936078853377593929968402141280005261063784328268141426276446862069001863787694568436255032840932771229374061915787006075204300087039125658139525644424610357555759825136965143392850182647504311438318535156755274135602774362775277546795423113353994631901996855842370616852317119285864698550165074626174972862532803315038455257756753844058472557679649753644507488643426744280996191403318694174832413761260485490112201811511578300732373938857074231864563042355492432025725858755690690870131591459127000008823913254588398891429787495783835620036622687426650335022575521215344711267861033485357894271392812910298875257869413022999439259305333225562058770194903741845622121203051665489728397060171898870316647399832649229436037014523219285355392249950385636575941100)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [2720363298985619970,280499716879306876570186246,297428516934245598341313031,3188794843964256777,4629973125887439372,3404994014357369359,4629964329794417170,4629973128034923028,2900529283439538711,2900529283439997466,4630107279459365403,2900458905568555549,3332927624225501727,3332804475701965344,3188689285478363682,2436561009454662877050690351652,3333066162691519014,3333066177724297768,3333066162690601514,3332927624226419245,3441027209422123566,4629977526081434161,3404994014357566004,3404862071351423543,2900458905568817721,2900529274312995388,4017487970315481663,2720464454055375426,3441027207811510851,3440890868369666630,4629977527156748873,4629977527157011019,4629977526083007054,4629977527155176017,4629977527156224596,4629977523933950550,4629977523934999128,4017487967631127130,543192569819739,543192570933852,551988661924446,543220756853343,3441027209423041122,222465965343991384744145507,261155133346521670568653412,261155133526670053709984357,295005647204031185825706598,295005647204097173703242343,27747218096864454390376,295005056800169633320153705,130083280787847178787715108692435880935307416842860,37783111678449780798061,309521317409705588227322478,229723652944902799149249135,309517479982482315373720176,309521907705524752689803889,309521907705524744099869298,309517775202462693835420275,309517775202445088764473972,309517775130387494726546037,37783219778036588032630,309521907741557939702280823,309521907741557948292215416,309513052187373504032682617,309513052259448690256654970,309513052259448694551622267,309513052259431098070610556,309512757039468324679856765,4269898481625084542,4630186451814724223,3404994011135881857,3405128185109557890,3405128180814590595,3404848875601015429,212794558642941571084333702,251482546378114711788466823,268409573888073368427508360,34831632582670418064009,19797929663126354065530604550763147,30108635455098540700301,267204780931648221076173456,30108635455098540307090,552017923551891,552013628584596,552013628650133,4522100060757832342,552017923617431,285334240503034159461446296,4269929250501964441,4269929247278510747,4269929250499736221,516831403192990,4305958048057799328,4233759698275676833,4269658764196852388,4630221644776747685,4269863279804297895,4269685155697144489,4269924872050848426,4269863279802069676,4269911669321380525,286549955228785302861951664,286549955228758911361659571,4269828109657060020,2540322671741645494,3188794843963339448,2468265085219910330,3765255598414246589,3765220414042157759,2900529274312733378,3765255604856697541,24794892297952102757063,24794892297939217593033,24794892297952102494923,24795396701117885362893,24795396701117885100751,24795396701105000198865,223678138114639618760291028,214005550966207424289485527,223678138114762767283827418,223678138114762767284744925,281713661005989285024936672,281713661005989281802793699,280502669871779273676960484,309520136601859309996356325,251482546053851139497538278,251482546378114710714725095,280502669871783671723471592,30107626648762680128234,30107626648766975488748,280502669871783687829598957,280501489100014571170837230,268413411711666180753928943,297427631382417280946877168,297428516934219210062246641,297428516826132819005354738,3981663682461053684,3981663689977639670,3981663689977246456,3945494157615641338,481642735612667,4017692487531311869,4017692479480083199,4017692479478248193,4017692487533146883,268409573888082166668014340,285334240503047360043430661,227304030166014491901702918,281713661005971689616749321,4143764709392560906,4215875087505732363,34386910944130993795855,214005550966207418919858962,33945342142012089971476,288967807336567059718845205,4215751927169659670,309520136673969689182352151,309520136673916904034284312,302267762383909433500447513,3152834207538492187,3729294959841915676,3693261768534536990,2416686261009979831313793168160,86238320838236439354591455693865199818165680747300,295006827147003810766533413,267204780931709796948554536,228505427822304281140048685,228496573277049315358847794,194651372802356177241944887,228505427714204695943623484,32173914188804359369536,538793986372417,4629973128036496196,4630239236962792261,3981454775251776328,538793985323849,262354761052221473750299470,538792911582032,538783247905617,249912469606897050685652550816464810834,327677015372628,327677014455126,393665163965271,340888605832024,3981659298641621849,464033908142938,3981632903651668828,3981659301863240541,4630186457182516062,3981632903652062048,4017696910007612257,4017696894975226722,3981632896135476068,3981659311526523749,3909309213839209320,3909335605878338410,3909335605341074285,3909388385120826224,3909388385120433011,3909388381897634678,3981659314748142455,4629946733313405818,4629973121592472444,4629977519638983551,4629964329795466114,4629964325499450245,4629973125888488328,4629973128035971977,3909335605339501451,3909335602118275981,3909388385118860176,3765255604858532755,3765464512067810197,3765460114021299095,3765460118317052825,3765460114019464091,4197792511221314460,4197726519855428510,4197862859297272736,4269924863460914081,4197862857149395875,4197862859296879525,4197862853927252903,4197726517707551657,4197726514485408683,4197832090420261804,4197792495115187117,4197814485347742638,4197862857148478384,4197862859295962034,4197726517706634164,4197726519854117814,4630212839019918263,4269924875272467384,4197788097068676025,4197788104585786298,543207871755195,543207871951804,4450046872281363389,543220755542974,543220756657087,310712679785004512639497156,310712679712929322119508937,310712679784986916157436878,3909531332636324815,4630177654647829456,3441165780369028049,3333035391397409747,3333066177723904981,3333035376365024215,3333035391398720473,3333035376365941723,3405128181887939548,285334240503047353600979933,2900529283439801310,2900529272702120929,2900384137167254500,2900458903957943271,4017564951967118312,2468265085220172777,2468130931916420076,3333066177722987502,3693384924576101360,393660597941233,3224940212033041394,402469307429875,309520136673969680592417780,309519841453954130643530741,4089701713528894454,508035310171127,3765460118314431481,302267467199971058545210362,37783183744840985621499,2972668238117614588,3044796222642992125,3044796200899720190,4125660133212173311]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 166606352812086577093028229033531989761510010045834709267770842864840704420509244684424459636540498036646388038771464608434966028858008809469595956855215912380155129473659135254289277757695233694000923364337969500034355941050901622698292907662692740128184066198163843855297241591549069835112663683982607221190393135966584240109222484635482360869004699876673718552002098611226500237838078031226452735514906292722799030738001887424933848611491397416409039343631413947062168942788845542668529254533550984207206184016856042104436891192350596705600483173308975046712818427864259499621904651600410162368706653133295999576499247176780895440096316798582496174117192688127394008315579542606562207008713602260466093898003862704576263326374029416485471564288460951823249838728730834042866445491121826348551047428130973812711547857857136420665526817819207312090760297756787986603515895952954876117135023795618612982865221978661062821608496842826122353950590346449808360535066966179786181996232411287639767767573558142427423322740255364902435281564127500903202290768316265778124208164320538547219609908955253368015163850257391903533540208050343000397997976408211468653951988455898187256503760341246228047558775036445628076437890023157313509728773464123294014057225461909591845122570268538748852701210535913809953328633577137282095344298267313156368727736194466156110787756245388642466924620601096567378962020381105796088002129282605668311488177780953676820807843041261542569977511253883629354739918447689089062022869084093377206977026197570996268731829447384081987325556255435910848478645068581943586965167872765585678511898297353692157837090429454178081987640469583334010362895864840593037504479665263962476662932758415386303574564708670142268559097470704210247731648475852337318296107427863790811767162344774262526553746729066410989018058165104558140179894036568888974161006166695411966038517427175724154357356324222716555683404945342071183544045106571726428559432120280836713158080514668175485277200734506366442300265007913939746064542162830679091799447958638877031725580164320567011962640038061346481155844556656509991090113909609737412514925853009449879985039364776995563012433933989207983312021741565055893072420211572839302742738473388294644409472974543718587535545082659630940589520660945940188846927261955710838555611447907180317580255787059361867984077897227007085333445958680182232061711259257499748145743488176152243653439845487011846835189197987600081612047726197704142300087313830369000293789640961304429604188362916337501296387863580664353222253912013487350552216840670226237336342431980150453952567617086218206247315394252186368580584032107515673821825906207367422732240295014577257438551351431830494802137993222861211621819696412011774126823788780545838815295915969523798807697556642989044389918633740947389685915236775527430077764435561230841041244194808896604759534162804733263406552414644908902372799091904379194693717699904573362773975957075896505604352604370792448569322957862786298638888693367228497726935504358330935731677144196849486452445996143537154536118640963884738065399015705402876521534215622131857153778661048482437755843721141897384262347144455428355058367748240322968112474035019925148645099146254554413009213322111256092886432312659355036691742978338758561633386681977843421013115727721661917569502786776752168338432727923754041014547641490240433288681419646797215045900248459494498443144531626696183173016548408021962065987402370186024714774162650777147999072128222419907521211680240145547358619828748863711998207867784485038997017986945316379761486400386088957497681990154816233703092019541354661669607654516809565814903735704639120402226879476723151571652252048684930543143230133650426553022855447348187992371491021973682228067346112733728569278727153475825634588673575723472861850348980242766596195702529013589177150279505535441097966134234110)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2972668251002778624,3044796222643254273,3044796213784884227,2972595670350181381,2337513710559445538330243380231,288967806904151114130174985,288967807336567059718386698,3333066159469376524,3333035373143798797,3044734633616618511,3188920201175381009,3044734620731454483,3188920201174725653,3188920188288906263,3188920188289823769,3765464516362777627,3765442532841108508,3765464516363564062,3765464512065975328,3765323785583473697,4305900887143363618,3765446946993746979,3765464516360942629,4017666091199181863,4017666091201016873,4017688109082424362,4017666099254080556,4017666099254408238,4017666088514827312,4017666099252245554,3585298547746288691,3188933395314914357,3188933395313341495,3188933382428439609,3188924613448315962,3188933382429357116,3441152570391802942,3441152553748608064,3441152553747690562,3441152552137077828,3729418120178447430,4161763684406015048,35274102256442300445769,3441134978205758539,3441134978204644429,3441134961561646159,3441134961562563665,3441134959951033427,4305949251964777557,4305958076243522646,4305826106662466647,3729365358919300184,4305896488559981657,4305896475406644315,4305949273708049500,1584734937823747352389596230752,2436561007091750084027724608612,33945288105411482236006,2436527152446596538720227439720,297427630913880183925650538,288960574339203587943445614,309521021829217316309972081,309521021829217317921043572,2535586537648440792181857596535,227302258882196275537261690,279293744088092273029690492,34388009956585591944318,19797097653767791632988659221410944,227299897410698060177749124,227304324917506126621848711,253896560878381844193555594,295012731402221048802194573,261153657138559822728279185,309521022027578026697700499,297429992673582371053253782,19960169120815644304629995424494746,170155463524823686767427400600671007902,222468621639056406016046241,2139341748600753815682359768229,261155132806010540784628905,2139339328978659500904604513453,214000090081355298722165936,27303343091059478246578,280502668286327467560154294,166828499292906827820227497280958903479,24352170440183073256633,170160981231656687144048347234068346044,17526062023222714032383129681835198,1733309505859761724858858747073,295012731600467404611925187,2139414284445511014554293712071,2139414284445529079530338071752,2416724939404651450613618488522,227305210361248067991778509,261149820359863701973775569,261156904197888751336830164,14929438187508089520926071361909975,33945288105393228625113,2535596211121753634608466638044,1393962747637560196879402538445858148463839,10927887883476289683600170700654079898223981794,89521257541437765088032765950064113035155526005988,1334005251587331226591496117914216844145893,2535562341126368820440664421612,295009779653006064391697646,646567599135480330993729733594537197766721838753395953,19960307770096206695849335431410931,2188940354106518711008780498167,86603829616416445103703673678057666148322293626105,267204928253599367701542140,543192569820413,51427118040398589714932668124197580179456183671387227595355414,261146278386880552751478041,8519570758177059402889998969207625711996450074,32470161141624292914460,295010370038774063212279071,19797810808792143845019493331154210,261158969818808070590870819,170159033932141251440337205470414124326,28041321078955369510186,287757109908769475543446829,20771623968550035493797628031808815,2535603468218824695829374121264,20771663611648611601989458031818034,209004190153984342828024222872557834587032393302451308344337642807,20771623995127216659456479262946621,193440528647535644902176066,295010368723722972020094277,288967954964510066754925894,1393954106114065040293544507804626042172746,2535598632218290407786259166541,2367204931050850553443844568398,35273904049691459269967,295005056259511152869815632,3441027209422124370,210371393944979154694845783,295010370146974803480032601,20771544684763355480449786313717089,3909335605878338915,1125555037457071106449221045329054157815309978208712058,2139382852079269301783479727486,230923870856338766511945090,51428148128861814917894289134835321236753977615121307222717828,20771663609228546569633141534504326,34536232504485276038536,297429992673586770173769099,34977260795473318557069,47610958836590701757869446575489486059539522773809224399598990,1290433157317732867077861960576318361449872,261147459050506075830662546,34684058707055683253654,3441134961561646487,2535552680641041085551484876187,2535552680641041085551486449055,309520136169463166354863520,4449939106989618593,265990098719082874792457638,37928235323162301871531,20771623995146403237001125813040558,20771663582629964478425108410545584,309521021757291681923478961,2535603467923100116571523134900,2535603467923172352289665988022,35124870803259837330874,2198842661361722366229431203262,4017487970317317568,295012729672812405223929287,37044827386399963755978,309517479982480116350465483,11419310151569971976482688010827401681867224526,4269801719767414223,9220223582685836806768743162725592840011087692396951778769,35273453658931121894867,309516888839801699788666326,6277748302984567391541311080869757752016935580431640835545,2786616250902425889251719522988116192115949732087447897911243922724627028040103387,13114111920998821448981931149727275135630815384866398926553843532940513080581430588894,24351954225629182440927,281707020430324315832628706,2069015164136825738992925721650736446191075,34683860315545277478374,19797969277208054009418049148827113,5296681761887254163642059793421728234165981340374843667948,3441027209422124526,2416724952243531265129094723055,32322586938345965368818,33945288105411483809268,3441027209422124534,5296681761887254163646048532094382371671554806812751574521,332092513105402,340888605996539,2346865685694262324680434714403187268400639]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 779460848124979383611715876899359681357715638168550533381993324163316942441345094587685616984466954178570313816882698099799219664680858641014942163975517589750934013744754848903737795494868372444321839601119870120900387363943676654666786492034252705049196319993584628754905995688431569694725422706514961864639765120645006399129041317087477561680915923731374611222242455266123803660877174878386046236811797596015789291524012208385723023978318448381427999623308815460916773504959706391963207372724483269850789099203859720075788267022630427178380737118768777980860465403499145231979240024969206468905304909540068733421254800694584367823979932429649889195984612974506681409737138346008733502474144168249252480133971848466479716793993220031506249231724922302081197753633119200475947434215325496509597982673243459684727853897157511202110153028206433421173560329787013027005422973938904276775134714072727463933862263920500442771558448876237951887889483811030036856108267460847545937056056319964364098709416530274460164304945202456749456784695849337694465047883356968999203354794108471118248583250706940375463227066258221535219721685530957074651452695201723920779099135408765166816104064853163847965526109403976140867384147937463020455722729057632694518422445087363713837308423833962852142000012442327732221225537903755743918144416455520852281230588117360076617412134452609834622904095596487783727762499416306329023683033345942614434529898917518872043722183534804232333631261463449533135877337750795796008223222311424396092251348432273021682214389146992146786884252658078850349947216593902623283244447022254319528304000544220226028909413841142021745000558665995025403062845160382006335164950964682856945935232437151401849266108033153907448072547739930785190844755688140035865448811490947918694964654154567450364754377763429410017416985261078445784681888552807529934413653103388424669264023120206364623845496031338673772508533719602756919876201442679299183840011718439694012049071300581713884486524238487406575085772361443221425125254947227690867608898118981366319457547865080814783928840854053790585061201645592378485500220671958522756281007958801777660320149716576603572228213616052517807669369089249535970342598598316321501616475527783157295698007450519866394340682498243604325422803257445533485121097689333880652031601329119716703651065440275799766633464688462255104492244315353948205790513765638339787028105448197464241576199810777157857368453741076552879120181993545139667816384528853731336450650609818887856181088881272054418600749903656014884139464471761683559986912371454449209652476645013310139445170699478693976438176546882274019638492130771256796847447418990346016391998776297294058118169514794876650215668065511229545933045249947922387556190773853109214351044226540531928779167627465572926631855788999990667474389766021713927292175858600578286600369295502526883617470633367038489563743807094860195237774164955586145184145889745891128975599297254747369920454274121871142769445841930505148274627289752166912827284509544055347403917979448244994967867690119438314632530074489706217589458398233637112974586997840613766356645428297254742932028644326920398884546749903737872809059881742242749783734603547308438631993791379345303969159045352418493459005681076696316275419454061014392680971329565052440757148837425149376931929155997143425143536200170894598046298090575802972029330977499908553231717492867047143302049912881365448405348072753173484273031653226660822891321238321633389673449469)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [83085188219319142924822189584050435589,287123064924724094276169424281807762952,26611640623529107078737551063004681,233958488471912458624851263858265601549,29856974723800044570442618959869454,10385831768338971542009828029904402,2535598631332954807236491752981,28558900509164714169729300489090582,696981374021534866810227271243581487494687,85080734133488141592428278340436244007,1938474340883302670392034583190332042950186,3723878399419406515654096598571,2297877871589615669211180840492,28558900509164714133691718383449645,36454964027177931060784,5296918240159771736930995282465044899543584561484534003249,613631927649310604541918557166807309013793272907314739,3783433712218764044866278078004,696981374021534855929304634939154931463743,227302996751809671010334275,3723878398829110705291095979588,1257898213499792208667982181957,16345114913037968505457868339770145468583212248475727593537124081766381129,10304702164991035805320445764056654,309521022117588448206272081,295012730825764712262678098,3496093804675423790061449000531,20771663611646397596335467165922900,253228318989209752806616308317693294170,227304325025605711818471004,68697178672112576322855961288889438056367640950372,215211524946524076824802918,2535528504486444589916928030311,1465880603761299216141966259817,85080734153315734698410127704976275057,2436553755900015486608018257522,122302606976210525231227183333777127029,215211524946524076824606327,3763492480381300654491941320313,227304324917462142935250555,2535586537500866839592181184125,696978714916476474264982386881187235280510,15254204377536866687000707178313347,3179184777706098137872320181892,2307770510242852293463073568390,93547078084425386124579238983620977641053162780296,297427631382437072156178058,85080409446566175342656931329540634251,696978713942881193163225410263440180164237,143571390723706983691033610798794290832,2476175091301586310109243389585,3733781915305984538622388876947,278081128271184132114953877,1290435816017202520108163290028941621212825,2535528505667036210634339333786,20365975771641299059039754670257821,2535598632218290407782499497631,3179184777706134175465432168097,250273620558495683493508771,18986494603093320319665847245747876,309521906696472113339315877,696962762638974782829834699970739249886887,26122913731888301881001,19482031767178800019119,1624356273226471383263620118193,297428516934219192882280114,2297853678904484611162687846069,5709671416650406949497135959607394583182620347,16771336503528364846028014775937052101930923712,25312216875894822383378277887558111986231308061351768089573057,295009779274655323624322754,309516889110017677432469187,261155132914114527249053380,297427630913871382464181958,2069039090078490595482028491952406785701578,1862074615857860480610784917195,3163444984615593443094841534134565021993262864334953002703,27155877354625513436883,233955243335930953367348563525986170584,33913100087572523981766689873868506,85080733846266708632088552369308710627,1862084287411306759111644624613,3486233806575802344279947097830,282921554708838226303334119,27747218061667197400808,30506011840789780536712614140753642,18012364437589522808855196717823724,309521317247553995839911662,134469569977220532463045815274796621343597138556661,469077976774987722344511222,204716121522546432317279392719275898617,2436547709794907636436384298746,8251945478917522665645625362517447894324885246,29075095441968912054015,154870071730134526129472186684343236362,309521317193286483294435084,1822441187802325005536764638990,1007320886820101421965167302425823148816145,2297839172975367025300565145364,6277832133988982715198365256597331125532059462009151600406,6277850113384979818692331899274797930913585922786819094295,24339961202507793713961660450125593,2535603468218554270910697518874,275159607076763946997125635692680591134,20771663597138697861373962836719396,34536322565486463104806,30830530401702795198805484865238824,103975590020780489202349868,20771663611641675229852597520709421,3050424500902124420003460167470,2535598632220308038011507193647,696978715322273232442685178436080498784049,680631866995914133150873128832839021377342,691536856232048346562072438830242864871233,30830520495764186554722439661008707,268409573888082134455531332,170160332115212391907878313500628924238,28964152526570973050110250131797839,10304662541237633958188501883729749,2179035620733156281831045216087,3050430553942991833956418369369,29074789135630457386842,30507051718885703751330304679917406,866419994670943,309521317301526822622410592,82956433250,19797969284462346526698982211893091,34388009956583444461413,1197937505223938101509312914254782700894064,3486193907448872413047189714801,261155132914114519732598643,2139382847946568092348486039414,2535596210234580506016970192759,2416724948111604731999782221689,170160088815503791401106830765908244351,1257898213499503969488221255553,2535569614457565370476894107522,3763624253295746788246847108995,1584742191379025358923307431813,20771524916418241695876078283929480,156864157677276160919544403385244989324,1938453072505124126963317885601132298516365,1938453072505124126963317885601134714435470,83968790560857883665128205353010952274606923972343530946836376,277816521605200270749173371189756311449,2139414289463565887338894276512,9342829212264654658836209840592815138541645832548680087477,2535598632220019807639113578422,19960030355466986186761991059453882,139219004098505126590474146291579996385255122319304,2476177510334591968354629728201,2535598623364970281461831841738,30830520495764186554687263879346123,1393918878164177235170451976055854654732238,170159196122078928687156436324649285587,262355942148324517753927636,500954136062493824407581913666524193273817,2416681425307079708164027463642,37782931523471180511196,6277751319527515136007194775845976931325991433115135686643,28272869475234388395732675297529143666366032688404255991752374973855184895]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 59024829613382149845729325250376884459438243577647630497886984979581901362138656345615194933110588955596263054015008263763602306289690943887927736477436595168125739492219937593007041437787135812508234989760574623975157732679550834079915485766309425607098773439885478293023709416196515893576288664996423518841412624961723335615887592280111316853158161892681794628350309351112871679245064886858816623845305716623675042538553120939008850422793680839405819370453879599086610213527765087807818410565883112432748752486243169391909364226367516654763102017570060467143780856059336436115735929507875205905381726531417316622791678324122136046855349276096062199479814694188007604951433973313054264640942158589704735014565946169456443667300787852802965252384744781505258698596475319487404534525517195118437682822610102421632941115593891844028975346964389171393033057818926701943298821748527395985812627944186926068824901616160670340586300206246086588237450655226133995694972435343993329894620957461638070785810257280373289180767922208581472385041814729091085983051740924043447628348491806202541271911051016446677711616032393730376838005879193261721675937008161775821163417684266353981062004711774913434389770736689871092002889557153919802267235559201862680854523588229031444339139514793532999314852405846171852070126171926121076780516381032172985237842666110540969005916300061888858105236989394616213443584308038542578764440827270726064931074073045703709156845076680322035345665598966816747083043740939370755261090864868188742525249082848244929223054856412219942780407689852470490313286442849180314930022557886506117302057767429716430785657816594321998293712876640997928961979857939094783198131410308451442982760701193730430901587406008831953759338420962117858670239860055972422512674706052437633706717646011886042317197135362309671866116894514119158631577450490347152179495119392689385382677951590249648132412253552320483457044170287154235392396741947946241222370242634147752845739784231271790277176037656846475017332243787891927975635977262788559359441291938441937680366862562796164549807190854843151167472250241508523287249541861363478528861440004775296526282327295997834883422153042114438689582312941810310384573800329554228292203583564406062254781827048990355120476899132812454181918144259300686645809693481794952158013672534754958840460562283712246948372049319333531573378390721720782141150761136806563862545599294466074296744161708097796171802584126601724992790969358226714048090638042903389999464574348901377905350662110786466114947907566699261010376152295459117068058675766630356068222420476403345188804502782963903293070371065912063270368893404653380938322071953599853892887702014361777848051083819025190919948724085254365034728995245700413990487828351378584591723623243981294692197734541986907074250292729494774729030054332542969106255276459974885816275179996006396593658397864557346695727247374225886280596560467302965491721306263945167879653118586655958339303108670990289571387878931765041620408441274997146665762728001966431543704382089054048082397823313484615387140276026444410961004739154899244712292825440261337069935806683041446842719192981192243747214679200899680761907730734235442867272146495537130727917562687035721707710907922327913908208683137698726413840786366331062536966478809444225561279067976764062060146761372465737499308153509213)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19960169128078940508553665413691416,20771326824241697713866615808112671,10466961441816264005344991806142513,23041728506159402168703226862942260,1072658424582349537143467203701044407613498,1822441188097977417226865096763,138850863026540567934831976590658876759368690219075,1267796893830737765706001856623,4120019207563023184390914062464,76335589549566549297405889044357019713593262335067367876245640,5709671416650406979207696902906889940396292267,5709671415983845652111005345344592256787331249,4512041061674683240812510780957720245241588216834038577339,233957190397697824917944151030761273630,696981374021416008849387202072283873687839,649560388979509321898859285150739316694316688483694888,1328605927468720335677978780196831289588019,18824235340775347997534425465764154,355453291894179808251121214649723952308173449830970036112857774405,265995558306801545015474545,2416724952245134518003498760562,162183666145517632632546749664694417780,2060125672098058715791563438524,205712376957264711296264320573062699424027630886758372206419524087,2074446389159606294991357841660612915411448,205712376957264713854249074049900093780221819203796658279766178301,19797771170528532677318195191364095]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 413770859472168017601836013194712371478843833424107266856433857031908694931792680358236601598444999277655081951656966557297748783616985998559107907394017890227520458878898039053369667503993120119792619399497709186453032633350597475339104174764819007140210592908242381932559783725884613747389734719296639195717762202413289358344582736475480661661226654045159168520813755733329091352985080727999559240111217686995300965729554324911390154729710672373765596238250589947838727464439858037541760652239798074975109976434762409953797395334026869269332752499683932600446874205197308058795680850133748526398267927220915110535901952417747807064156623082857277371495122648209511892833735865953853438806128694125190057893256134740490447164595320725252695883569249781129900007764615842411372861011900317452242279437280801440181982244385188300482456578902340911295774572296174288085453002865781914507875749085885017245800089368273974921010655366807714569093997495879664247765611100303144301694517808720464486969366959871519225622712240445334866246910667689578654187302840793748894328902018643030405875480998880508505749546646499992842314693901289521594499960381749626366937483140310132009247939118272911687995865697087273007326410741850818396212869632943000025103165193922905305287360057372078832035949516987432449929927265749728037029420840620489035995748272881519491676329007758879406992903918817274173317508123607139208876082001721621822399837087248977706764970228008283360278579232125115286133457490991346701286319164628502982672992801692947029776915574351512686907206900860407408758427476344386354854706559814667912805504858333055093783774993985025935186027988096425142685215189537406885065951243115377418348077989429179427594129333770009915722859784673195476981484972795373382007445245818061729573487598123757460859726548555425891128822216094603714728083836291958543271664694160244806144623858709723979033024994580554328573149017838786948496123840320489073750450044150853713786576229110913759840425488677578786704047188183370099004994542244338947742600881162843175872116855753538039665420262997085165919737681498510123982884731766766887677042529781151784275802199489713178561634639581948469686287018520947622683376657757221427129548276151459173047371297472394589728049950184246710236574878562363396444660053637394714452567468501084350232868540151817338093806024303294805301903539909640428273963389097337661428993833098407104129938019814813615867240701056887942336472199265784557988873361729467998201092612814159021409229286097292928911314032961631241812371326137382997174859176486889258746663600768308857652909958618065412399392634318249777223629710518427038898895449502883000541681968730865662589182090292079557827896483715303365646249611715986687079483643023991604422498299734648228918835638482885190495191741502530748592025048623509995849697336911685226272)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696981374021534855929305049270319038741032,1862084286231111481546499340883,2139398573428091102713608944257,2139382853850444941256790129317,17525824338733695121421126569835175,17526081856871222749514195301317288,25111374140291102453157265694953942800784622910981244727737093,85080734133473633892297085828121541386,11151712112845340789462122867077162191831743245,78926798087284741428571858972036197441888242809631,19797771156017880778713777266506549,2139382853850444941245515840389,85080409327713050205361769213288430482,553780513980172237312594242393046687964986855264271253,25111374134301868386536079770311597014664732765462907614018468,261155132445660990427249575,295005056259517751550950331,261158970233154638063090621,25111374134301868654172244742032749790170422005837787142700013,25111374134301868386487077778867742610582231553429557701917689,302797949921236213624900816668331928606530263343679922638803844094,3486291835015143842081210907647]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 33507680462267213457363079541277923123126083034195508061132228852215539562287664817441173800793300888887033911021219345458414757705747643262322137652528985623533986470745966022232552980570325547768321986438215296790637641872836188747929916828856956112182363200571783112239495747395336228428955776588628864711890561772561044865616900465104365513967854010499755849716225633677120013894317945715962378700983389243051168774904445833131855891698586126129573500612578183991624532888350798378266638045584180145187019192159509520303855235849110936185505198919837801395979242518634103932812933196071003055236226182771430973777057363569595312094148372024997136710636204277379781397614223997371562998800175373729126566261849510002038701259891328052619429693470605421346505203845636100527182098870256976433175852110747560401171675757556216692838990095990261323658509686291277198671149371997328843066417816629518824687070671949532620835536715696379481323244865249783183294970506321484584153604280917104311879964498925358118683283155008769229563402989811740586188706518276818470949398537149201667695477411841542159820822874875157818649953792358564156818061721738504344394919496584092194297935315508281392481793166188073518800507863103864951765267100131352975359962817213529514990917323248509947397979387591683351434696262221781709262935416257501135301513484072097294491510035182769509615605403407904864852317722225026606928391345081913953040060494445133596146747415176002432773505670864296712332640903589038979645846141918664287149756674519572092300253822016744902045774216693791012289855144482157611317822151325638987261296374771037732864336952168097753456227876475677698811260982365738274792614934545712166766719204398440886926695514853075005066433861155851957254986423784538648500225441987284774310790330361988913966209912652846852539058091950328577365475689045217005437324691760964465190544567409237567988841020586664542050382722794321894766916506224063229768219528930243631703054587742089861010568069322234247684142291719600270778830095155584252755381614579220611067393053695999981068572927440877684621046872868189223199143150970214981102732318937078510727831994922172046741316189981442598934622185823357624285226929742288080259955443766929157244510788454932251261752292393934225425143125078676843415951345976275898279119413872299475410908042126189902081461335727520536407810778775827766353934489224445693675111282857450338599979120702681421573811271034146759262592662113587550741061951964000854239313646873009258994933208240022724778475382372399652704595760038725530581031369441419824080154931996656693672906323220057722517546538777704460282404942385264022033994607761107625842208985108869820056470428969527891866206698396746794422728699772696886077767418958317368040057857542400654604906400890586347538457468534865666549467143245230297088)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3065353287878646043272348361678191236643338812672627063838,2535567196014909728527961308195,2535567181847377903568472554542,3065272472318732784331857641170760148878413163312747527237,1328617233046934563349871148308126406163531,309521021757291680311753857,309521021180690184077524098,42388365009856058952984241292279078079973869370508,5174360963117194696409209141979780315047672974,1951196625802976387225718537479,277818063226809448945831058095985016080,83086648552810605845092713786143030644,3065278458994814701042936333014756162952732428926426693026,83085918346450797260202215567088696742,467348404991294796019880012172149448339445904622931030764635176362,8631661474948665881899392325356801278245269654790413762002,25110712072282240745652088110211686631656804670374372593253876,43591259722994872239791743738165857338963508033643724499205621,10323626358418823528185553722741810628978006826080669416959]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 4987964285564291573984841761142733516162532578466057975331842323344679648788491499548952634336864876972090574183360327758090599227884962580732577759536722445527999399906926634280232777486337156830481781593105553980083918939966124815792257909655615709767788379678453328252511757521018855338200501494418903231731370266021308279863043217550009539498284615119989536973546229024503592087608591754554461601827718502289357443990233670114530819604171641814218786215616921770635727036195226052660193405365047356114838283789103189022835678532220203612281168025551943347259625942035339035814628856102509078473541326596462362615171706087256622761188676999986701286314117047372188466778235536208124695170230473693886584930201438879517433336881721932875170539919476479805981305566926233492576268144374271662459615164971286534763968153580050634258628087094073468166207873150180687498471797561010607386240905250424232440251543622956245309055776809546368989395327820838117942655368499256851931555243040078421417925059359621111874547103516517331913841726311174460487496788495544876430314649026164650925975854735162214898792231995126491800999318659955108391212579207501918832197625273646181922004002232421546939938389462879042603985340095759249220082578814331659944530448015325245175106274225403000194252426115316283707036791740989740879117454205419546895236885760855883000418332347011140887178620974397371848249674460921454177027293666232800952404718244483760904281558158492091479868436995153971966992989855307298205047657123199348723720401001453673235778054535801480116778704479155504886491669131261859523518773372521667382229503932541641074943342047508289253632241010371148301344493686805317376287087321074498584383906916691548600320392479578146386940622082482817683360239965605715098279728546361149689771397387292140235808846034623370968453975275242838069005575780573909547064201478359167663699549208300387448971096710867157748072908988914287940277690133713134256130417379197138454803820850349629928937612157742231916313751121299979210105710128778553497243499725115380425582244146249725546335712729881639541270832094087251340489635966089103737071635407140644929964685606708627809513918439620795837425400835247398875278618232846297677133094850165330061800363033278252637315323071245547420140454697646813950853178245667105515219110651565701647088657528653040505015191385525087327018087565633305346310916199858601993917376984276620378998211714240555813516066204749324300233241516738203088799306349397308077775988950578793358980667336735868962153049634249526094908775056703860321901009110580847628910509987699114603136672823579077996704435533858648461380533693012832016534412737282398505454792587295319788272309631372966641915523262026596429256981805038339842904471014011775945217986141893954201562014636407446301450614045616616998460223260139756504952817775331734)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [261145687928841642823138900,3763491271455481050865130684079,84416119897899106855437551504955588411,374178768281341312360231963722481196357589704814772096,34977260815278487682946,9813509431482848688663910144334578376822800291,5321204693928177395072508068983497570189329784803785752507,12283180411961268638350661017354124927768883333127532767986883211338138491229787777811456375013331,5983569022246630793257125902166912463904168416462330544093,199041618720467486034658316357421718914362598536570486552188501759090290212849,27610301862150828084115177917416206525884315883622766378930600979818627069,128618389034314554258582382874326578686483719798783]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 57497541151299518903626874894009014153838792385561921607145698461518175843836868000764235246902917530813738690523275157137596036259177918254782559358781397898043429761916396749345373684315219042399532772626706059793084690407913114535664003444196243893012679159605426834320685545476781015869239143467739418913494734895511785496985218103983081923087061365770631511177217387211868069001320014329205289940697636100995520033877817101216479361584325686230934810076214264221402946118810837346375149720127439296480821484353568318735236857421738367485209190195197220655431254646105792652710807458794440188390671352776968473739868228178057213555366979367119828769377926935976008536974654303067674379655985793987956837732962719209879115851288289828749176600990487385894669800199525497381742881039196786876183719207857476568143692583553173800829973628978637808973758961131771105234583436011000769332687758487007845745751747168953662662295667397533645065979293014148408353028179075952978169828275374149466862898798272119477299868509829513392746018046675703743880171324913072068678454101425649946287840434783848904467982693304514514842135264398737814335193677533683543464118798705981386758782306840417579275228634960573600941974305568365026979597015476038804961307744953573384247764231558582143066599318469707465823043618062811548955739919498886353783088428462859608543045494685493510293148980399586340293467950447485078315098355549448625467430222933119921693886596214786817231108891353386197786496142347855844720013154618635851252480407276112176958618363254420862822037240319700797601724837762006318487180059400749553520188878662550134166109809429106966498763853860339971127294452736657829623995271766436964558164013630131266572609164318769048865364149736270696041552183722791354054670220773524299308104327970653750126723854907561639416719827708445095765846939245279494924293864896136261150211561707183934636444708547267975115965642641610242127032116775562766391531775299950673495725103119116012422417327447212999181780076389836869705730599550367760992752923014888355196909114701132435906203221650491273784683208801367195219156348394565913985754712565925713957442956670909317358895399228069081405717995926542406299762652479984722475892298985669035671128125248644202240872390093089662868649782830531475778576422328065896488001092233568557802105426266058250850356116141220035483468232319300021352532535235695132205228734162512193379679787312854938717497356828129618539686052086457290717486371956784840369147747132512298882688271484749227748524322757612633079702847362536573937551433473070088571561319881171044543509689083013147389021776630662411414938719200048707371232651019527219939111153743123451801908492179661223550642043607484563151555039575363585012301381579420737998666597116045108089409404498641829757)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [9679220394877206880283058678089290183173914673,2535528505667036179848013299762,5174322843515676861567346148466867138154086454,2535603466890064579184571400250,3451235209911001270266339951540423461234678302851716639689901351780539,6277835138839203726278978996409780940882912530005119090879,288967807336604443114193092,5709518950208928827360759429240411201628324059,696962762476675873783705716455694924300509,85080409585220295445897991634620661985,84415795537805400529972387965500178665,15543100234324618193337285541233326211831976421142862728893050813020537532010816520444,2925457010531634569783680783688879204372168284752539167550855878689066,2925457010531634569785873259152327544055705227358796318563954837307691,20771663600763407879670537334505772,377171923634595001536713110259884143981845054662787378,6277832110603618429621242254116124261061280616894457233715,2925457010531683633589154544443973874468848178892611253768491462967604,24795396738501280448821,33831970415302090834243164547105237,3948091672601353917671546384613028619267488131724222284248,170156112542091316681658199807118721508,28272478493464680907902543692268960823188681852791602747699106451468468719,3316458526295330705501480071761320174560198628174017359698452334723575,46773449817457150932524353589806487524611707257343]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 62796651755567088099800587107611205191351093380617078892279243232869141973567859531496824246345061171606525209387436695062602376834266273058558994117267480628472227651966417887256905806558648761671730441563156400137361087355259559031379315991161031389221903735193565402992100186999684426656447604911304237685805560252387251129366939184009604595992201930029634442923058246286856579231770873056435403184395369672051950903689737562146138377117437051992788328730031019577236990357860822845640498922681250005466395536655446692659338614301068108393475075442689572649839609693419201188429745257471700701019566000798065642031672136064215020191632636534009842596082893214156024557827761286856238245825373290874730294062539483948001498022206154469575727839367640515418585556028181883405912075904866740613692259860874304043873597891710865192571504287735511131401513929635614591715570926073994201747016629320864049509784007308505123112990908463852509264302549843255388439654324009159141228235276374594420683481936447289401782828048233303440834525711324807002187904376944739268372455443697641564610428214430708097926904819910283536707397368753346655852520056067368691723122061300705843311068851831397074523553330838058932295759813031803202628453354543535510439795680010280329832763454441788036809452634169285907970605778326303711909634237553468610901765744854595239612072497645311321262473308703392701226456213857852993209073035434743731943962368491904387437970746299831179776785856659819630786101435720731389134068746060403366411625139573781300686108076903199344192688565745285209089319082321873047485109721675506129815932118695945749159369775986782935940984389788125401359852414149083031153039052441909123623280807042756698715823761897984997263275177809160064195147328457123870306556886651085415024371879568455150884408517148997223293703325337021342422016893812338072832324708645136317096825986127811448786593866328830641802455570598610471809248153134015578435849451827407651854938896129034477698536950994259891831830332637492246509729421915712762748088607783791154922366282473150446845136039032432267848193104642831198295799966486957137575165155488346889390047383123678194108713871322350691687966316919714160518088448788828444815020585816534961609438739141621579702163769189210768522614705996246796385780979076110352514911445827507079741983902366814532201978270558125918683895874921681325106144461106375837910626114587632489328839661650533297957293295906870450072065129662499718545455220404128190570272293966678464721961472442647214875714631098020163146713596512217911944902620346046173449348278544849469175618062488366182494588455885144545372506777209293531874544657136942549992406648775321626218036357597023269714404949971530490617482903204815896757088447609220501795284204571011949437941310863122905977276939816104168155249153639714259751613217991030267332)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [357111451480912423069296921663154943398057866321119392607273894598,1862084285050087471287615636167,34536232504480978453217,3733749273570877078898041570032,5397422868256819770357688302587926526751818481,500954136062493837708127184733071045346038,141255342299939995021243381694099061221517827988440438740941483004140024029985873380655867,138256263751080854946814046342690128638,2925353338722841945493680008137437297291555736457998482304612213867333,20771366446794585816978292242793293,5395033863871532897749426974561460188788024436688318939993,85080409535697858171204295729114792825,3195112441031886794154595335484109106357197090537434227233146341737349,32468539656637070853046,20771663601974991489778396503753663,2925353338320911269013390898970698552824496771446049286740574807933927,3138913082609307779009860023714490707375595781336781177841,2965951232182752129275072018878123787516622928616794520264376706024447]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 966122788560231890611064772994332927488659455531851278301439064480983836676214160390137808655754593306655886308335161958146153550877715281100047505737952823104299603740309331423546368599637686975555159217539468782491490249881485706691640305429047549993158822895693115645521595657162203515003875413879233937765429868565211668152244277626472206633843712401835723531625240339108160893141449623749978297108158007299146701347462330061149636253692788963602755721157447634803663423687798056799708133554192563067514035583672582548701418863459629537340678634536284335654923500969057592260150928918618575505045060165577518773746855183628463088805366640474947978838588411819581684874373691376956222006752482022854640798927102979617610637093304925247132280600771844629604964557209871288066822838355156829364788040364588307614896085116617037235799351416560411980970755836390704495423868030897518377431420632886623716078323526568799622326077397003981512581710504234443072461715205845459817807763034227480781456571379172207736405574976345227860314763023097339332665331268408214064041050673209413810062764550711962427146389109459593026505293509164046981999765050296957837959321098853410085801133704763544872070598520290851013080460065403701947724341157372470924388334512208722277088926450478091295643338808401587816716593619704224191732584650919060871459563893619846700715128678627274350671853910968554398655149229215995886349280999139784964754646328583604298829268548766621833505754875511129132525718413470123866176156296309790855033377551261296735029276426310912075596506405956561258893983427728565162608481816455974712882515718571844179300661165529044775345524644641355817795971034528777492383762291558723997300668703230578049218977931811722930360950372055596357164646475147572064243009803110732884258098492710808067398307736547346421004376015372562323947616816226311624839624809485545165964812376675927470581798487281476307933733361871433901799235470007484862683704972101525818296761264926555044386682757733730317212026207098012821862351048303004547136170446613720433583549878313813956730384759473654143257715944096990154446865404680179246012726005823888978788273128985302819846799507731365444766435669063453339570890812476806426503938048332543240295565176076508306606597567167434860395645569443699989566426287185183291149713136237080108198073466598665464433182471064850734370961893232897145028663868450674048785335942853890168437284934012854677754429555756778449196438536569349949651342060891519252302847233420606751733786907019821027941353082145955557848853590111936537658899189164925344227985816814079869327696979114078242230483468798188583571703125073404853111937290695610000150743446626649983300615946427639276684000239284091782209505698928992392421144250529400558706349257103807289571161142391886055732)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [85080409535697858466352200908467618836,1181542799902874100026554182211530835018781,144231542205185259799261282044122285105,37045277922313553986735,84415795379338193840325076679113229570,43591161643280256555219641840791112539587565981916281071355147,287123064924724095604334960205500663053,2416739460829880829690985596174,1198462580962195445604309550352,261155132878006552507335960,2416720112407803767952223388956,19797969265108021131307258585826592,1862084279737208899713297302817,2535528505666423584736448103714,20771534832029731627527569276618020,377171923634595001536713110259884143981845054662788394,309521021829408666232440109,170158709324407545182366215014141838640,2416697142818636353835506484529,20771534851374907582130056791606590,170160169955086836293912956040779613515,11419310148911515955226479741719239709822764366,199125336997527772308871195802716579312825815538805046015663687147,1128483881385618805554069287883048730539691548084815355,166838073521285521891329411085467862524,1176146804290384136241081364631482105513471]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1136450202962839107447413968043230851088459540487937454597971186555844314879532168726612036519576498341798890908476903567820240249695265100410022972003278861898841492867276002085945133224549174716559564559415893857636534519707889477249370104253535791550139866188834591305874380252452836534533074487849029216108748381273296734703879362399721417071810828999316657970096501717543074398477959818267631333684733007121991972121336653296851375777145927165962300238568373107172996205397200160389790658609971333089026612466797570012092924021174427745682592010170774222360128096542493296333694292901089035942406880951818019524576507416443228386526207450016583396369860553156928229128643657820409042194794503281707207939974272850239279961682379909059427284636681412670427407473860194565241398127553798079214498810833526257236571004172065032142506613423569650636952259826052766076971659378141912732190293743168083187175039840343090498048257109092448129566476990638617976830413135004097226375844957146065917229238300866123459330066551293454904164551455577056566765303762071856911304387167569385006868692321600599365622306587359581111299650402865477776425182656990281070970210803838947871021303087364499750043069089896962832678091516947872801113356795135944677379792259915021308148743537910601559297757706446478365952680976925055642466112008807121041120841355675716971586554022818483614473472643746264401213249959576827640371322090067613791153586588671707583392114359816071746885535504891409432217765917744090649798142359359508446817322876930004385942557619013697569923823190089949895979888783946261265315486435339632443696697643055428988730938243017040223139929550973102151504355585436377162680816035563018198020125548082756961498356716807343967690617151419546879988973076787468982761940544257394505330812431690559063561411184338110898058439805590201449816757957200134219067328012740215200881600158327692475264428267254516908299421173827676888848141202343487207730602095459930260888334209792059283067934849960107464005179554774545086882365610817603304469643573731861858667369760017693702286808835992285749533482388313114976102993646600710333377085125468039994086759943613590833399790495723977501988041283782952830651895801215025027989686994918454280176488593502405333850352236859766453260429689644624537653538614538354936734819356708895415787592566833512853516121267218824336178592514038920192886395055048133667081046945086386680314053825737971713790015180073233003884911157805744309334723034677821417098700137563815159391183805514869030720626959267827796626480618025539392337625213344846091417525945009281288904521379943995718735556358514580507516705069497455818692614871375397690387441674419880908203910725684013999167305381694631655314890135157241320020075032034515009837671091260650062316048954267390563426928694912823881092446721777202597042898244478341416114)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [143572607945603528713495913032230290944,696978715322243508581787191930305257686632,24307243050150552730993344815734343047657681497453778092312187,2535528504486444453575875577473,8043183178487154698203378529879442507651454237237683439287,24307243050152745607881107063473158234113867625669356981208841,261151591103100416586172176,309521022099644417903314706,148226772090841157209227410282023700246,17525824338742845138919611322615593,24307292113956026893172753393886301185647682560873893606868928,2139382853850480939254598354881,13114200845704411086041602272198123693065997592098867878977271262215883750308298508287]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 31120168708832226885754135019790489747862211437775910840977103582922680305558685774212202547534405264732473201671729413387206690707411112356640855205447538912627813024579955589457011106722620937789900531570308924754054561061953940276759311023429865707244427711695265578284223148805656600379902113031886603126574044071434038136478604209393176784279200753304524570279749412994334497718872366714249744226584208789717817593616692304084319525350264131016239031913709180650089172964198306933956369574456151108537495377374289305390924577128805096881101149227135893956100556348224275987686290909265307511960398717400247223923912786003573738530355607800048448228600711683919863888244405640716689177011180976095741027576353628359089970796631652725309040311321735288852330816608636186661833673811035917277661565224699492445179759294898529960938406332347485369303210266928209806935348554889913060213871015285428216546796655937613447420516849774120493258342956643862559110942135519819000285390612025204253926688873220124639477202052470833290639783623599722887185090439907404378626132624820865557847995721552482003222254319319256822245003709300669730951930254878291479258728131073051508052203468161269148889054711486107988370471738723573802771873072149477127176879494880450367342571273856513586940550339286220830836860755291565495098046190318708261485650896606071556805348200204497794980504334132552155103088070831010954729984181085150369048294114488296352699310706985943036082940220798639025142612707325825913455940802839271804923003391399856867814215925607367096854388977164612532922400703724117984575413320666765287038794038417323233253923958929478259893208209629543779260552978134491050345506525636606421845967036568424967415356095074185051312107948466141985982751273810216827818321195081084771647798233893012597973796843634466285705559223248491499524530673788347827089252972913510055703275675261003693355831063501025143102035602411402559647140245624987652728793030575741687415346071769915214114667874485596279889540707492080365463604421247660668990951142402247653078368609522691952233786343073064988914182844022534007797807783286422780335963420774356442076597925423021201081655523111071083757733515666018175041247509606876122435703792443001010993261531128153095546282847478152334055876286113464631675123591894634694072642679612827706750901211588673406329774444995541138191743609272509217210041927898943306010525552938281099837748768651408903811979728378839297028192144748811404870742605665615260745200610270635421582567872558082331054335640620463837450081629995582430761276871768596047299343864666045034203381554635407830414579346307858191511734880315806604320454067356955869242152421228072402718498205414077080019878706676952405248587755243484535340371366110832486175284540783119017761931277703630160)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2967192755145331143920086037076946172809775558025413806107,309521022099644417903708190,2965949584870438572083139966103637801811655415236644019040132094117929,303476393019532904718551082,19285561661843400996812475524907025101231983270098129370892422,2060182498991701489093278451847,18883630985360919010757979185323763690560655509377367914203274,27720594786734227396492797675299046679526974775193840786700148535709550785,1749122745862997165359607952371412785315191694798305645196149426127171008250136782,170160981271161950318920987361067977045,15543159560587322847206877798621147190691386249919982541382239062076302962382489143638,3925366764892414055451831862556268916120111494,3496039392091609289092491397563,362029886241650690193103978137149812247151654287333888449770047969,33503214829785167579618,5174301065441840874765391054206717459352570354,117381519825432332956124513095544437653182779585662044088526071887991596718724404385827325,2535523668783436211029302331903]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 26628443226895573412040409262662418087108125143754228296071553173632761344357298731096592838028076399415254741513548716716040369642697935342083527478490551900387586397566948864423280172076883596745774509217297780178154176132839638258868443809707311509091150239914587000314353280332958459506176871075456680735389440517202773900508715474490727370722627715233819741008491991398004917550799685792997344122385422130865052111079471107191609241273337354049589247764695569239869915672566579256394279734173691976595726697794634488190869908113654617223967730476601822142575847070629522027786717265208361246259026519303557667670889958143850581455226677333510726775924391184861391858086411435507331751921953749679580694323283436718957887114327344974132510455922474932678151093469226082778525422996598951849046087318042963518313939358234265584604715941118319582131353383756338296136011403654142348016901111974213093766287684332078927812248731130194868967936366742022133310084571851207502797778043540738141525522043429142792793044927658481250503171731381546503004703432746567969749976204956503880930022744422341669393210226286738351314836920648551488204188446953343947345991670088166038297435952919733173272434985423008621411495848129757825319630163257551632269706544515009817329347387444155024420017648659007254100402418744794550082158751377476292561236745524198570274170767411592711590280877825785815598866700457483059506759476040547537837096911433764907053004711751237978029757652070549988814631385789971663927109606474811396327851271382718091013148113552593299472725210590516850847518926327431600583460321545464810597069634174577683539975553390632126986028105498472546251136083284761424290456600575487923768038096569629914421760414240864208147949311753941442708704734181216405717583989326802902775241378953419058353172471512087534150679830317685849399333653373271444436863587620887256320889861834100820272615117456967803215648077471904168656029565177326565873049524720396937001350201646436720603150740023663710047586887889819848355653593394647324556876728551091470273759124056253363325310328853753991890473602819442699917426836989332043068202913704852389300605549033370182387444927532283169489394737271955772753385664584084436951305601388421961100554374729894614502786165204901238435015909451446287913343772695989999947125584794612954318534802531939264738974900718899517775637300676823730837687950229310184309515369088625465981953869984650883092570088607179372039907216970797165447044157278981387609129685229505437417216989193156325898168157143404161135539952687884467314398008722636180238154437038261427214540711782202988497948651317147942636807395999392101604290094414102313869118211101797008471767214066783194223150797363780787776732095779462986075300638908321816846152838423174299886305134853656264859954113425773612)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2305130735517690308930416813073870965547344704615347276485,170150920126377239898779555778614938391,22499437750359188671008637461850535119820203129448136152599464,1328619892881912108783016750123855933524908,44193101347855557390825130361078842994666751108574694267308983,43590548645063910199676298501980252415914118486267407630486456,127322277252236473717010295105163525084206214942731159503274047027504355050238079492312063]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1019460359788603663493068725760624262546208652804871151055076865495755188024072992857319881294122748459944273067889658157180283954038569693011446626007219694300433316592459690302813347329104671307380674354701622520216602591064097779282855290487341115470247014981190773217331714318673139317063766125712339244080750565060289603965308702233507751426940130003973747424375469439665024954565311662093090507174211866746509482866348312701049628447535682821020954985106129360960887700826600188954867275652759472218923156275310162395420089683090416694934685096157475464061950710153324504887966302252346806587278300873321995371599167188204743346636357657576545390399332773556769273066427991228137309429955851181563288524701219568946715016025947851504912620574987115089147233447592921004857331300953900386545598971869147502260239042703669718390855776155762578269862119294959475240367862529670843813387579967554468187016673644937116795434127620922328334971333213830859531753291400205495146078529970491708498182276923018322173580584147737077957214782667325967580084906910408117479210973189075352251938094667347518928155723163890072123086610124360493093427469970581235101134759440205952971434623468214975824698203812960673630390839476272543909433084817082732523686558293073747507850391275815428633718674845159060683104025418930447871295181386746870904641869037634279332272614948703155846962567691559903010308316639087908118887327982116192949789573669956048719378322310444924884367530199447324699663324644331489514560501685624460486232886836425493525693094574911573262538050790440752723479194292507699616374892607852686035709114290094923136142830812856818962615306038695868272318090871596199330217222220124619130199859687763466031714434837763455597808887475823995585656502086722456323195910006276376128003563764378348089444769871067617747354111311116871902766965483602303698870341039174194642686323091139719925128533674808866822967036371917270358621856801375504840185067232285467081804562751265916815016242404767002403150866640053589773435749965353072319607045470662161789506844583277728589867817392867427940960101366122702739776497247347127719879301848215165703242927861984691918718276946189632319461001704588961483830964501121359643841918201953261480230064532698912928739014477782404140233114140286937987098479825958173027422672439277551764033913604622350458881768545243893586150869187235802740412228857952453642763649543638152136519272579653235924770608322669774274630225227749741610549215233934311546487767342270030855070558911300514936653892085715046373223404966018097872942899336155736920903132541026399831435182504632797148527966125091086234147342392697471865024239045158015031763261641892989140215014374131115734274333690728810897958147492721149759704633357185850641667440035297223703816309888645)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [34536322565478410046488,284130480582260752565324950,281388028970314138326192513947593323896617477959994528,1181543464516871992484638226082042718506162,23964494578791500622639173679780803752922433788726689077968462281653243100,23964494557399941377463495131766182601605394264081211171631477229856378104,213351479155282400882130539420792573187,309521022117447692461952269,51426333306900695209659732433517311497044498480783402015411470,14136084230335136327638531461394369494477824238317345916045926209239010593,14005837207231804174316332556654744151339650340,1608230007406482082923413714444622871462554479774363777430861999635015362465123839]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 2517361257466147032819632860833305936976825159777099200798792064014653589233041680829864842110938989477538563465247357591363620263832315342287741636533951124040453196631510355408867359998279024534000186068036104530583615622137653582701489388316667180903375943060691791823033286807720320302063031347994829388247615486745929176535950439687201924997468397184215290819462041316638004283714300241412585260943261008783508689546173902407747043166759479941500285889479549652804137639021964613208609838899229630472273319712425897681968807558136143274571278308805318757333720863182883837818602287124808551400857413549388581481738242491198876957512146554390524921913093845896956595183429024331892797852977629503763488982248272634664250990292986763823416824105596668081856863572005856134598302466888654178719704091119923212820991250696649830452769696740971620551180232609157452164262995722747223653775483875864850107063251723753940880507329638423200482946644922999625911948381923173810217000870929884495264382895368910262030899775643927443859738402278446038420003965813143939646782446701601585301711026049712596554050067126567711758023048281456448899824413880914998465858577445516791269746948194931291413884983124575032102761498171444217941739334003508949268130737273729397218075385579677344570374315647845386447240392633908184217638063810550708511945007704139228270307305763834170341945519562616950071221483588217234242115333865051331622931803261464550045667049118303795463375660169430358151591827530386298113710634089608717008382393239331562653495495301564769665263015939801804739778885238877576116602342170659156431971440336558296376045644950527292486049206309845311777160024481563223436462811049470815923802764452781003239070532753002876336695238150601643643143479990965136677238111773005008378753019068213638863938706580265760997648385630682230314639657707205184346281211114014096353258191458376009701303780319458536267712912752683553096455300319972188658150575390960805591987461582260644970868698947068643792593375307539504956785904550604921422478223156280279703824250728775805674383955694324624851548102376969499322192876059777995904280991780069065963065361809045414110611486512481133671166108175918901446840463761570282158206323182016753519437149219729301294107705721860709532733873132736816138386820425760141594993452682197105508666319285841245034413217141477612429106300354890487848038749619973925225131970791860020858874319376448237039394055435002642183784367717866698150117297288761160467134741737121551476759677870847214901381508006603070648672095464534905311218595254693549042870923666938950368987102511717714012985203482064962870278465907744378707429056180468871387693880547025780033411537437368626997421012110441147917375990663659948421025358819379511921719354102688076064472630327432034898985793704493123142469712)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28272842538330811016161998675771241915525454158222539519062734716757233167,696978713618273499355357021874203723976235,85080896432359708217188662077546974837,6277814192599699987127914411590542843603758337094482677368,696982703006042657753380574843540115312249,14317775380219136732754224898269296107404807819,1523396619519751336590044185375668559144364433382594698145366674656915,3496097423040248511840325226134,3496053900972332122110742384281,43590646724778525616552333101685928339494870016039254558396172,31878207810898504994587,16771488995222497312867021495400051543255076640,265995560090341356329389977,2535562346734827658153605877669,20771326739613053003722085771300776,170158708690548393374468855187337170891,20089079747776177419864202566986687657819899632662089591574500,261149819783372163344781285,1685195792837381537068492362648084707022372933188413054223858784161776,1339494962966751908276563427338598570971133,113091464846959401159026046859161064764065832081414956434798708767146826158079]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1752692631868879189315749119408840871279244035291636978344513130616015920883600613181585761532474644942492379915852429775824686540152067414104074323032852131743212776277221084738054678436385845594919957955964922915529986328758889794535772606403644224532820707620251167662752066495698864178893412491096060280909530182041879765669974431784977673944857054466340648942547494543912337350688616706519887636637496165086486475453049301241029667883596810132499732144155223799994215811814121677347149015095852558200538768024668529615992343430617834960304773220579709003951322306150514349184308072725690636348265167067177884707158164657528227083133973888124383531373907022390401209583689368494932448935005522983010094124032074593388191694752834485654576887569303168082925130711202878175378581318211690052761588812809080075597932758507613782188612401546218080467410719195420595899386118216395058898566695232871904826970556970622686482033512257223911921080295138119486900704467316753331404899856118629868781657070216686333713548088171804752555911915507658944005123443585255836095346334164263134982758860425114018041221006767354687120970430259260651701232130902875645179503258492070910047192263472785008821682090680622537955055395898138047388685071340830824265531771226519856917221678599751559591218033706820363412391316551048311572895087762336509303064816146616412708286004195324753985604780065882701600474964656766227833696314569146220340595353457574828749267290877673679681754575965332155796358939588085028197924265730783940587797035602466617178049177804139515756387408341688794070981673855488870378222163043210355525287867947217099698889084929790487990907299004587165755877569625243694834188932670337414819668910092861065080230952646549178115436533898606824278237822911040812866617093037726194159407696700332081743171282392790312259494666722070050826622874394592247026716289374042386203773096233295157473304230405985873476690468512025542984671265418977189916822959580526432886088535107452865891662050245201875847487592167084023994835470827444704894557887964121598679392015003871868761399358008751226719821991655542235187136692152365572037591403927004959616922531897691060299060568450798009306343945256733889615794203774627595976322367815717723042348546982065474942011919999985657730744804030781527515457038094607419009061250002454907423881664820818533057420578384877082697623740139484740352463602452221993221378514272724132961860122761365695057706438335492741404771181390548987480344747596290971203784807509740962505138813724591832841639664891553874389920461790521996823949692823171200106970706519653927085440790991625615325758290321849995309289470933955610599404723755563711288396582056606164060015570669516362541417837051271116314959873799552493755349429296710839465867103458035946229365860793017065625070988055007880108728219996492672388579235198035055293409)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [21371433004139414928435303583086809361163738653226593602423415552053900157697215058132,2452274253414392476611346931892746080113809680998900846886,1631242988206534116784848986271099730375014099757850980954390252376575]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1610763849934051688090553106663332905050676733484815462141857468009497818975470939883975102803876588955767729429835269231953668428307923909471878226673872820930064665235391638926291926300380257569112016232799407002004177527944105185980028906015519098486652308124766712913243856179578667248725949023019941187571531196269973968311444473130770699053517696731126600622839915074044202175279752889624325083750381009981662439668480196840646613119784501674260112704234585865357769059681907025471027441396998741898213531624460804559243546717105840182591220179082497318789115720145429637081886213079930570528504429056638695291174507713281489863352603349201869494404905930978903836694141016140078938307371528009530163227885904850825331398922361755155701330162149803173130031871444395879852537811049654788031684495657117344320735633422184048013563414956402310415960824422821486785281967779138803639119799379058134463071275287481910244146002226931936517142924119736308858930793300836125427152744629348700930715209618867097849950678693356841670866692465248800446633321081604151567746363926101152535941671705393579543634146139427794012246650701317327210296939586298793936254986822301634023174637947024342446234056029571435585236487331553025606840826411163683207310117199855840744671399014285831271981799994252857453194135135793735656311780863056674888990787879256166179826215967941441714448993525303548249832998479448442649547599594303001173142208949797057915895652750734217150736001679099965559854714217207314007570368608550412413897606292097869525494323694861458936754782816253817881379742998867566102670454531405327761999035635799150990193613529820572846635043873646256485003933742589659505371794611410019732942817742147235015329898349743116176314599841296868142833911962647495655143681579724809629907174249968948419969748558981328204766014514935826166632284130178717009832672176369282752100040719478026751189686396865108014555925162763548550782659104506176623797435114446019435549855461852106641864642551451542370680984720128626021311890165328613934187711521270525432901116931903927039924536997476352479746991172647681385374758827357654975990479101491678685661580713864503444412538854338765121286074238900527255704971088996549979913264186354114875081127407412864429884868325208127634702130369576693577600544541697847543231113349804312651127418734992109005306694758772169570587104530501236626146636972286114679646902980053577028939503789388846097502495241330786349615370334657285721844366711869289057829837459814523594539530518526615900758434672698051729089623664368998544695049180569343358601895485517349153047799781635887039174530389280937595028557394681702743087511520758613984568212183458753306675310771435614439730762655623549906979760085327778342258756646419212543447811298056151762691414047457507461671691418156945)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2967192755145331133019751533015249965809706026052591178242,170160981231625243708859417549986222606,236630168396481928782963299904695980741,2354194538798975589676412722155126292362210377179150308092,76332622374771798836263154071947976489558203510012532018533122,7847143508358608885126720865007700862782692890804692505388,281388028970303248625837046024304559457276131237057325,2305130733324724147408642632210917966106081446794056848176,2771033325914497359152541894159073813304714766677507724081,4340533249336021750506964183261416439311318076025930404658,4340551208268141272642023070140640856997063608125018493747,4634547903607418221813968170523951466833735593484208984887,4340362639480886290223904757908784471296735521084593558328,4634637701191375995298825160880092669923024496742021354300,4340308759761167561009164648776129610079639972170451538749,4634547903607418221813968657301781954473825768218239849278,386162716688900863547842437082519690036112117305856831,2972677039846904640,14168612792238378767172,5395012901552344360471805859858942148385096780108427055941,28927161102461859156806,401550519748562110497500994499328945025142969038245540626652353351,32469494366986883978056,31879504871771583697737,14759124775379198202701,14758908595999746708307,37966976568088406007698818422223317342342969759831918895059796,291289261668002377251474131296308119614588493749027118923506668373,36012007788691680154454,292930747850319059480990949854240811201295833876544267495300813655,37783183533699854127960,17710892081741086610265,2416695927988831702742238712666,454574852319145377717310299,178940503388830470720082780,2561484574323200956466932179161546057288198455934191828076524365566817,3451235228192005741592443930641914655185596583473531567270279528993637,265981981647278481251652459,297431761831604795537118061,309521317301383885305697134,253896560373899528607060847,215211523379097668630270834,2480604727492164263278372979290025423576133078726540068173796197159795,222465965307826231103476596,4313802114027744487411680616194243070692878492547411271534370846036853,4313802114027818071145808721820140260318696500291263463257144547234678,2535603467923406563660082729847,1257898213499540007081870250872,3763488853161210035821708497785,2535598632217677814875058525050,2535598628087192530390775518075,3644646609242095470455102657404,1267801729533547841065360970621,3525783811222792113375952393086,28884102429907475285752259675837312,25070326067007295435862680506356609,23123214749892437849155330336510850,28559227342262408222015726809797507,318447792873869867814945444755658889522099564296514370403353384614643869307780,35049202246809978369700637818114949,113090691810923703699798465635248838935332882858189718769256131844330806727558,26043852017422370636793523790074759,10385831803402543199727897004528520,10385792185695836846416494389253001,80427462354880965071798862055761138570,249905249039367588420074943899864191883,80427462394501091991190860925938226060,249922448552422044208484159472370602893,2047282288028295515052686263865405689582478,15879306736797751089067906475286580788673008527,11419310151569972006240404144317350303599645584,8385886066379031834405316965822379625117537169,421281308524912314245851872751867506110033000525018028643421672370,295005646213179890418635709,3763488851832684163550657041343,111947928512,873017064444865,3891376191272145858,33950195415799968965954680093227773326923918086390830411699140,32765308862096431928262,287996243194189766246329574031453920221270036163983319765426000841,309499768820074642527802315,303472260372298475667936205,285339111073832814094209999,2535567181847251802775951823825,1822363807399419794434277528531,222464193483615634893591509,1198462580962231474401328518103,22798696191397717548096695399404505,115805894374732738091255291201498561925402675191325553615050494761718155203547,9168718846787098684572162750731229,252565327623699668998584000356195161055,9817855000187427831535869195473889,10385792185696870026214208710005731,10385792160306032874743317551567845,61151384498883296907039192653349934055,2069039090078490595482028491952398464209896,696981374102783336584288512222968354362345,1203382021391119100291639982768276772770799,2535598632218290407786259174384,27166972295090735873945347343050869421666804041465617499418345501720990719]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 26872174205779526926078954488871243143498263062049979005611773055094855604512178908837573075606015313081493794229796867214849186178487836841073808219880971886971460444581255810898548066415926846271122038636266284082747747358790111680106108959058628454383621462873926660306315675262829359745439314208551719844723821478025149939086016615097509880664400110970405141797749220050404900108283165124412623690161803758073844505207435079946564843014160364199794441530552587405699050449374379860156325405611225206443839508612615008013639547513497551575346000219720015663635810204591113277091413995319210519807379203625156643123121546743573432200328444274598775389281012168220534492625430146361648330915732283998610810909867856144380522277090931441473685151276382819926200545743779196865446862894458786537235689290320225962762813956575032652537301885164338326799542804704996299920969626158272001814475465303474792773745222570564706948272511082417082541803678255784221453859005287608273994198341228590332117930681762314881440642905237462145711088348223164903298545642231166598103147983110691721576807752989964304512841969103084373790841374354216624749840920376763927329523080779650849091631603198667205504989769975154593797860669005062978758216625886709372682741193317632987744933700762919345014523722619742048093963537521606413704992986561424127146065891524017761521920646440546813092238008804336944909014686747833530947436925891175905618190656840816162391132509393197286763678541953980402189026815650133467298945923661443723036205083187807606187875827472792569492487222847010496491579891244475333220761326656400109552395394110750718039731813393749255979840412077035731887388900711601784946825330791110765221001684923231528048526093267527976076990032531193660714876837825033651558387260888840351676066931740271616511651704162658122958295845947918521861683589624950418412291441610662110536566668861838572437970859032221920527847914801546688615527647555441939368422599989777273878495867624843996326983960134732928143579156861202796881548232860772219823869009139139882402175682133813867573341711307578570057261522340946631197718915590027573688241334373454237240124346287392639436410218342292170483327932634590633175988637264434744615874615236303446815774940875385517590272046545508360483100041795890782033137222162260154714133199714659388090884023664180764062512189213603321331309035889376035915900906996748481370113489339311008782178747114339600408842809381215644179593984518296249582051939303732924050482878727489559917705530666689300105320529595818931605837895728753308348827347794003007199284792057984653127103686898081132708025985478648853819214320841439070585252849741376943990030533551211314099368321848441836530595250580715456058213000265580437225287551895370990559404701708017946372664428609063025404278262257884372197050183318943448634376609968102643875117360408262867030945488060141296541479844062129230453739148243757843794005447454466037826246962498960080336005918450906949566027101630656692903267993555956149318431746445699857292649393720149091600759849041450534874974712663909195466754033042373448392041288031154153639559067566041883790688266528366644204752879236176543912540775288013529945040)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295005056259649692946289702,2436544082131896858645331498068,10973219020360998240373470658198802275475706966,28558900509164714133658722028541103,1339513579948089040129841248959328083924149,2416686261895964027211686237425,281388028970303237991688452251386323827085505137366269,309521317301386068491064574,3289320851876886726322297280782126083619417446598928072819353292264703,189991804440302358024688162500527100355617112553946716720693456649646778087627557970269445,265991426019929860462761223,2535528504484715058118114891016,130084529629554368532616076479283733368514079249676,162183341349698050092445177477407364367,295005647204031172940551462,2535528504485291532071268734381,2535528504485832034396907984339,170161143659307871615044882826491811289,20771604154251276929176833787712998,184315795981636920122353360921947838955674057681831308680558171638,236615970838519643366243419429390407161,2535528496811734298159970932219,5296870342367503477500124482688667365321371735158460175871]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1291080047751337541482332710242064253190120985934182602579156276736909585997685472294628253830796253732953165791556375298459398379497325771287015996788955705346321531759756142857964552674415579373052243963056438098818704525637592808532319035927066217288338485322938700157277738334505076334945444594603885913489942589050404108600211867420531517508512512288616156958605787713593398122117832268601167069484317967672477116597700404376028980840785233815811495662454691609630483751781046733820259809086317707843145563234932547515215231735193684624435572999090101936124060634372133660950609812844284494742340225521248013902359165049343730925758160945531053714619941670817241119283762882793468519985281245486993493566221352683494242734868692952416943795752774929427825840507011344616048766203342273494400818429264726628849102364152734186195462605652875774253321565722203334145942550407272054195990314221513527635905528625285923988999809757906191380317494653338394557608369362775078775319443891832913353270778970876353880400407652010630586662381766097035340715340014907190733177205246336190732643257508778146239901231285078877764883972587341771502604811921663896219193373251034465355156846505569849190789897924877960319967903911230938891643678869202576192278651779368311242767386627136449311359129123668438225646549311585106276025315495932445608376353752700000658790303493669654839710950363553508341449743777031109978926360795437518774539249939812318438419745119754506104925917258607536329503460467248703163408429834072560418647584603197095980225120170361277229842162628091726795642890154775064367194655036103554036352976369710959598671955510552768492092532011305237267376749464008145180496334892588810220406274946290641571648047250359851658622919650623919565010005412345750546120063439807315682790881639500939422314043538640978372428341612917515019675443259545379383201515745481428627053198941937383677351370172102905717461225479891447659295236745378781868756106183606279041993915895781719723023334304095374568564098307983701364994367796017014343786108343332112713388547690910541072566471438456564242745820485995344987257049062365613200460194554396700883613607706854168336042796715341300320632025702616794776221422267673717441386767299122513065199874857304916181052181716446061300157537254440610883896699271314912898442273313034828067833643635270435954074571512385961188940103977092500568377826848436998270443835965872356324460679789051140795945593374843113171703738887347916391247042056259339751579938935416242077803685071411029811602720426450413905944882395655806818130686343836851941488250910727936113425332035898374725643519436517937238111004939173320444425407190243794426841330866404786168102908619111086285471947758699006823893052127072869367237898768027351278483559017628692094851884165254914577773490965389056506556821995781248989784677732553286533116717551828179489744)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1897333012185514001316630840936320469078100075255131064739409290657963865532421657,114901268664078004458146734918352432789753958592292648153654760394895862683203,282920816586862700989273668,2139407028233919880201621886583,294999743326995349807453817,2476167837747515523350016710292,22499486814164663100873211672235633678463366976979161961354914,3289357052173237388061793722606017636791649889182670617108410865440442,151133585647605209122002662,3451080531076321542960804233533262822626473949677563554555624608126698,33832327020620519832999479015528173,170156599924071607507735866280990693106,25111153454943983966176639809128973386712953239091479320876881,6277832110603618429619912701552257204857858284019618994043,2416744296533159259623604246411,33945450215193973839760,51424763929684949728176269071215511003014027262284711998937052,3464557211793402793525320202746163680408264774818746479181322344617983]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1220552941821365087399367572130968468426141475486563787967402253522117571289931110992442289902572684790589690954512380128068328210314412353851719841608957886193105004316019058468249596233387220157366840856354595220287302542014720108198784189894202329493741189403430608006840917283861502564497905698466870822169873956802403446174419334007584142072909208685952755909522573632849309879408689055496812223540082898657781509119040325592087431128436945384752886718065279971644478411299888301074822018854474508884091427799660271380655051084008171959555969316972568931535419127694241515319716652425859117082999475458996934889955559985337595324096891666592161012005198312079782558290573055948411520678972758600436216350737571933392861262198903714128376502821661358321035785579123877781473123722264252004098970911314016968111030731385266189421950288522228248626130524900505297047569889739743620261656165992943947065951608944278097540248792036455481450990463036811813915910530348098209535988209368244769389936552570383571739560062611507753181304380184976449532310679085263972299947594316685543204400031882502313565964656442401801918001343031740960025233611602155656725833240797794724980118743082694383926119904760930485120457341885272576394805485766750675548920597970804612794057383758047698418551895713924237052744727432943999751072391337390211169112992023540279676676364326689326986125452636647335021577630893306919569104413096059500111283466782662567436066630983709184585469660383743498141052045443969804919713406346703561583071270080914917023187354819058107168445106073902480412082318637265001494215676522739888037321706729271974108008165458760738723354081583312388707125531069035849561401106031994874492079880899587013390387030385666493516032305577861262157562014615118295991609447038880422688030039865436402647494764624963166034856670882557695294807920355803541359225870510319674412912166351131969814358720830087661127596857717737025150535733614285331277381735016704234209287848424136284237018618906248377040861953913984801974215511384057240961289801378746098697535988092854063602820856682736802707680030458460967433633456656308401735275057998731911551291630098236358373124398019942252131619490265915640830581494512955628756721751978731876874174737763976360360583130316949945890660766845984608160579594085667428791990105060880638443870584838342439621210438412440710707350973457557488697690140449329492290825482943314844150928535535755865441950083739576623373703902032838350822559120270041573507130098119947071007896821178230366964273983882509714718615788830018599976842607424754611964055620047313779243115461157751537001667142596032202861297645106242696006954419691023899395775683200606248641998058489069583124125641915093533605023211021960772856264977400110865170418441541227423280257812113253960616069498157237831200619361702849030165846848916193745080952002497045)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2746513397260910833482116298307722303531461235341269293074,3451182553563637608265724718551901972463032237513391497983162662934549,11419005193429330775487575423017519626891221103,421268050305196143663218391154470619373103860129080013123676690596,250569619281835963202543885219523254497,295010370146974807775402210,3451228637936110194240990207454987381478242591496376322653491864688869,49618552503081048469677816917640476436567895162607612167608573,51424322547023206507651717371405649658084790746019842219989372,19285561661843400996812475524582397607640730870363985513961963,273241439523078646429669872,2654280067161604426718857288178,15603008222574383461166170360485996754916849289164449066870866505303169126346092861947,8143959893625707928467237773239541780624973118522556798974551904172568077179679709561471228860927]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 856209938519190243386719797350600823677721708166457154580425831014485926609171127690270602516653098398792674683207633809580730020436231831971010135192472716799951150657954381772368177604181175414707441999091700858428723774752451464984979878458610576584994983272629442552382678010494806108858699361620193909828871590933907083359342533185230615267968509327854320285887545877834069648448381204197651631443380202256232623586598094033207969453458657587188970909014031348143493047999373293502611200482281059285092429155791196985049566429271697995809391439299967771555849284303531683419493315599599286161425935630817434188348143568845540324256940312950996108094027564174385378909292151049494471246836096037385133492463587796012450464867626280503993648799943942833454778317673768654766065494328665791265124041109836416723522814311165440169893929745227824337767973559858341168137797924103405395581453454101454023356075371588891449085595439167234897026165153862759635127084420160655358464109278582222083576301284950601215290138211545800421357013694207058841161276820751614131390053382116137006754544753212235650804189359403608309186446055912101233204154428193374790158698011189473208307641414373451923105713322439036143259122530087499334758952257148704926915885661290699579688788188707331798358544501850718733541743888397078873122165607673248817375880368796762212711715450457231971569911263649907803469368101917311742862668011782768639807962723128545851740850432805285980014635492248586185901350042339513587361319676357830321073197574770539072813221319124191132966349616052546186814252055744827979127331854714871760464399234796531488099363906550622104999904692477751790978726770630231084208981460637579792885853486024612281807068915924208729016236236882739417462658949642405848496232522037842889401688097524029500776945858841364571393608174506856915238924313094338334789091381697368132557250664529018654597664395533458949312188817733424359325075135593163018264654995809462403973696852964944331809013997958099862517489035407333902041187872642714005028099040746506037061305710298383483962957659052143650774671570472226942776562514938834756729793442264315041701313267658220092763100694251251338586835207269841018370300605892266001854787222434133858678941036541844123770239567835889192443105785861953356693889077920666712404875349779245675876357451203434364564407261327599006421719713162126966999350555705004314522070786253129042986220824335657333467353807357391084849993783919190383707811720034029835209263741109170813187677425172306567312222792476862551039440436185145000478471401865642534092989647169046012677916649444426248464180330784657866428136177127428456526438865239785931660644069678487982584954090881739032917405526480748826536922926609667813325767593802782271184282912889058003270287258777045515202373375791376981873)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2305130735517690308930416488446377374294944970471490345593,1941288267277288304177781955256,2305130735517690298034734606997421964102438497353505856365,205712376957264711296532005738694932564448284049542467722477198275,696975387951878086046796524675807601908678,7771616840095260270982625520243531989230058880379221702872396385937139341265763195903]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 297222903691244953721729446424445080185024215492946757742333592289160029016553281932048979327985809222730189192200374682341853929536952824445082679207194641256251752493608406858962892532595293608712506501322461320657824710767412775485436063334531360890842727666704621518482671003534309997582976590876339730318721500279856487047114089243888924333431207236588071960680874882517616683519530190048590123533888317037801789673260091353074683086911252548092650301087170936951103588613686908144469990163348744132611002882827241140388792824628125477896012703495387584174817689110871302377565248821432055463989845855336673725484085398943349995617197387986185131769446816509823424372216819097310741686250153143877968147052621795210161965415777528226101181127700866734914452345173610773437899216536307081976737808048102484153620893508835386964235795553021138860934902292129280701520522624085350520540331521894614417476407750346660575872223258234157760794620158590759278261699173601142573279220210837395625698008034471580440131039772733281625640090149109876761222186055064295879588948145213049203238493860284407240514943761262558985335515118855755978357594056498136611641022809663577093649591793996223791908720627544956056336417893545189753495519228111035012082557065942810000680593093081035422457067093203316358511080390756147079711849866563180244015273948842748304065076464836986767390268737008855910005131235984867987239216758581707208446086835967859715215211641592039742074046184994325432536517773709932342167241002403659179277160635792897397035435883357548964581067324067466476920643498893213012466377633571288614422283409648142498776554925669512536425665638848938910961946051720702217895417167977502639133897548610823080274079936986231494037124452521062349285311140443544278885537583786631140036987319708587959388914001264438439924086577972914320142135921165131154628548350086364117652516914068546528262296139911287257931543878065967153746874622435756660733849341646989186087121597739475398137818932995633483450040147308962277110177014769152066424331185506489494201821899448417160855969756063036732169184766587905220426905925026632326480113790128618556859161522881876872075066176840344227847163866695092775057640030419441629028182434494872833664506518953677004734535187237982353807558073785003418860688652024789660657197826716838323369819416972070475273177143179172322337291414306176525655583195232068021716166986731777030195330537116923301878566713688816898396395520257519033224388954298579691015558629485551837556795745785465959893735961446734599520026616518210218857256249316844510369362981711716292742925900833055223151627471506263983108033288950625433668226376917320227025024269100474005133594345328579859216857819930614713946988327781926928033097405419701751890833046128811175842788579751548277754437871283475598733277187396)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [525619979148336,12668108303944599452461950083371580066676497513,281388029237999303958425654368246486680728388254194846,309380168355714548346787413389246237477751428198220401900551036064,2372738611544852553321095231456944808272429276156725709636821017844899,10304702164987346168193954175966372,288967807390610255246843097,1712162325740973827867177470953048513213438780535811940394344854478084,21614711260907259153976757555735105824687276314239515961003867244532897133497199779101,2060145016977928413664420322590,212782898895321977332227362,3763491271455138766296455208240,10571250204810975675878742802990241647868665142,1608236341111767146703310694568284964415164953269083764513376146774025346696240454,1363683448642555341968728774229936103029058745655250893262041729349312816896695624,1725591281402525862030396184052828141533603262917615351864615059479920,309521906732505307332435314,1698674119460999819185952093064570715036347329933259122004734146403707,28640030157249989430477396732697983,19797493857451737310724619433336192,25842888444302404301767296443676677287710908752992241226208039008030842247,1725643939155494386216872037955796653828046484763519790488846413749694,12749971202420740326903285866283585231205143649783807277614897515568537654335254334121871952469457,28271170787948883196635611740055013382291384121009033047540373960895127003,1393371454330131324143277582525607593471564671259343772620499083840958141460274660,127329562779356212596069797310483735468299567750011727875636333776098538605072334320721405,32129763325793059930999579957943807]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1053146385479277797105576508527454942820792278754894550933840967176963368567451497354802299560693314270869001617819749537044127827110897803086409786962272801923726654431916934364352388175410245774023799575535120719623188919472365282440117242137401456651243829691789488939288906378642561851916527035909576507046634755173826928344699023724197331074572714854458568415075053090381634220123669357263160325431580892801823069462617948335881675410849035629532910143183863407909463245909240810332308300332070728547465120748291917952165439124585972196597327096501776678851791398680126369592147684244995811485682145994272894749018505279746274408990403039086989558388429894540233605018477164149217881352848554676049632570339353754232266297580342657971273917484501211007223175459434864837797798669589119387605297364202175353771655400877375077646149346011109129203669633876639368435039754086042550244517739281852345205633976275191410126611094985751184957965123220294823529721860159545878706708171698725316225299020784960470145745360654815060295067105072779878314075326127565806932065079158440662016843533560653658217517063496145698398713298851001634307294633400303562102193400522971702648009923685973837789646150736377723845417125316087061647314469791114216827761908352641495531416215706492470661413878934855676712433842412399601928744784382484388089641106465342013900872169822915142614423292383701996572230936892292534500305192886682022769608963662967671563399144999838324319216468296926929525955939562043194232195946861145206977987526884708121772797717920162249466393109300318049124550720765783141069829612035999431535635736373047480134530629241042546587597359447337037285321206225793676912402862883125488818690704584942648806669333086685026973781955443466229935335237304036810062207705626994302254905807795994575279545654298547978268354571599192696332062072338252177108155776712133908002876286686605737144110246939684845599321266297199914270244727234492956765979025662254258549344778374235871867287701696709174848090494586924936066024476962328553206955055291051859568988565960155323058446323444714920182282991669906982203902270940379131652360179683414533761193165063866541944022581077987853255128752878636906903535197845107986141371667871110805572469888133537901548461162346056691194695989498953439419963172514176226915498709688784428470876821592526086823091934278213652767859730437382500352359282837092979524733862464334611892624631015549567407524708017166677669011645493312207792096326893455473002308340455159426042216105978875452264697738417190768318817579893790929604734062113183169135435475562656547978737360443777074634414360783698381034049704223835583355036282746415571108291178768646465223737455473055019219921863823695966856215995875337753253233045508323805642245914755189829474030917763509599060718929524192499105000725054355336620710817946595662048410866866149)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [149924512236096168924962413,210643466968081770267382324905405416279207192654418857942055018126,23123214749892438353622262155468439,210649694049186653443615584049953720644727679782202985498340908714,309521022099574049157308167,210643868898776214603866744437368983930293536796350522874312941393,210648890580164523948477813068907550063426418680706094101923258201,421274879988067623960804967653079213218493816409423876554276102095,418684949142288826105759696601404426036832782692118390041198361027562114287126754634531933713110607256218557357383679]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1145195546836099679845768817438592894478552023069195157900643231007462128313207194942523815710783102891535196946849014275404776175283322048410036678225052036370779743487195178858825162149922192925554527931073930514740648954583926203459338450732897655028936591829137356649144202645805479040249607006938779166173345425724111516973676557802895160166325551318483124128678946801775152630213453916787195391080532735235622062591064860104170755309986064800067782590980045566734165053628856289612622225716212322969528430831771432229384921893745609835270522590051939624347089762746191995495314009889483350596550299350976877420215992879157813388803667648325074144354419735194433648216106677946580607279097312841823663667250435981771871680388540892436166293397604318078445497321778085517228578498834102826070734528183127633137999602071401609909876737898396164575134704264224491997740549107100543834372992987696856707086114782691941243767548100152467513856392447624801322197800392390674331421200005349763790498060170878513357777393389362449315894885797777340966637549425577392146478922202036627384320212600913375706344684059737440667870421211279229191613339742659329516484660964337889259501625582563351563717869234032219741492705147341254086943577269976950504448076032216040993513420286809511424035910850879685031268489873042208366953954388651130079286992525468004350646396917377195724336749922439520428354985825098257796866511891739716224158411767921717274707635563276047751606824688267487732459222030296058559507970253855670153299480037681380259650803243119018410479411023021740544442848376826560532620822067986949508212103190612211985990939581730939134758924360793128172226828874664387426900025477251326346030002216627366437950572693010516841212230831238400294139781001634839036486307253252881501347071330098090135710461839528265891820103390397027837792058846474849290047003914444448701500608558054519461483621023032042100565980992637182939210780576233300688509051732264008357602928257743491949979949524160812475388950927617327059877635197753109609928842941536068945329947765654600192686362103926722888097229129501616633686835053153609508442435163298052124905774534566483529007924350977523361470392790506601287024108569567094097844811754579893346683319154685221011607265658221962645336924718629551056746294992769487790950781441885229926192360126802636390376201956863650297883627635244902609425259181351254847030734934561678667121835182407711213443198720365788479640835013365687823911655095050032493515940552437953535779115238009165439250134401757184732625680672832693150452829503695681591955918715809497367169848874080809541215797504583603313875186998699654767491937970917739503833864143437002247954819680326992298542716484884751518744283078253292216849399411810595337243752205741026631294215354357)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [268400128506448524370337964,3138832255722310685163197154032901631675975746568696520956,205707355226812596477535674030653796555856867738855601023611986224,26946156858497264666875476816766193256786399246979870330622432867340411187,231598094066981694020384567853189602254439285601910393376229578506797674815813,212289574323352953019895392013089223983260223294411232482538185054,2305130733324724185524920025341273079559326906851667370395,37658300749108603056002396877797692513129374708902806077385167660065645020,307599683072140130279906616776019713654622041075243122084633930373415766745580,559522975822507974100159328433941140901595751688101692879669977589,1698682347385717119660499441554776989174449672416358376613828045726205,3451162801482932087822005325639361414806029826115726034656880958267903]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 9495382631958374030203410614149931657520770603711783060662273964691003803729739430649946597097813056970773388576733112997274922460075135749056405116136060558965268346977124517111564518352860855071410624225256730924044287255803384813375331962722793410975453308756693420943583834644592976821702290020418817930440041375516529994444374495370903590552066801757044845715868942765973071234693490765332225475825005142868555836159080652835448352650933927304476255462933662363360834081842622633252217772296353108828893590631517158816028378460448486768704691390823957280804749634459588439083545984143554970886943912952380308282456424813064540659872055916557093712638665136288188346596202637896037315953517325502766529172227426214480377492712007027863093088100494106580239170952424798080236349091531133437205499378725641046278328471529919139692942440767202244278809657483152455834507359336208349440680632458695300218662718415358558867352016699384984714995720567582285566046619315300313118531242655276703031411510960438048902986058235914848821816932108287430095288191962690634854156780472482623006020607739389464464298221582284089359172373447940119677219349381387773021487325460380446645227865705127255030078000747371522452401820060352042009248835164519011408472921847696753564339049465010034121345253494162208928588104277568723995480301427520319403642864913179694629778026906824906517319275101059681017851199284607609143737077339527323097040119773738160937079571517303848158013508162743887525836261519190655572415763428032337959334756809647897370361695385823589788614013376498302025968497161828607437841246209343953677931208281403574694570074057847720561912412407831931228522766812869045964585814935715113227608697432088646555078494486442020838843506596787061184796537687566767563560015025428562357424044059259649785775634236197677276227053642517325309916398263145722499032165491621291878171242068943807786772057029701022008190122605403673264851318557079207024444089909564737567371942549158653811297798382721852914511389391014364770834146858756408552880744190215906727310691951465729602247867953449342126599152770905702616744195161575452881083586509332758901580061452899818472542969972405579047861243095537400179865469697392251309696328103268121305176479135369954359649689981389302801108940639402034370929764778760065066791745531381900714926935394119794094938795923907519940111711386716854019160767583078460713164909389087301682165991391744309127895104710371777636961780440274756726588557632854302880807452979431194410907799246833090224696923439213852844995742562249088635695020880188167395625370701879364131326365048978770577007542900536124383879769832275056034929646244086120775173592135759690119630818364348657026127939901517677581027362820223882471904988575716163363114301336142715101565210767397847327989594417333610697723680)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [281388028970303245302442429068423624798024336679265108,362206146868326554323375510813934378192255592039605082,20771465466279922465205423906448220,3065272469760748030855019922187072369308975127701307417577,2354194538798975600576746901589328908109880175008116007920,3089792398414602252588753474621477316246874953656245052407,2305130733324813421172821372243931714916379813747439592446,20771465471116806479558175766832127]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 41514086110305930823129825519030117339306229877033803501610651888337071886492904697102181019997223484463408517120061697450690465950620848915019455052407690764347711058899081812153118545308373468017816294596003594618257344244993133871548222900048474875215307570132825677541581135397677456412430032450691832430944792053034140964941035188904412534122311586714886121722386953876875364700437169184137389717584731734551825134277990352050419207315133250505094987205317446128014431275015910764472607625576161289103790416156084526844681051760525754712892135970853341390488739136528182382967635561022553926581866141011761751200674883903470376434402629223532248795112419471874125602595650917223730267679659673004183080205622714276937504060616455196515082050728248387594649471086569816542673657023952842191499321797555416167258023532450205121829860041472844765170278831674528421239362198170844214619692917082964219381393338163224398911208735242101957975332385383010653916304127322104280507370529058612935935958182081474365040620812202342987835679774128729406495553771903894931101987618374858317473585505449885323796708570572873928843889272616757831823649211475211426984315117531340656379915437648157380526127156147958874462920438550977830600351127982276544594507289705761247044313195890066813379069200299309233671380002359697109602552502854334566296552776299324399831403320651170793620084721364119690948830940879986716326032095869888699799174882524091794896199861166792759398288994604314795322228188791793060529189408564132077696449144996887827313510539673568720590885471071029972561055262421989471870430973622065247651588507911479566152816667857556853582556907220471783539653491331327768428639215726443657732157030375852445502560185711376504419823968334265855990339256157776215753283104115510172668281070438640294790779617439348964709036082694103569260300017306376698451869134050677114217084382763278177501330401494599319040707495691357619574412145878110794680638002965899784183431478591392571932566248135020930488533411260947770050172945843878244870476562555738167733208368972313008938656206324774610338674960081651223576325773331370868168760144223758672196778521531223628702112345123152646838964392019906395877952503852219357280081036038613693326729850586819248136854772069575502631215733256125791299462551219964630867818989197235182209251457855358648608064682000390596216016546681156100722395044098496298497051149696341811727818267457239926839805603069436213319546586496419057256268898367698096429510611596911072454576738020913288967181228669884180466620175600448651946842577108396886820942468247701181138012092370834366735054327975563566566486249542027156097980619165452670256808446117678447928277628644631058738236302745192060556828445074762740528227792848827998846067015399118937432633467788440041678708425)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [34349124630163969156779788177715657358260429808691,3089798387648668955453081705790120633896145287852129936494,227305209928726561501766988,287377263036984326242278674510416126478241463063963109,28271238192753672026587831942204241448159119690563148007922110196007200245,2139382853850444941245515851254,93544490871270070876645917866388238436834776933880,51426529610013805808134936344781371231417233749389643654981113,19797810726572052155937988513785343]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1091618970819768296609378484722721694911884526977432699699656758403342090421866757357944312901247381008354326044722197362403983815729263388491138712020181756607034770472696387889451891125501238988872176195065703973956682336437090496782915715155010817135371326741325507773787183628407736293331295865755683098049032069969785490932621495999503748947246561279126185331451575777905460666665623719988612574137361888625369951372510407296084630409769247405003683040808573730241880411350175843568551699693717906893650459251180420432617600110452485571162779451272455120519716854964088075124610913021655542924145089664313927534137590815694128477365797696786036481476592926023472522926345939691416211793133304240532044068108892066051499456716954431278515805222884989451514958512079471866428375450936977499145278565049370881596100232449935619128083819263119545556154929683871548378628759412165335273947534069258840906955322516637251559088943316529916276006107237931890736505303539077851362450905225827664373115884370315980524094233395106299341322494754455604081761157274356365269944766030820815173522588455511009430133637850774095638334914236589054569366422789076155698698182564031375899025782988808714916313824817282073647155896012431435096031938659473656656737520959824561645231122740037017236836469397460090358173099919158164242876265374123645803953383128204722370561755578662118950662496686441065495356904066469656417706251664667020608854400715668492350612456293347317243206122814624628806783269345018181249456820626659543529182448589930580080200733705026503010403298149098929786512152277879673555108339634801195574604814421944651629907748803614356619752210693645127800137030867832226029046994300436171740935710556975427931446728526260654880560167698032884592330616488719965484577251427235620401149255487871770159172706720161580873257749158224053592424182092986937920368895403358247010176653223633899742128195265210634942775123249535772639915735833621594890219403857582094025017813898058856616884632740793050696014697454220627827784520800540448293336052042448975109810411324914641921235465968544579437446146522346014491330191006928592799156923105103845808340273404362709097844195763718745153208381779190075668504254491760923080734400860841235756722825413977514187729768476990572956191010022828764691578268849417196575225805623590461941176827102525701555332929094793530401055440556362023879457766066214357761062530802428282113924792148456478913294193365657124969005017249652257593351382403860523854735860124949795589713332892141077673376329638528344687900381318367739336330277433115742586103860510728428889948343317489837371412849775723186259241441246217963976397925500541365931866688792913728290196987167529055971565617757629509631429894571167288229698874486735869232982314325718643881513014398588517453177448472362119536365184)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [295005056475738919154771725,374178768281341312360231924095101607581646608656394158,3089873216532500265006081914072968803992462695531406321645,2305151688336181588587066805169027411140532482419768584177,36012007784290412423155,51426529364548026964455932254433049956719452274521807649925113,4511948260338414798312263005412010038499141073714003732477,25475964284228520633019924816422911]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 9078697830807825171398934720195865923494733170538702907635453834782329445994326918923881857963486331768532027825209644135548904460711654332271209684064530028457651535212040513548375737011368495590118662814339278728484743822177907294199036338650294702071088907648671725977742818289227556556787684246591579088389375205692813934667519848239091450825003472445799810828982143006181619777267649279529236340406403485588645569828984798205867865360110842947550410307261376839063548985204161490746472445128318236153326513585768212106947320194395422788752734643769687935466163130042637726507465601924065802978298822855845450677898204561569730804924049621018001579133939684754211485057627727435761604432908036642384746039725583686034912360532986412907840699390377302957368980247251220244182415297742943339334971092808218190353076749614262890457344372736680034887565827882113219823432044156232147392638404704533975459540236153802441976389210032817189299308886729946567357398669310794096738878914672862464918362410405330047126298008867792389200477964482073781668651694536689974612987160372211376831679114742569650706005574100123030595520380343464741394770184349562685164980263105557459349204490144265702730595924040272596718353191831441378464178450506904511063160720594081233239844776669079215086400526827908514885360731567370126076137124399827929927229684687840825900023844978109102084648116299637861220672926442866803517019605128916459172579990321665817518219761571740801127556967228432227993366432725118253045087702903977527790090727367973057113014389036744410479198034303637178532654987275248844866236657138137152972812069066037648453032886367473707845507729561377254306710231076830754996957534021244907516244710497389110170361177716878822642078142774511437821316013924689972176762057812559258182890640649873556178453547576837514309019474907867183401725493165990479501730921436085806131509994957647293634722853240811263562488537525735856162535428671493868336710523192855756047151170683127435056805321858963538860909274253846525548898095888085177348373417412957382062573661044148241496795467645241965544891850455950658589190523019764639578966117287014600389626074197658852233367079429655632955420299947845843985935907941075905194167225785937535973030428912156472554108175605028508323882720973329119571167416548371974078429030840727910123534872630921644076244382164230184159500162852365498950143138374530734085128474667954847183015560371668718918211446721964148976833832326094501545111714092491557015130077744140340467918169316591189928975545914519006406283513120621326666502497905027683704225009552293092931473503461430603086143236514289425959191437923471729451444340470001004147162395999076631379985769466881901182333077652324503816625707698245159171983587421908364571401140212443882171648024059783686763687109455175399363888904)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [34349124630165300088606919733154549727877654538611,1685195792234779776460605432780187924202421310883412823802316551514492,2297877871588480788506247719295,261158969836807070031833474,162180744805114668380779995450946644383,2436534405707068896059181263265,12667324224241945682103595378206967505166166434,2416724952244666249195367852455,2198845085706867772596064840108,253896265442083553451731389,4512029078456045158239039775649042629984941563789499853303,27156273680172707113465,649549791888354870672008328260895061793423095029197306,649549791888354870672008328260895061793423095029197307,2139382852078620761446905833980,18012849757239228721785319260187133,43391839149242309653416308379098703119690241157587627810122239]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 67800798289966251527732416594114174455040521512534041419825521921716641545293893536911860715586723827264388132340505034680019250697252671458761874900138946240021655630468374257166694848573643687771768429215829916234995276034443574348706225452436135149585368500618021825983193134996966551777092188328665464768604764456210873552110102226940955141416205136213697656577517486084798826242015703799131673460923700747117574458183788041213650976537456284685192807983369502552217227523951839609930391420811994555322499406303125006097940703029493985013171966947145282527235752944004497707763942096530534314773318926629604860354637106060454913046995219770141723303382433917578640838001164224593935833823169490466770988663216334669999168525318608890047006695395155831912555524403043203325155676525891893208667660155007585129060357932045810301843213037133356370180207705934659756961926489364217421887988504329600923743399222691981368160911865241371191334610799452317927644700672802039478401253363308269019998754700694730648445195586467744467650730784990207863998693407345737793827482870214926657819055501794051529436134425481059202288756178293485447280155548484318290316130175136201288268669645231754957772803413572962667787427574771555043765268388917062526647086702320589122189387684064706398848200465439898289495359848747618213847263257926868921067308626120206181764817230130699646733847395057159762235145175733171791102724507900916290169417509801173923601853755993373016449217237301353178311890820374979827131098665004745754874733192398177666896685041617077869403235459385772555345827948406913143351056776365674069050027465301184856412202597353454214644225765527921583116534102522947346386139160709317195486260898993460256817006195027861471146458940636448686221370053304322930941112679403914753901446668372041878395856515070757273230232170772929714053843598199219291687474515583977994518236168535522432309070225670269168294575811784111173487632602982295933378987953469796025266317654922588999065576946751769579830377616397076183991643754249521766192988663708578932740695669605908820441534211007307474060939458743884809308377360918220637702512942213447864281279643522272703175394654028198861482393878403827545567933773755127728734495352481337205764070181972584985961865763468166397356368687710836172853791843168736831408578953968884811834102642517049655402637305280104876982561166007686864891548642348090414213805821236521833827739376369886362053524311631497153389846895924155085334041998214209280187515771293598051608096129773837589873322490697193592462608978227254285281433698061555655676346536706369264602436860477597174667346896415110387843749178890022928421328735700007292503109299303773752590146123806044353135826021621645290588623823651740705348151238477351538334322455668801933984459479791245860041985276437608891062520155585731519116685354229352729)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [14136488680551811274216587872833587513294199654167342166123496503739836959,696962762476675882247957647502127163009688,4511948260338147102255600052884003443379797122362797877980,550784799616216445991369265556802266961869399623101214,178940502578043981342206860,2416712839667407464418580917134,5983152961959132595044632544390454106399753507567072078737,1802643815333760995982570384275,210648890580164523948968462135700252700734853957453504412817451973,18823541949264540235793133170355151,8985792304809340754073579922311167700553651223328417599019294085486866712496009538559]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 899753959186159164240515558759253070688557272309632195217727375275725465263818852500223337899063385930729807361696747981682806340897831892839084807642724632680660472328711189830796603609607353423504906482314193674832055210709864784022373472281508425098117110239779159120003059090269319374942893859103188343233031317865242661225524048012400178778380536692677351819597692793988930612381735826428157268704347710013338745773901502018669851566319792691500083854742090439664307067277505094656814444146957919920083229105540123007399403743197253107848784479633211525112646173183662458538538052289302798944619064865577948147939640548505144514382193268445330693327296069981631694379252523772930881096006882851334906999412472365775904548244918807122767177445014440366028217906165198490928127714367548421351336445794503407919596070477529651831308370548263583232380941589139509871820109471263338454762455625755208579482448589300802152961142738696377299274871396530043253714989116445765858177047629552780847452584485394930374869090906427017090607678645396939167388315883469791674468212600694928445427541313505187735729281157918151972225041624056028536526820197338040560792053696571113638518816798108119446607123268541418031278680320219280911846068148855151789308209472467815599420504683673055644569179605715464862689361893468354790291560291913818036206017220280164654800936266693401969292947556980631927474124163198564036603869236990712864952774229453458717214441457900004872544218680263420896530461779327096997476736541422302026045135698842515357391534316184275338582073672992650877997195446496931094704581058037590898529816065529735544293462172522673992190095282970175647225678334805409312911362945498751583161868281767941817816493973240138314941270121642402026316179901056693233927391166066563974279303422571040128610280768690918904019138853454546210429062173773147243793410056974665635598849381835886955704459514733631101220315684260805138184978248766703291339536483084513034430979264339109354293848646894592359353938074396752377562536649089752421811285734950901549155638582864537067838745860651636902654480367942637102809756023386894504557918173738621402404331456827735828529839014757947876506659815538356360945960020510876787761554279083358069441596587548437167695452051922652821329248314844773471098732329841068933750309354311644196452837318146177564410550645663389324394841929612057142300766882145775958916020623105959673338336879559294409138866117313642965824788750203508009134414354778546885667089409999452683734902619893346357997238794803937281596651290247122871385413270017362602150183385587981960701125686871877837693277095730975424279959264410581883473182809485637533314733373426071338899066240109943772287949357234152190596706668211805685773070973322545098950895307253980454613713372238050217663615300075073460955327080428)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [49013989064369214218605636451490410310845711367696900933446700,44214617537637518838302674659904098885027588369818,287377263036984332223804655542537554545373234325515722,766336932425644076751192572701981812299770163114962398,404818227525875110023231192473383209134243087412579300152224935423]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 647084139863850662645660968035779781618243833954382066399504287174027340442723787151765907747835831059027005752928571405981075175423618518592162546032695953615985201312895768030868399832463643659959901872329896723300850963409048936720354579238418143997133038649368644173572331768305086134461174685467967804860372683781918766102187181548869780790848420089081634273947514360963340810902738051073653245486871350327122645185574215870162385040673688853536855915710714149179241614965788927774414989045620200385337017535925645244403028139687852914197489426119209325223018522425138413720578268810221339390965106617763674677944638571537524158454864998231377913949342485141299178012003168027827700403742389624250703131385348406494624009970663916449512524931173949925139222102982708185308546738108754201395131178786961669081306869337139567984824318134104544193419914710336223551505321448946300607728828505469972786260007790499465851359929778667477302161699661244625139627138468092911862557561233204913917897427266731696261776940949227891686292554175309214940908769284900067809403189350938315680169616069415599564115366101061549278161621152213695212649612043625564708062434961350688409693494232072292085897366421345195471811721330045536591233946582955294546179276202286853319968018246329275803633330728483067799992808318387732754218765537853053920818797260473187717225228919003344212178672762608916760056217418446150902638374605819133197211092560644665443535142396621563837285553267098879312657020214773847345918826519843111343933699414362069037827296836547972089710370621635792161535485412213720331682141720350563898109188957001141102379931179743083065091543498476514033924188104180159797364050200315372442317413158218256741762842474385262232941779221165214427257961837804266850752541314054324651477049581658852679835434868281527221973720351263801861425849333361302207621729424814232138113454848853297038479295809731562433192991125929203456554325044493764049855746784479020939564938420512092894876197849064164728908104693560913271613569097216865535187489774869362986605861495226542299808638718516735211136272774394573685743305658277466154671113716303757900353758401059449734147826171246613822191546930214957580727629133619530886674247362250962053972289230698855847981407046152485395073851573127348921745732434850961636292854650948181189349996831820807762474539523958369530671248036254864756307637500033544718130117281703979123988430452253607387355751875613290017388247983169222058204162507504268598279797004093442267770936048193383215081656963779945864149543578554030700947060672019419531617354076552984968659810660793603477230558760113365841776143738421349624760553530088992140620723590229774265218475818412201869216498855995395172335143783638852064435753097089326189936726051296600237517)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [4193008377705562641208470236537540435628945353]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 458 s47 28160 (Replay.Compact.unpack 458 28160 25679063979296386331651483771031038662655115143326140343744958398822308062234424138874099860104282596806553332880679178362027343407397924895653238469594048240066395622412826785078264222075138805557564392837919346590035432334829863624094164286592104310037483994427641569542663884725504315766513250252697442330842392262137115492359473012626312860467654234865842137454665876625862450951480171524135497567865525092697057950354560431794505315584697545194541355701956440912869916325089761105730789632150335718410984329169644381623706884404525083129742969227514111255454100090465698217345101027884938179914313010307307199674892626716088702269014332237097039203021027714639499433270404289707729794650766701357709889422562112406181766543028654159537788058667026085078189904853976553466740429931034425202078194966146296715070234555852370778406554874170786077939437541470519134444773308819467794613809085543279369297742592161630841027757606225027870696028387086733735788831864665885050952943720033345293750413075004628552251251866386727848440157808541992691261170073780937570228441596640935273042729414568799851826399768331025028372278429034156174686775459785647881729375824265814845670983348126532876849112222587532517729083277677463157472817150385022539220203490863442054489931845319568432352562540531087022231651404031478948512692023686466649683572768848889053454954543296217216548402226631972447632100688454833448103731254986136771921681825033864808799350599962705253477367853662870365842473779912791436473937400800671082325308849441801966096775837607210143816547629579744797950161516925710344244750776368998689684232124129842717662518891581988647959423401208875188084630513735039710581985748830273107656541093746678251399666547400452513714938254583348152380690207325461055787639449065104718325399393694730623062446111572279439642594392410491387234333312153565218881325099723303111962778472652138360960174801788268753153245509421916170365599159318360780062424252439203912268500805351690147296250991435173741321418653521540576475629244445492521007120827531175773967712779975772944693116956660282856502890704417320732424940847200686749919260222655834039703396501543533864286404635906291915546895129303426202440354518545683779815864633181590430932299808916928886631464582055999122260478078162793323982084125617721477959876386365782853367926128119417226405961877828691147773922845067880663388960219647391083213009110004863317767946317563774528533737191619869435301297671609801868214087117451477541824362162869548048185777185001049420284197703884)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19884714117088012541989502992 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28617
  rw [show get s48 28617 = 19884714117088012541989502992 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19884714117088012541989502992 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=29 ∨ i=30 ∨ i=41 ∨ i=62 ∨ i=78 ∨ i=86 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19884714117088012541989502992 : Nat) < 2^k := lt_of_lt_of_le (show (19884714117088012541989502992 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19884714117088012541989502992 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=29 ∨ i.val=30 ∨ i.val=41 ∨ i.val=62 ∨ i.val=78 ∨ i.val=86 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
