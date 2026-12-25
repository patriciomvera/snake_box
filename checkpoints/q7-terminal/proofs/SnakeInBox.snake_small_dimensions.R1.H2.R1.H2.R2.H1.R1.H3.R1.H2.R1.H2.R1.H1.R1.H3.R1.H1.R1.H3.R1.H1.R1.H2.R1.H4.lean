import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,107763146592284,230908448903197,230912744001566,389272487235615,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,420062570450999,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,239718501879871,459650896138304,486040249208897,521224621297730,459650894303299,486039175204932,521223547293765,450852653797446,521227842523207,486039173369928,521223545458761,178142092431434,244113327231051,244112790097996,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042933760088,486042931925081,490440980271194,552014705430619,490440978436188,512434434576477,525629111111774,543221297156191,512434433658976,525628573192289,244120305373282,525630184984675,521231601340516,521231599505509,525629647851622,525629646016615,33021399145,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,3664450022650534889795930886262,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67384217729,67383169154,60941766787,60940718212,56645750917,302267762492004626020765830,274910391472263,266113224183944,266113223659657,266113222611082,274909317206155,274909316681868,274909315633293,257312835670158,257312834621583,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,556418657325205,556418656276630,538822176313495,538822175264920,538817880297625,279308438048922,266113760596123,279307900129436,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220759761060,279309511921829,274910926442662,279308972953767,560818852565160,556420268658857,556420268134570,556420267085995,560818315169964,560818314645677,560818313597102,552017925607599,3723878398533908750322635641009,295011697808224143180173498,398064284766400,398065358508230,468440545136844,30506893365331175986269552153202896,454574999821002989960433874,468433028944088,1065642236347990152514114200396318167979369070098288870,3763492480381300689685440237799,16950504684325989337030410764894259761806741738,27585315141255268490995351576252651,36011917996005155180783,28883389355891336869634975299932400,345287726633206,30830778016307463190435649757548796,111413072125,102286266622,3773396000105323967916475683071,36750057930947762262275,113023029508,102285611269,468434102685964,111950074125,102285480206,111412810000,3773395998924552176819246731537,696981374102783361978077160749058582122770,101212262676,3733781917667420008022474756373,28884102420234740509192335382581529,32470161148251430588699,9501146572807858210608820637151011850127708513,295005647095979992025796962,243014309770173574250795364,1938453072505124126963317885607733932200294,250568889313218673551303019961871634794,77833928154680883329346827536576102193551593476552,297431763849446150641553865,3723878398533872666546276143562,3723878398533872686337485443531,30506576413988409151515739703448014,19797820673622551787526058064613839,101210690000,33207976841616005435859,3723878398533818651938318455252,10151837178515426547203820084023100074241556497272212722144,2139393737724758612013144609249,137390788881926944998404127661442994149247440425446,2828570663971066343,5296942202944944102021617623147914934811933379933765276155,112486027772,101211738621,301056917436314620666515966,288966331470966772405834239]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5787568158039789354502539793284602434164418748831956220826291079014380721443546646813227249097486304413062080436861305937418495622940289092675077244956031792838547538383578492486859367326438526476714639308587316849728511153086368610351062625142182742350292330357653151561600647132774499755095032064619925139122062253004099513610548678723239568567431854694730429604746305941511444069630524946500069798263420342352193906808127232121249501698096841630153979869400583805667984750390825657516494416174550944963242320388585129076160403398522291203055530411377024702990282918614557636661929859673989123510304354168061718054135388088126047204375466163265436935790767451040704167534461078976362595166120612422071495979187485185565882490153763445136902034878688628047518113976184666545494756369940657125441204121867851161344736735565783151340493623617062295086818296613382077938201560902024445379947873615736888866923334212473956620489175486856480257044618964590934465076714439008703365739233388936610634194825113909244383453332122474990171019708302965839154288826764496855371006184789509658220939765341495694763176403452687080509466516565295251936435788035196936610504851931423808744599699584905287092888416950323306958795623958686399282625652331255385885051235680807181861736319775505625180297143786344993565776749271489502351626879177057780526513184182964641054899103881868437927770105191851292487568253782702979217325333195245099605352529019624381304172156659227143281422616091641125322432792484572510138593218334296598028625002132681778441453348920680106475674761034906888380784581283584018126263718126171470507790317446965431299417518802911973779492738917501745591394675604464679451652039148697817181083037365938604390911532019406609244029509578872169976810339549857641310406260579296612585340752212158152569647982458965709880076166857233700346726534708245441114906514619178125922982022863145798564192839835808442755143059546848530335900229935899830159457136764366292899026162235710830211702248278563125819796668590143128189247878163979413658579776778796032674142400584250070329728863671634082648517611963452422484795806768284548791956313116325512323233697753685244135409108857165375750253962618115309335027909243181377297711149366924678520295286657420616329387645693024199450608547106882573156901717002180444362664726305806088654048984527745314429289546195217547699879771217996689548477781493796349949582624627174490165476149182949924616170123089318895481090021109547203845419770045568782607206317521388173155234389722692861219186675737790568108307909418274857618038101663845075928366148104231748277032122947123310233525865987190383612106692735028508092408204709998370276832970710126127489348969593237824482363454884256636286536900005384608810553872007130101508427427884834495673530005992304709324678171735863714131826226124453526418399634536237561867933128760248674396109380108437970272577603569862482888167052647853899854610988241711302021187512358975375629470162137752576076517370539009350942609495695467562663557376192494149194263832483875288546022388978196639916308107673587734004118793617487419022278393633511860678615296866750091502209892293975312515753419194038423880615423066438378129578499153435454878753361974269199778823326633849478828107180809706687619346770845414566594294806430703610592046902182158228280879523998555862656981936167333109963790811110434820236942848021794373566255845303251268921211381781629538150100384459245328111173763230866467069263142093300008864004714220581516024801971151810214213499817182833496427993762956134208174844235292249276237212739028819165542629080973503334490969729994141831997527802005828927490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [11151728447728343269381988608708802159084147210,3763492480381300689685441286667,2069153403848387370242970064074012760347148,110875087373,27747505066844585657975377033466382,3763492480381300689674971222543,30831174205481346995383677681537555,9501211932943145582610661280937326678350205630,32470107067667943396032,30506011840789485334709264214954690,3909597323735077576,249912470448704741061580556596462392015,3050483746679072898637832458960,3909592900726428370,696982703574168056091517517974264265315029,9501146588759486794038807266234153434558272218,3763492480381300689683561157339,2738401896146440961,36749247256602929566468,162183665868291610893845926274540933904,10705577402895226992347561985749063910454366994,2228558062140731386156382589748,309521907741522755330183996,3763492480381354750475570647869,2466237714718169757560147809093,257530126738967899341624203,77833883553200455477940185570100655894585515414418,2468265072335000468,9501184684432953355726401712623496082618291148,301055737060873274921718734,114097165267,2828570663970149332,20527977483187829758926809174152150,3109858921857390249244942472154,2505891694070078843184984658912,2179001770811017834512662402017,2179001770368223919152820294627,50825546362266156493799567978525119029229578077532754295428083,757338464882437047605327225226276640177981191894111231]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 177527825947716907853831494322076912657951792561096580916136933072674317939590599745960646256382721699235546595355801159964788924468583699514966811381707326962463295511604183243706584172643007011070642649034143801957101315595036211362353344741952503690364417004102080530005723119004455228494971376987724980908496986454060350286776549943513040866813038733808637278314554488669247979004190566626728059317796934958034910294701721279058888819229629764504164840608831842725207490182378322884058859302068961291931121726203716704402284103763824362089547333208026026451775907583918388204084555357635338392834060280503736381112065699866268584364556672632520527200543364097418987696491877520202602872871496096198561525534311159237858547797709215323934466060897963575893143640205512652251161265271524722993944907454941232394234529031924563261294046825308313837051916957172866940521093876905801083421060994895672703753559970519230681396568251809216929889303090036826646225594281602650433416297467677282473360903685834352387894577397250495541165152663563020420924036651019324724665091565354736381168000663342841062057910016354443395200951993198312324135060174060021292451809061545576550981859926881396550132818781508949039649568840508899973437197357398036970208057070373973669835404653809801199334661222839952804080613022626420322356346725993161315041913822414259510679917551656163628335878738000394688719309040501674657570240637036491193285479737031002798661919675670619650010482736873148237841576183091564766641930066699753372637972858365107174113760756727507913714033292445442303907859081541870477952087902052189732620146962858329401813817459471246009593874771366232115309735471987223988232101000386966839795870433699818429153858051884271464768088924547784471770196181475560544948289463709925929332423064326799410269152856541744861963368247834366773237712814298342132977241858939858914167598747577239960540648090074628686319904742832913489935828635670516972930412853785988924179606625795909108312719070240426043404657916785426220909123816112132687572958001730254255625020292602833519829235250341131724004886878980583175255282513585338777011435306629984238162363607013388410952684405521169985751937381987088362540619141127068768153958161982262905504361440690432915639848996670920878051141457522229576977345840383686627881728714995105148425440128029871396148169476154484012063265145549825378540423157485293284171332681707402553553826954050389005824518279324833878750707160224332775353141216928424968887158817478170166523012177785222868935077937611606194435793613875541598168221069952358998208189391548516263897100284473411570117513736198578120857509101677246968608558735530001095502389493315475975757582171534264151727242303111490430547799307393866318926498059723599765036683432432253377742724681254375221548584390830310201825364862879205964044548543171842434201244094221440157454213695184324661776)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1159812583548944486921383864773791775167618,3603145811899356291,295005647204097169408267396,20528185524821359583310903147271353,33207976830610420044988,30506893365324092436534248543589587,567352831907032,39195907292,29517817253581004346589,29517817271173190391006,29517817271175069603039,30108185121534821668064,30108185147923100734689,3134852824983639267,3711313577287062757,3711348765417247975,26861305980577678693608,31584104822205959607529,31584104822205691008234,32173968282603196323051,32174472690159777060076,32174472690159508329709,33650104160455031428334,33649960036470056162543,33650104151658132018416,4143711926126646514,43978947499132458472692,3351060798986622198,4215751927441757432,4215778315720824058,4215778316257694972,129756600833277,402469848454398,411265941476607,398071264023808,402469310534913,411265403557122,27452034198080779261187,33650680691584670012676,33650536567599693698309,33650680691583862576390,3855534333513405704,4143764709665117450,4143782303461774604,4215848693592888590,191337842971919,200134472865040,472847183615249,481643276637458,468448598136083,481643813508372,472846644647189,481642737669398,32174977212080062010647,508035851195672,516832481088793,4215875087778288923,2047375332365407694500056957029581749097774,249914660988658786462498758542601786678,4486062474086585655,3356918203198875970415986726152545875967096576683202121313248414406028,93547479530522019664624067250888598668719336363444,3763488852275532137509664200117,2535609513438380711120368276926,2535609505025602480425011156416,2386981745581888718978416481733,49016833681418294042615002348930054889648214580883773855700448,10883961595050997543516239848597647362413991393,27747505066844585657975389919942114,10883923469466493106899130201802046065881126387,101211411956,121360227140936141324070294012050858191423777594331573053850916749400102037822000478328317,121360227140936141324002877685515956702009376266348323332908156910647424111721979371623935]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 471033406677994663518286702166033038120097507291934333548713598700613836749382083498199654145529139450540811485561590980203093455022104810104850169019801297995194771835584977714116908750389496712735422660362404235286024666607162731080060642588656611454179700228849085247816814055840540739274457109865990390974720973184797678539265911178306425715443602500345414012906451383233724855661295762144987620805202639318455050865199324779478737230284163916777193623280123643185264176098428756140664747091947024511510167020177525705105341588747624630011746810983664249129277666860655915527572027920007029855682044813146433243193495651267551895686713526073800639493763787193940952862852482197155824907968193200474992196993151657502968242941488228766003480255403800778400818394166335520323103941948767787618840459827478259197869036655473484397614455216346701498461493519247148576295318694410141794033885224746041804131408665146302853594108206712296054882300794478029531295228706640181848939331888230512702660665877760401969013576157542317938893000591572661594834624918150492853253210075550425113779019042210627339469007007430788448999457075668652583303494500693387090513445971961981139054140445765413113176329746245505683445505420780649733831904979302537395476649815476717975025364880952190697293154220484318622175820927502738819858688029291701148767301947916439001597419067448973313812411075050006688711392908337623783175150223612089870300206991787704763208887945605430985668664424529419856566867799064829383460827741886868968045272257565736278772910078238191856187538499063209228792673646272792522517281751309577858013741471213452844943100018073282543239877539804684737550796300771964724195545515204908891819851486322161621654700995535480873155838244063686791913084089313904184190595536834150889348851511083549544328121602969824411470552776315806689196410126329912683994076103213798261718604365954337350854668096437907099799407091359748967538091868435971374920401325958224311693010897671621709107954542751408069801434380429536793936963963223770026659195763878244103424553569796500998003146935980102476841438179582447470700571211740709589403895952194999180025872506077396246799844521866381828218817741943271801090230510869167994915355910857161340426253447476035381770855208605846052829257219031430111276430944143684172292759315046181167563686015183534921748284042670646727077230083038776543239483211877806994727871458484935697003757952991216650761270305900909083924280346825007462322437568842947285794666383774660135707649762771029366517678503116947810799006190704252057514004764437287570530547981453759270070000379917415044371229997819486448136280628735245566695522908598996406121121147840202137280823808608727268132997136383044983380746424091421799266411029065963362860494630479936959214871301499286644880870439956341799973722849205401803097703691596713037823155678077043979152295420943994183359620894596538198233294193543798892293668614374183540070813909532292873661147853998735717595368992524297963627698315948259213445314920424)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [102284432909,609134273762832,4060585995976298829747195680308,5983521163551850893088021960002279252860951062157609375338,37635699906033354151532,49016833681418294042615002350066038193342680034415352082142894,2416692306082340262381890442931,49017005371816762159305233112800955784039932265614955634300676,1393966071681323238699775541481266995042060,2466271564641497293737410828046,20771713129250330392972684065052434,4169522296563682141103287572244,3773381483992414502928971339542,3050424501049752422387882792727,2466271564641623431916009690904,419653684047074223209553838654693453721373265296306092198428022565,301058098604371898172446502,2535609513438380746304740890407,301058541002038669656856468,93181836479576479650454551185993912583322751440792,1938453072505124126963317885607733932496793,3763492480381030438512956446619,459410703171527897864083357,3763492480381300654490598872990,2069121502376488532259658396730630276781983,1845483489372092862130532050862519951393805362825885888722253184174012789256493024,30506893365320403033687306220083173,11374692338253528000999674354067571808320526318,10385851615283155049269660640614387,393640733710325,3224852227480262647,249912470448704741061580530212209956857,1181601951116881242089172329829217628231679]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 434140054233375585867359308552984646347283155878406954113817966684769280163913175232298303542867978807759310258271700829399087642073201679211911017886353815456892808622111238444191549575333440132741094622430615932729463373350934384637770771338806600764303557408959348772437765640046509458493646138675854648113432968566705519786638326130645720195029845094787248009084455293997934181696873429009233794837989203776987266700612960097055191361369393433673661680506931676450148039302687632246593882871746289522126016134467848599432160905498434204601342235283475969591187316247959183976246162877954818430659615335218432231149366454168481163597453764023067676221732304176246573593564402553709080604477571809650759195155042589419127096336857497003721400713755868645682002146547744303493483771714781853209872627676536937650914006689277110957972485332028353858867447641168929939110284461189878175843911231452487210031413578465497046413509413857474407129438523987283298297527158382631890171164656763956515563121232402629416577875654004389979335454518921154420298147761156640042504791213801847458520221239221615301112591237573493134318552410600695176115321226415652991326693437945562801722353256771537229572177688825705442089585946128125960852926941334556030314434132022490412390070130887446119438305255651816653105829789853475677639961333358485579211526577703431780997797183427031908240964281559250297774113571166825086455704216986107088046316872258191483560854692401545517200967480175552241724057197186253933726890124639136838212862772658896469997415639572234254876040076595838492381488682911494308797874797624033941809720563809391705140790036402726935943436826584964244598872470069535358957336227506298432531595894395549090802170237443520756758781526488528549319900647589704557379158170245998973977840646608255165455044332928117584115553411228778419517906523889309274613222923452806745724578055211296670830385448759817197981058235431621751575713775376674545692771487688748000306571485293154700442464806590554962977500360475804032520042590748245853745502655407318234263879033141760932160295541268162234287937132011347590723113683807235053396615041119150780561038577160953609005156234370853437183309433032761314642669610796619956260599406572765259884157430510259748032160971201713154850323024901883057483285262167170678574709178452689558426456777761088242725362605987972219542153522945594377863611413604242649716939908234086265155536200609459980168538108151162899589073403329121455978334798123029292100606929438754358264331617817976199245043888382271335921261128815499825851304378055486852927703441731129162342713071936495097298749622081380105278617594295922395512720522071709520052394058986334569028484953221933317044458990739448858603638426948998562876671358436391284399992445638693673564982611981181005091462801059613308231169135969977091290149465981028469461215368157764149256154781416)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [401545901518178664797102099242435009537151093191297250007143553154,30506893365320402961618717065877647,36011990053599193241746,547623098325139,218002235469401622465695805461166823572,3981650504696469735,275160580959274943604685319674409392361,295005647150023187554441504,251482546378110312668207400,15700682947967802657890636045157178025828129068,2535609513437948295185249835309,272039746142385536235870512,113023686961,4315926534524563860508431870107011049029714978816746559795,468448596138292,2416686261453242209024809802097,36749967902938632198529,2386998669362771676685198956930,49017520290318493811645398837366662167528237571151311441729932,26947289294747072698345735566530978619566521586733692670733432091534563734,1709724840527343379986451813412339563960733,138859159774919820159443671214320273509940840896936,23762234893601007638956,27894593875670116112823,5983584019814269264116869975264509307421419201603631618536,308312834257907733994904044,696982703574227489305465317472948042209776,2416681425749873643331191478769,4467905097188940275,2109658994280714175353414523384,1388496958548881500465190639003944322734588,20771653702083816029053481523878397,1862169350311046299030224673120288764303871]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 5428365099698412992915466005774645020448393300649587685286234066853630828033752472618907298570177883676155615564812055473167843302707665249679395505785891724455560751524316279682143695996793287052796156718810449778711472305532537249793003810777936214485094215078937834792992409792151471685668628757020363925733335513983812179909969150097671787409785472262824464619254952822764974766935655887117118599926187924925535688080247612777917054790674333729198604655161704165699679641655288075183758059973479646289519851786675972323371562799062774537238903204262204358320031253160831153351157273890921697762693809381129512035261158430113027601154558212193915971637721767397893151870949775108776550257907430549812955393942471718257845779809152727514992018689609243081900301272389296519978145525835967380255418087935043962601186324466732765780893575959042811483208107770073259729606768037937220347062985633694925474905706274142651424522815013382586108760414349421066376556788928756730724479358738401111376731971216981989148234481776920447847712928769970792297522501829569159536508011588654834841631867586168119404120780711642295036346905722227254851599327419415542989016168358529330505976403869239979107911078887001078253750650751840669830122083911932635214332266912008015439521088713142702025899619205766388452668725806557383569394928930738859277782645841393318105384112002805157984382017899208143377481862988860219760583175436009733247933112061496437651430260652115101729270195795462570485018088316729990012884969759246780830422411621822410544520102509268597212536632041742077758422883032526730010099687910339717528027364631221550663325099211086385626008734661569539162038435410419047529015528127332460955593073542981839951094637099525073362638972539628788424221827427175976466331428545471577282689354962898010755526501621135511924902646383452371037703139300160641276181957475624080178887146386920737497785907225192098826816287727715350667843647042102915510969348191565462480846369921058694831366648120945609446003889724489440551870758711580802745480070863616027153761815739687148368445701519444364135874729656095307505632221575105037504856629044573036723060114059708431269719515742909014138245620446015261896699323500377918712936723356688892801701854269844079159265360722026198840060424170311135635857086342559170634464729312978867227084662513223247433212505657585547912066237075139139642691153262416732106381177353173512045273680530145168555461253867380244684642852861075748628771987241692899531025930589612103431056122357642153202916757616338689368534502239619837199584392480599943096550259650533943630459791115352164904866221944240239895942006189024955553511743402142934483870935977239927338740621561273274074103900927726864262826915119331538903471163352024607727619400958122497568032797990448128140138859646411891519582070437700822861451923899554004220567365684240604574087421387997254)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [49016833681418294042615002348930054870303630399459249195457167,1159812583548815760503653560428946561604264,2069121502376488532262019579972065099389621,1181601951116881242091386101238852461435581,101553901350693110162791132,13737890662200313272906749523541115590641064669,89527725405516079049145642867020591587548373064460,257530126901150262483524372,3405101791461776149,3109856503562993133419739552539,733411126521987719570601106366630915361751795872439072,4233764126655847201,4630230433353636642,15178886902166836085113778047027364512896134151642898676187705536968768884337564326875,10750255127840348704413340459715547415325809634,265991427046891336613534691,396614410140718320769582585450675683936874218035780379511402568681,37581048651988098266648010237365670445386425463530136667547741465554037234515225819102682253088568071454818704383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2260485253781689644815397625152729251603915756278019277067043513598933282521934663334539909850719880649173118610209926704838905711950493718210824603485996430094800683637838459968008276253600776210756532933494187887301812158258810046300860892738011946939964701964740920581848483975807186529544207972824885446636087201754576727545542084161899353808037613367173808906408296651188188875555237634577240648277511130191362335350294148227612614185814329136686259380972591492514043321069852528434647630785812841713021293527119120647996855648741118715032189018422960843668166667230948968004219249623157888759900012755791881104904675446686957349032298214219236311788323201662085532502886571922312176844595341351764574941261298384390036713241319653926310450199908965866848031865424657869878165646124876357658711615409180857312259798658542825998838166247549491378180223870908861576195457342481177803883906716598031325449710577319003559215669634538347723551351624862219469468530133359947727645634691944723520193884774013406988105606002942971257513894174870424588402745881988791664014717340620564809059443275058498376778141821723717212615416001548620947564838673515095466745620465917948133092170625833430711781908912559558723030566092240236757112707018426339661815411447139307243503402123830949096171694718231110049776093347240616237796215135700381711591557940624324386343377494177720457224072099430488086420277397909239807712089538633366259739366017799072675230208983799791081949763296640343441816375128999126168740165523205779801005762595012178224076750399087326339740091489484000345745276850827718407666850820163115052786843590828756157386302815156685406846762745184225871845442363381934442683353381931539373744526033504493370489244034036852577943814172553297592523228600416294400816857177144817579810898171036281381428579690054239182764407149303333406579168566339306433461122562350222895551900294022157062051231703068139690126608645927781659931424517627060757195702207747617418721134377510789668352385769664034525763812346500704053134509966646568734688697988989172454709729852220180016036216614017815871474256651556204230481111704555675432026315188508771286726745400968657626730670340256314621727042836192927590435189039523452977784573862857326400158752828016111648142054918808648014947734885622936288207331027945814050387821021476177711670468749871373919148284765220004009549387905238246643241917039115561147650319685875756300916741854588242217667436270800292060748185231039215304444712707907778532121663098694227937664252743659073325924220467270475455348060872319730158994005356157969861238060235307712976526156827012353411455745344439116073171497450182039609535302589737148428006838479282713708328281403271707331422329477925953122747383260363736591212735403028686298312964912265101684248317)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5223331519090638585158532524595493376439089084067718765673,297428516934245611226209386,295010370129103360006691948,44196019524696080389959602660057394763513440424068071905434737,20771713134087215127826616226356338,309521907705489559727774835,110339333255,101210496136,3119755196439147967406891867273,110874172554,2535609509748563508814213520523,102284237964,309522350427347328759078029,112487013518,309517775202462680950512783,2535609512109710710468713061521,37783526058004213341331,85080409416844732296273599627350252696,112486947996,3733781919438559667069225147550,2525698738978848183778019122351,3525797111177821447951516572856,75531384962498129181355072063979795619582669048610158486363327,115169598656,48414231845978599564451915505235748534090008918917655377878392,169494257635361510844028435956245077369,218039090076299873274682913857937072851866196912272472958345401652465604107665,170161711675713076072135289223885757848,2069153403604909313643881680776333404282265,33588908374265346747397268000873884,3050507925195465184623451053469,152738340438469467284614626496440655161901146316196,15255386704402389134323853353212505493435358634,309418212948035252455962200676579628328884557503744482081928064677083093966259,20771415992205140432098727211343290,93545605957528666268594357215356681292102195650013,573440552268925277425369354740767274062744705173521031978440231341457687688732760575099420400508607798778,1897368297116839932283049902936928995797893914084536514604330282135425454645059071]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 16294610142551860541074276627322997285420994293094672543454572350622351417142203797417878609239254718863104407683018596081270904446709248903101774010144321611421660689035868253973223382422677649058178334962612098833619619400765992666627250435522933582700056644412490666649093617162685889495274181562952736350572908555470411528691418606243639788205412283290266073450477194971131549892378696517124789000327169354724194059570134810754760812884116905117539493785672422952418823291283439775340047736080820960429349412003182624162274699815645454217299067046101730394711963323253149346115314265365241373008470300052088288361455007740729761031628854960080539235534496010484511398792612203490338822712789354797316347941329701903366294580675945733834436937392074335965284877920870910985779836398174191651936150820969886060876928990630151580631442983717288781522114118133280466584782985982689424602056352733623327784895970812733768731954720646244765675925351967913130840737609547183745933264359552389265412203551336245803404002144095519851265581703043645163036478974342472558407455747862459577576370085066516877269270702165509928830014981978350401125276013825529112611798666110914466263019715007554488990675838248535176830590852911987649619299439611994053992607033775380369045376301868952202673514055006467090435528319199254255080637254705169565068276108724738024882335592515562466155629589041461464120454700409496566818573848139485819021775117771050134224601619444119972693164167910679902774972527150713075142380572073726370553190235325004266027900533003171219052400556342115150727905157540967755192474479884307115477497122738364423453577425663924272263294253393757115976658705076732820293485534634682642612504977166020007983000545404823504473939381821394999676664976715651604863935805986190112934245768038965829777351488681573083857210178960162188505274311637512667310625813174437520850359353263623338205716954452213482984980571457973410604757037544477305908587083963258841349454101809927644727976983318125558154967969788168044195009233977111840940780963500634252069895242645769311848757882132113001247527123886187000362092762436805776768732015057812867585119133008688998410714833840308704504821773143171071656915762128938318996754148807307426868939578035346520403251137883269671094417032941847025498217801567892998930852305377404251366921614730372397781954030724183768907131404018085252800103776255978979579477727478458835677245396644512719831542745812869277960836662671390774704254061877915828685335154067463745391296123059009979346817218388681592559135602729150570209713932523454943869622914875050298390862734041452204034211668531170195376315913904998575243157428888646048377295908681035724449956443784385919529586100340711714706453680915494505573779775204523485484315661926793392419864564929895803677800090063396463245189506619128758329191460744)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882926,3451289530244303698507900294569748278366442568787377118631510455492233,26612432974071876165585884099518096,101211872922,3535711512562530955135843835547,2416692303573204730794384957085,48414231905841706629525699034858679282148961404024652338175812,20771693319789193640304440762834759,48414231798084093489447007183736201593281217338923036648283988,44196019524696080389959602660057394763513440424068071905435481,2535592584787088904005767176026,2466267941849111412786860957537,261155133526665655663468386,409779049004850228338977807885697360661534544132674346427965644676,409779049201105438541115699809213176825971013959849125262603198382,95841591242,237277583079404843588110059891242180561,113021460434,102284042195,309522350427347328489660372,3783299521305122734864689209301,8311318755054499442823412393915634620111077247590855972449811079373076654104583931267386651582463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 185596968241865857008331200625751134523027948159544217140189303908223186767301833838947776833245787482671817369067531034997200467525200329944847021250718813225295932246559498546184795564396488063950439394378900864912311625322777802625049024363069416964316073312534134067029313342308942548400163231768132477899527795644314868043409768397703882318665442589235905657400458524398140044742366187715460579542482736057061796951509772113078179000183820393317178564483270765272259630309376463905300504002382487965667550821623448005265866013977771770027924100822889542429766800815515181082261241812472304360037000596191764031214896612359272202027719577838823317649595139797671418417759242523690468198344341125804526530961471200946289844993035248965054294834336877597866725837498536009800431192465544363699305362299405569350980634257890823674947276252490459264312345903156148701386407048921503280887207121372140359112033866902203797671437613903404851549464520215249096264283356285631517559467501564400947848808575600923420147299409258426759299950476806873467718100110640805341041197958326219931046293289757259763295291776471191738574181010323971875912828893590482018909865501013672482845453215421708961864294498697059757288606205010091590597361099111849817015790789327910208658505923402037628301561203837983980388138046191781167807711754671106606114003371764712273064584435805677756661121474535684063846165390648979780549193256287336307449985550725246081117690609920086243479275334420371707712374592025741146898400322736349114833019846860216857467383276701273321911070556519025565286948721080659741628615894175856302268990018669539908378859348932842022792794788355223410858062464379776413868221852389039704569881690939547861433412706106488037633487191060354944163888010497352903661831301078514992147996213817350134150973729731581717792176901485495975792003438819841912847042200669665217272099110060638503664897967809935946985525533234151531851923664816934463638055716268277888595704301247706896263321208001252301512922069530785057929342686993421172067439101579738322377094173216978985773584773738352215772052196240570775684821180098023284242750437884721225555088747044292724703677588308463546551882992614297249989530874729840508069014245323418933151117937239456151728369330492470462099513536216000943250601820098091727852563617597155308169469756769976659432899536122769838888604176820312742593906172529230938605809911364208005844074698170337312210718678776178558732679915410772117550412432561654718367678712173816202462815480691955723249425766096997041495396167761709597141899422449946478407245828086994920966353273126065952427370581943993642922384470802575422279435326676425018093183033247977434340066826600307802736828468975367640809409437438743882364571404538891151756797941936)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2047375331797450693488095628601432407679003,2416724951801295813707712208926,111949291551,2047375332365407694500056957029581750149196,5909940405039562106419072172249967740809896551753388794012,696978713942792046971073328147257774088349,2254171977249703566162127338427866926686371,168167139277537778100984269539244155164,362053791186159568442466227823917124270784607086677021300992647509,409774830792412208741138693698236351345859748215785189855402795409,8609116764865172951459556796577227566078402968,167502200840368185860295686196086317487,2900663432448319921,167502200840368185860079440819627008437,1225162753520471738400237795981076027711936,414711344464375826867023781870746606659128027137597072046293131770,37339615071783410508286,2738401887556444671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 18237158472688650060843111241886591756768601486613432220882333399197101922986128381357094462872645220308323900675356663428644529477883760303121021542257747649363656472198138240976160673474293775812701539232973647486461151912320170815653969099079922973020660581133591472692348256691047390380464561819352655259243183676222307532951707238024113492346745789203279658135158520056407638880250098131397763265288054863283282984750903381704869400375320802639286777912658628867329073978408890085897462435869144547527325169439795191743665966519115951427955735136572764919000765020865564271164480243035961090135035448388100933176438725885642556417800065982512534407228405103267986351026981213597025167804333055192639490287180096674980193287359456957782791671615768545835210660413179621002312365129612287560465261407055929425609802479527367093510612747909960469795706753185868362043892386013499255499302598241548520784669802948035762824810576651953039428541953335956591721972528293383488444704937000965694426804360425385927070583773929785315499167037705218925200001442965902257942809605813109179442673195473524243348442913153067437337003833931842355773037436785786923424643170725172089455341791820701551573889575305987622794165049837902883503956641184523867463785139466008058487226563790241851041075774605678475872283044605137207590969264884616481378892068779590345234430547692752171814316572593616410313455599519527304383356747589553662320738769780000347895453167786506221369063140108807972006350821726375448394376474512260038108465957130323126072620166426483639857820984823608528146353462575052504086116873196636744404936319828512391065171626198334972230417688566540109885851137155005132185164774435523493542136059278671234554542104598286779288124784965291308680554442894274739727319809623971064809641799786986394362130724117964192493657667545526086578744847810015360500269843696411433701533308130594707125506686906370448267739022804528503398335051383495439943357906923044062836622881575939173812391292344475266950769257566363890874214598939295632447624230585410218264727291104705496191081698125153249767230801583267242440069481089473763368945438941193151609475943983452610699591588296763019977798483664798725930183881921246228505191177611910306514800051568098916941547240176033493337561014481035558448608486416143511338628979781566519085644588293771819629632957058232184962640659081419999856475486809897203669465462651903623630739547947957737559072655857183838998208659549688976947883339647202076575835987214716752486328022979747779656467309395639340693784507952598399148375249825335139973253115836982089867532521098497387912729169329717291185775453636145271899468334981091213563315347926684603492300954767323797001116405087241807919444391529277284474078991895801804220758922505755303184)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [637599460694668589286035558375528776038496613418803907,17525992690126003298043480203371250,308312096280054001072415519,1911588588438081488895001273121,220753850550859029701467563077493468669738991124576304794634974095120554664743,2828579462211576616,2060145019929785945975986463529,45941421001217350274090710968386763679626247480439228859324222727520396081,2139403405146746744934171714355,301051014243997462827770676,461828554846755158853526326,27585552831790244359244673040819005,3621230590160053054,31732021037371931009855,2139420336602033732033748542273,28640030164507824100883262134854476,36750112053307322606414,2179001774795568617424694125391,309392422876734055765900387249427888718005354430079115210057196374,308312834257920928134243160,30506001942105612290022095569298265,3763488853161065929439659828060,301051014243997454774674269,231611678348548056914145419072022525016381270925622284735425090892531044066149,110876402534,92084544360,113022509929,309522645737434884141359978,3909566521305736043,3909566521306522476,309522350517476503427228525,3333000191993848687,4558164037853520752,91546624882,111948768115,101211349876,309521021829358088429118325,20528264756611389824956225522443131,279293744178296237845062525,111947719550,115708044159,116243080064,543216461882241,305890702523649436389352322,413470488450011326327759749,538817878434694,309522645665377284733543303,538809288500104,1251217868249718881455945285715300920683200760675214217,3367343204000553657863777166219,2179007815440115920856705541005,4053725690921362318,525612734587792,101210301329,4053699314453062546,2139419128709628192471013139349,3733769825604958437173826888598,2466237717226872897385677890460,2828601454055203741,2079929089491877701312470164384,393664624468897,3367337155829644656380692013986,372358007887384040822154148,411048357058066173695501222,3477168178373075879,3477168178370847656,4630195248981484460,18256080245173125262425025298736046,27585225974511820179247453560251311,272039746142106232361493431,3981650504697390008,3723869932510838033847187841978,84567303099,3060335275214119078536250467260,4053699299419366333,305885389230775280165594047,309521760131528172884665280,2386991418316611182935186613186,3367337155239348846021986362307,33588541916203553834712629387076551,30505942512520507894589773817062344,547622561391561,305894982708713084797330378,30505942512520507606339600282035147,4053730104537195468,2525703575124884535462131934157,36601799413621196596175,295009779743183624014013392,102285091793,309521021829358072054555604,308309292032646041167406038,393664624665559,20771713123204816301605542233121753,327668424647643,2337496786336146917072230196192,3377255187534002279944459920353,305885979526554850129716194,3763488851832684163550658044900,3723874771756413820453822178280,3783299521305176830838654837737,2228519375481486008107172144112,309522350427347330101257201,3050424504443899282153278153714,116242686963,93546988603746928337146927189508479138017083171839]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13884271985655425610184567003270330452680809262574361288374644051192757655602276263701646730773891900035370942796417695352115313711141763930415407346548630672471722899927518909909564498996387565807598344549697453733512642030788855904021449214893664849938782755871271777523100499042648485073051945065442129349208857095552699699858240610411264233679370345968861296861902518525762426942415800103758353418245018429537540319499560553445035594695354372874189231473946118019731500580125525576077314795263881403267624588386015705116162540998517455562871233407096351116390833700616448019135174388510382833572971860489560198379960646314953321435665522048048238029920520134388659948807865095492116245059061809768229849121980205655691815433372077153364494480444712733848070064554264393437817035738452498354743492892625493787984931008993381881916667851135580560164675381571550789949081984752994469422856678561886154823952066135216446722378823547660318021922608619450742467468214613020014149107371029286922535258240922532406593607883962398579901156377417560300925598685376854839161072414854204039461077932559712327223474078181725095209220835855470954314836172646754182312736649905680864835250162763150671920152945544138813011639434811267355911028765204335577092604889478659278424587404966468665531431396682745307032952089741496158314787665126956031404399803664607801246421482876611621457720167664618357346915478432396293385117772937752950215108542012002527251861606427221800375922938459466873584620106542728437371856662528897617851192245352870418619218265191370000524894330834500269576319378563892531280630084595442194761394813734265431223619170902854244150029270299008930347636998384651121740779835363760617626846592032449875816526193114815685643980168812064432499969624192396312277469611946535536792708114364009525684343867072151623927086779810127095032219913836967263060610917999992189086901787226941687598310038726189069725093189550775765924839663309109931124954946606802666586386902520353320299978256042623123596335769164036673095610981232400891584195887489565862024765697827996111583920032856197125664428172787006593821189777352244163314926614679648443439798174104966028192704031431509391837802909909729249406301207364033802124450740507358614480689052999108859676463403780828448189166044035895573778208790074735077442899709348817244630166006992165103670342584476654590484100032025917691422448638653109673557004942643594559689511389956654944514148796336093926304925476001443145228775251162175437292741358707874354992249646190485511174157763467348530587691637327801848323418976931911337257816589062222318385038848218254563918920500378770318583345872278231447033615167682890053257853314689733900429642843033608233129221361461054678813466847684151006438161172203074811318949815738214093055093445372978393280768913324279155472743172994520162909699661994475245735984426365942164990451701311058232547395290665888078065273609320026161530684694055533311975920071604735497689927797264446367559030768995655280458508902096031434722095854010700323404585801737144800153838469289273069531398150218999958601372594382710858237973477368841517703351112526470141)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [19797543371422103634332423969350660,3763492480381246611295070233605,15659604967093457588579049094685703,301058836167914263832044552,301051014117890070554485769,301051013685478532941751307,308313424553731295431009293,115168158734,2466273990020489103136084239376,295010370147111160102134801,35569466286038946718740,2188929472002876404135522214934,658849143133859179823835915022408790713370,3050430546416612128104173413404,18256347678913287934654244387071007,1125508632103991030462686182256869025419969172814439460,37783417958417406108710,301054408534926234663265320,2505862676308218940559023154218,3855518929074496558,3367302095947641991225313731636,18256308055159443653868521228510263,3723878398533872664338930377784,3260977809439728697,455778612383807453159629882,2505891698054629703074910250049,2476177510334736138526879458371,2060181287704392399250813887558,2535573240645719407059767665736,305894982168248144163710026,538817876075595,25070296340731645169339422460748882,3405119383649789011,3050435380791725033106872869972,3387150241382492785279350121557,4486062470865822806,551988664083544,3387186512698874105117072893017,305886717450398385488667739,3405132584231773276,34399838300349620723728113476445280,4630248025539617890,3367340786149004507199608333411,205376111140952779020607747143664018538,2466237714718043650172706366572,35274390528624593085549,3723878398533872664343494796398,3723869935315049426208776004731,2525669720331436369244125242492,82219102181609616216117009391727182674141669794960,16815404409903687393688016553646282997443994776,11062394778565036960462012813493161023825814688,464033369695393,10385792148216774912810595511837860,32470161110855148250277,3367343204000643734258934490279,2466237714718043645774659855528,305894982708768070848750761,3763492480380868238557358761132,464033369760941,227301668694507496554767534,459410703171492704633398447,305890112173789270858409136,253902021276796855387792561,2178967920740494672309856380082,2228553227175755047148752348340,308309292032635029942903989,2505885651211994240328923129019,261159413819881673613485245,110337107139,92083496132,4630248007016654021,3109856503562993133419739555014,3377240671420984715371491239112,4485992089236022473,301058098586432271553438923,165507141783267514213567019254441714896,165506411458017094789034281427580101843,29517763210385475904724,301050276302176912354682070,4630230441943573742,2525669720921750189614031709423,8609116764865172951459555762766826943852717303,17850659854619059009275737274328313,3981527350535791866,146892432085930503468685570847589278981,109424226537138952113801375701669762499116320379605275651326534330197949282959287867090209,268414002115584923433706786,33650464503393553622307,102823142692,168167706273830821572112055185643939114,66139952339991751073618510261680131801835326154043,508976661703661302822217021,80757600544266084901756893431337685036722810922309,85080734143377154207030551772196119880,277818063068330149456789276096889234763,3733767402735228284338795324749,2047282288190812301547500559860902143993166,241813648884704646470444368,2069121502376488532259658396730630276261203,2900654636356609365,23762162853617411597655,3723878398533908695342758241624,308313424697861878548538713,2535607095586705494855033202011,309521317409670403855230300,259942518195924151414203742,696981374102832885625458265680313627583839,85080734133502650473727616095751120225,27666474501114692461457323891500393,3369037809536083306,9817686608908242480069699531580783,295011108088938316237153649,20528235079903912113953252200719733,309518217924320462598317431,3909592909584803192,4125765703511385465,3050430545678742395942117090684,2047284952002013639084030076255025559807365,32470161148255189771655,37783490024808610932105,2535607091159018465829089355149,4486128434318419343,30830500685096632955806379701872017,295011108088938300935808407,208709485307637860243042913880676050330,16771407327461332594139393022149968706108171680,16771407327461332594139391546356399613815596455,33798488866542830003629,16771385549389606205713556529441638531110544816,137392037848919196018428872005521452389342106133939,9318321265368873911149021615724841558600435135439221466564,2387020436816935488611519833542,4323721752278640071,119370508814012087284666083545398795776821472250186815582567913431705628887007465815811544,217135016478368245615740994491429632739317623804438324338672486948265519097310,257530865419563517665388011,1393964077190173596047091837218573157541358,291385068013400438760285679,199393368086580535796344335724540634611,2047223800130499298846135365848633000633845,1225163417891516476550006426358509135177215]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 14293623512712398930133762094107612129357769403511242431389441915877726011660400528515951806578948294163314442368196500151399711661229465625579769568601556848242758678574927012361505540216619386831528545130007153273854310456940800534567778739213371848160271637895008953462248384804317146939362463610535682655459160737364097943368659753136282525299957133897792708861686577539704432948633932211388543274600077258410047193660665720838756903404320115647034328325691721610993306743672216469416539873807225818732387292683180106329852881684855302119561233320119283616862062261195637293787093257531558042052743357639905141028933436123961471624593730587262174940675094604871806483156474109885368809872061679235985248839059118662642721000723312603095957878508701829068621124800710783348347498783776879737711168239635389640191993188688673931538332160997343020213366969633774890309952627914191464741784993138388151028405368023721333043070615926487152504886142181135081598288887051122184783963308376322221203058180204086316925422917005844459684060106705593810772722028851599318184118201122171723732280989503731510166694300982297738701113693165436003680213155934494342136507018670375534837341853149037408584255401788190097497399230395783073627352459191079100264398182386827271435563070071817473416051886141842354769756025823091935242827354014359378233124591444558642801937568273758283604323292193882169084349066829623323594878430400682157583308137668837261972619475296865877131871642962888195813894502331323077161474092281059434580167803651219876190085833817112872362556519623286437111899376843904593319374076429513087549502440270863416685176814548429211093986065871309281320006508812316554226475346824815379857565572649587180938752123296581063994670859314395047946167153875475096418822376686325588189452526069017549105946037935354237296085916678619253675247884852901305612927692911327662394368558717390255900253880861799895245987340259412970927083907424480336162169963383349779094480864521057263593837832148740079006679988394751682428791238309830513667346857103667040315390813632929874453611453888392111254991372578246914361088646310988039771712459736875993727981194459831734922533380451498423419087671579553021473789955129067741568185873607813206009353981181278237763701962655474257893084703978994602995129418811469132834536427011298478029679083720057685062704087725634187881334134747748260470976147364642242760714526010825280268103286056352052977580203843772934974015226835972503530301454813893174298430570172605385895574121609035233548180712532030746265491722810590429792723317150672089548211584787060972451244651584535540057578771553004864262341675622869331001445852157977849573496671050782218491064250120853252197330727177414642803271880672392923707632081083207379434622542513030817188932469908094088547605295166193260568445560723399074599512263963457346534290190986349984321292064910551644803962720327967825948457789394836299742332066897447777550491501600299640126887775991989207024284150028340872902932792248609963347149344370485980917340745265113599338176089870743522166313731082431280024417234025220054516031338283850859635554717825214679411267234636795708885259704202915398957241036405927333019049357961286618635796480904907220386680229200194475806130763934683656075076693832279471402836472267875288912405308321805639358380)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [10304702164991478401066422056658434,763324407358723901855680336057015471978576993495688744,69792279033161853150525412585753539736988023596633,2535609509748473419240485955163,3367337155829698741366789121628,2535609509748473419229479872094,37635573774458804381280,11419310163534727928392218196675337698314856041,7700179592930818284975712998420560121403154125110058296940,1393966072005891313583303992896390014183091,251480184870609704674928308,37635663831053085714101,20771713134087215055784415351219896,27747505066844585657975377033471673,302259497341747723753039546,3098698659208013503,305893801954709855540520640,3050424500902124420003460687553,35274444571820121532098,3723869934872273547238477407940,37340191521519122228935,8609127665863885164719243376446236039901226701,3367308141019678125708655863502,1862074615562820714625625532111,114096776912,2436534410725430145578361464531,472846642587348,225993748123297664182642430146966595287,4269801720039974617,4558164054496519898,20771653705711036570010122649642718,4486062439458416351,3477168185886123744,302259497341730100159817441,8362062010089146492956097422327747212515987821978509256427,301058983327531287866418925,1393964741804221002479084519859043618006771,696978715322035523773821349377396588553975,115706865400,3050424506805154581182138689273,27747594198527414205355169770415866,3152895787706754812,302259497341747719458072317,3603101826064492286,512428528084737,163513948826715592325604758328233830150,2535609513438380744113234323210,35274372424054317786891,35274372443847674570508,82218789905788782762706350968488053650607574001476,92450550317709295759357391746805328062107492362132,11285489356786677635454836325847157588269606809,5397422866262004092265109251983708565042505626,4594223630059448220,8631676437802964251497802657233285160019610642317621307302,27747218134252147845032,3387150244924393752633693906858,265991427100954327112656812,308311653612226236653709229,19797890041791246993900453969012656,3723878398533908723930865870769,2228558057861086761056303720370,203564305562032559094068050191841505614799984679618422631173360501765324285901,209167338444060561628964815,24849158393802803334874514211015968886671602792191903273312118700666660817,3723995678507222218809292892119,3723877190198438995841274095576,1334048456771522004432792739656956446386160,261155133526670056931207153,2139353838155034741221621409779,3733781919438559667073520117748,231611346781609412955743937152021951481853814082714650985830535790191294818301,119370508814012087284693048428780559222490999256572531935823332901118384052227022021339135]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1233861153968360105136580325558131968251065096148985430942068492949400766855252969835611826348930049061089793458837534175307549961046976123441967409441836211391759569689106715864326594060106682552484742791909369871025067379996781224250540347306551503418346575634930025365975594430245715501930393463781217296237192449256806292679534487590144371821836464601453018168054914397098771911563133667460339731085283385372212956975942954846922534506941507321333456364405785536353089984708307019700662667203906762046055359018124929481411927541965713640994744782944213135099709317217562962981948860441695561461153102776651913350646930178945964046358709143731826845708229108448183607917870073427987778603210858367798743660216983623921246458314253845916035357190959437057341265867212997676312306999669456708659212049129510123813104848926359517750046504121577356149391701707158014198873412900894615197704231948000195859527616975197451662272218538090737312852948652586463824187690722717887287673524153227240503972127374881535341256074242422629543910792214754754400325101734648184662527404046189687881461962170978810407932988570974085139850467261227976814574523357778571169240243011953657785037140096745125779965642837055602866939542881590377238190328755023206945667447747174753608055386533851910512807088764678564907703340834934197817769279690300014371458918720853901157148094691889057699676235856596311772679462747025379387322494989415642548296965486335649143944751897839203579653280099118506743936378286452530354162067136848122268098417432328409932943815235284283650957043180127581716963719647920139123335782616189143738246392376699325384755683048067713568243971945508026310381956385818587757090064524327915613496651225367857846071146749693621031685460333942758082762008459610411572998313777450877743487781443630721090885585151423806993516324586091218940757864657051945556189633432299604181369125830702398847808554445157835563220161920382995855192568597225020783482638566409124208968437585318528381428559152713231492725567216546315713782983211378896167795122738038333596137786861769108073560720311009787699406201514974626442126446306421050865688798697218589631863830870355767801878212293655827955865906128984381096277467805095518558130346527608477315663099416981053720082794594546301787717708211535121116814870307203885697837908540860606346339384903440487241584488412493547446741994299053065954738274939833686575509404595304020523865449061074862402660037307763228534376255000726297622950878842248387904225771053496555401448221102917469645401179638450630815447299303712964470313934991217877672450796604280083536274022433569648697445658609025803393325331709511693065818236133706904504538828607785047576216482016246575394388488832075321396508293860263003965640064135312493242984099884195210783913464425856597029507776202036790944697255462443433203023992740471598587849874894202406909234300931260333292560380397563627617179285381906608854920971751271540897364083911284205406891597676785184077173850333877167267563611383746)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [85080409416835059856608916077070035038,4107742508908587105,2535609513438380717723344644194,29856974738307892383735692444313714,3109852876785534289533020743795,3477168185889269876,3773392363734387113647961418106,696981374102783347463882910898697907349885,403193816899512793456151915662891452678239273911163782424411908482,370281314855420166621085189434493457394818240270577033521030900107,2179007819424666690570567657868,18256347675286510475810356862953869,3302963749447370185868051461657009497969791324002039320342712861993436,1043089252487465340969628108841469528666283602413167246081932775598482110825015092688555158000,82219146783042185611772105094587737382894565239295]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 43187676679625540030444643492300353719993481493048544714757018883850359171252265892156734958294843862619013988176190243719498697594579114659266422259224409298316500544915574448745951251420282231498373573977529060669287995512149747588245527889723370404833493499001998745043430850166692759796895295740107487136654650884767570300786867277691603055412821354991386447855614729670502011515154160999831705113313394962886162264412077728576148272514924827200592118392137669930346086125186713376185706382909428807241478283691420490989847842881154440257610551351655415848052855233813993217206473902558507644395153812110608685752579337985515232859960629694581504430451443350517402875710420447119770386934570059124488115520473966656426590537591312600083903280010123437012353021308504924526885475936784722473139329339764374344888716393131647485781685481094597243279764331870504601660901070606251363778767699865462323690769420033218511118201142998955084084744269463563811848648250094705343641930411294231716528840259256794127863229500620728979976842322065401297081280890119652863267808690200366264959158206210491720781773494617873864009250307418875714315819632542968916005301450197789139568411286700561319798737635534631092036929477534507943440881986113680921236464109953570301789656266239543631522871037286446327020142238993725369882874149514686639103721013531783760379715452307732535271257224045574915073845928182651099607338303254445831290576348096445573827341760729814875023304402316499635767776671424705710435573914327967439507586082722322767757178317068054302948610496425809349579514336383903408809954610124541125104217914129563481991440439096082280937336129639716028850870139119844740061797591878125533240881235960967622184306360643462220695789392903617914768261681064703927119631098325028756584540905461871302866479900964461983861583872787832934067054056494714865838345519832312399047917360062785895652213905537560442752347465582985307643981835340241807268761290924867605604040417455288036911568655848054578736071313995230922741174242581534070860842988447234583018438873248014384066378096694692023528012097749242654917309997428429397452893373735464259867767438136247282454380841198021869392350945968263879385122645131251127262780252915767830279494672950473755951756769891771587776532854854063791019894640868195268111894309470166985189245496391356191281369890713163044268946627384843129558675403121215670530296292396037874286118422055519283451165879820813522566113935157557618372507517976933017724632679310877847787017757714400205887043427330424928495451741032167916437648668896619788603500857059648036903604193734206980771533182282728990958524645033314521090454696702078708224657569268373223598369284507342346300463500897128886033573085729753180133943118305250915362188064505894410237)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [69794999740409627498753726189624783993816627358241,6008056057982337230305426889172928379478578140935933274702,3050428136091370625695794997847,658573108305156260400954346303379627886815133409389157,502932032605588156948687462,2525689064472805861821340199528,696981374021653717518251031100181190552180,2535609509748563508813944892021,85080734133502651802055275002784918135,733405280514921124886145211180365525360882401209887607,85080409327713050205361769213288131450,20771415989786255937234159414193025,28162535931352711781764364554245568478073724979567584613636081751555189699,3733781910583041524623105076164,279557502960389980726667779759994857162364185296932898722051995491271618735065,2525703573353618755830309891034,69727061674469419608708086821050296090318960995271924045491109091200010783539444099960463638690671602,3451292827882626377511558691805837316223646103914901866185087981890559]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 37614774040443727780185292731586075577257142857769316116322078841646226541253687776075081207009309049346403400476022968427832605949842954503090868828109645482938861166426811520062934399919445967842479303806067523728752341626574603194660108878311137860685627420663381760592835965179449289016244142567047306121749460747084106150991228680150210208855435535113470358359826269487212149555250958228342249270488778533419379046104331657352043911989120041265332439584758928283213572947790512208974589218653253382812993596371816716319848471418623654675170529522130634682955888564535905509892742718659353044160737904557242609320851066406311452270921380160976284001737009494484747838824060498516318118208800415236149049833600379679471714895281479335838977539392635606590162633754368851004568691924003638090641288995970000928604302812141139364064971238629335640363352761427653861104870815912892556214700840437569621871732072205106761000187819950296360000642689520732234261736625427755685308405129046198489046205559632613929347213697365347818146333862356764049304906342860405575104104357599928167832322618191789013455175586131530085276649368306989189847374494286504114917790796884598972823848871470270478802641091213574833517454933805188797364090002170736558165549168660756606877029483206326411010345942277314414649450845233238074371953449853238001327837533414364550160023072711599750855279146160708211428813441671947603640614520684794310892739149620578180805659842557517056694584680482216531502364687429260719434297610889212166912544090791639124635656378420216655040571136194534279519559269600578971554666000362969263325427124117318321853661300226943641950329825425645242379568190198561297042815799293948147597969334374517495086936741337534329645212780235052603053035161357122761848205972666243445599681665346716057161519232392023343541972348578805882937518471270339971244096759966611203132765656349518129084644834070852589635950492406817781330561470039769175995371325737552552794434036061870956360303616663201178206895104887161218998786141342502846295319771194601759855164736131529704801357509771697012900289653424412111953696521657497632999082961259803040981427888861880758534414113816727706656631890359522416701453741419088079492940607728567449177762981196017532350266650072583987079940010028179048878101202437285396308376921240381005634474823315449421106331077786527926309160671355500686350297483678225169819349977688173345223399572612079129127941261786722064078501369304337518600438257075675068020405591966647649783827792633144369681698573233042381992531204575176759673399559888029823655286505108342512673033097038091156347433802109262335350128792186984319429095738029028117892281373878612509074984106426604630096785059186257748689985004324999937499270324106868051171278094670354726724)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230707494349641416322652271065731562796001221479442864083878094988502431312934,230707494080038657235666286645962875280297116389255749671219935244281400405055,2535609513880561791650951244867,2535609513438380735317409573971,4053699314449919100,265995560126508718927523004,3437809561731836819353493646827848645367634511250630548592500934847741,169497097697633707674127224990917897479,3437809561731836831368133544207978662276296306945390231939115804405175,3437809561731836819395146755783889230622159236125420664162802429210079,15209739850620408682285936955627833637412154857,308313424697795897379827179,5397281291516832871669747691206351211077643758,51426750325289554556605490342553611529070194730952969750916604,4597092206138484108418184483341386375331659487450241982528068732464639]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3273734489322396405941298303923490445401469486756243634542557877209950625609449977321475853297713644176104328416768219580813615181349139740299897760892163282825833811333853106701071091390307565864010578597329959773003077672888479662110236091395233456125014660563947707977589698745090439874974656490441507766716711065961083378822936479636482577806049805944925885801166252776518383417326306257515705478556706636246273492253270893886420861979480971186968387385347529036703379605029503384849820232813952193899339453512243040690420202207044766576155919968611103668690798656101376031780494859098160363615334098746341948646455480743826485276107629283271742748565899765273943283120216799079918627024409287543792646591104722410216258349796845139942324688189157136956934108452667804847442028703261437860244266893268441900386257408427005147423824540786498729934346054017571004307065686183634320297159626707781134728329298841767780151089286444026899575757163104639643724642633203767127582732740109486411854103429510926538886927201166401057040456839878849286372849756542398701769315854295040992102117927632750110073037734961587320396603526022355086695481994871072798945724983688975452321616083783023061549470801528478082057957225331893206665596782749523580526222820594186411534288267598953939118926433488604633709600801641038931433624990248513845518739527117710251928652162308192830920045762123536542001462734191482311934949587644859209152474254519975689710344497677260919042796786947239945176440761813084097057163267526990090920167767488998186796356081046429703251201333019820029788408190955759868386190284001912558209324616686780385400970761758612543508249674975212492602311998326007048243056508988267499329139023557903278422890500947825389735306437011901961816285790813668044185038745753773573905175229564705109230364128035287013477119807448650607946734504717231490357237686980030920597959890405443562081772426815539984776293883840417588432348844835959288641304286037864897487863246554861806607044007812627894567908920563248485768129490626644153646201607761787318621090716288787309214236858391263880837547954867233123914998978376347167491735263963238961050623514050006529523034881050173648990619416421265695003678987655619224202981968734166279785360149381939413303729222407636756441764476038794322213553208421374543112741048890064232136016323065489601495769782917513366442838403549165394620683368883033747470115228834070911061874387185654856308657977147047866938405685834863342355827407421259007370241553915376856025337777558000684887123418459869053961578529610970726693596187244031382743369840839609543618692967823781327134748685428959687375558104886246621558566518952727687318166684625994743067990710659863301627559852158685365397049418160783015422957267774733127936248422644819714373195474832855037)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3525801946881099906468214353521,309513495017317664118583115,51227354376243620226756977040552794364894490377747805941936068,20771713134086034446171294494175174,35274444560822589337544,2416730996873926539914798477283,3603145814046978030,2003732131537542069766782277191750594867184,3723878398533872664346716024817,309520579431803472500273139,419654487516093361741367385221179887197774110301405342085196951551]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 194669758052161439774787033425436211480498562064184741177061809189798990672036876463052604168770294241006892974793829083013659288847691852360823632970543365474742575373066147094443235119644739738101447987298029307504576480728168053765386852613241364760355412819745899695905472317083235902909970272117669545122063458938567095431706653443380234319359506745689405532880156891975111836088227706963093793937410826335183032847677472954422090493412838302934245418394188083976449508370856012190955057385146231766580910436954137348338304088378765519212429677593355870933127695068981287681361179525146540447222313420450020728782696625152698515519675849961544976377344359205285586393217406771960693904237391901198221073303457933404766820402654295076189784285793890253154846414437601676921092431048481677213833176500393312781612025802069907026396182394388137895304732709877989919883988675912567376372336287439899363284231571499966088988808050005263611620117294680044696321529663927687836898076468286114760745183782084642713727868853844462569547062793569466296453371559557851268517106796892146126616743367118218315741851820167122522106090903003215151390503005598836440530688093767193390008414662336537147870748824697070876031806014815072550577533139864281944661487476976923924388867114106421714799839113114467837186931375495764945584152128455033588134426960769085224531759143607280197672428364922563537438343590168507336606143358311312044359582542080760056222830589388059483560125163507799516271392519981671466059384615272505816595590581025901149248364981757644708068927543798593334880182418564888609409887934186597835401521093809768708677804868085365751058951259791447691430219546955987966469119498679231357804135789233219693361742491801476224951965017199796139511426907138973408231923952654132203342800753186883610398144023475884057876488491174494840288478532647817124312994573109443269942620920299092433809826437968576364362627803754849152750474434463576319801918680305104682754731796326297016440148749298190740013133408473127703989198173333308058432835021829287527075724439050580631122416271018835962313265328226818963305992989116994684460301019033640264399883128403997082068462542240536977313446355538786372163329509308067706493765021948581376197199068213530572010763924745532600774103291257547755752143454420958625368656911902844568949759363298429579140367534623428147422473688667566437108203164717500695714504588829557923171747430206095575295764983087815019551499598098554291520835023654475895278534829211186497669594922125362970073630620036984749254130172237273399356691387504748163002447732168223277236575672594846177901108808633596315387853737332827836437133172562023471546440839787020991505878850264296467429204851767069785036953561256371198443596393870813702698747576964)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37635916048028336599045,143573987109859426783292477270082629640,6253339157256301297211545048895590272580446433878126768143,3260969004756774928,295005056854177621121871896,37635663806857926160410,37635807867068273143835,6277865081356184566142751337950961747344009166211897372709,20771713134083672740419935598293034,36011359356102146699315,2228553225847157128276899803188,261158970827684766871892031,5517630535909938083198826454054554396179700623822472261711,261154690570570116933529682,252570844993723508733944868938359681109,11374605215990840502853081248421217295131258971,2535592584787088904004961874018,85080409327709419738482046385229803623,401548312415811247080607864284368102296393698409285124031525302378,275160580959274943604685319674408874171,137392573279148135108542838493700581331660932133064,1388501613280131897320932769589265196331213,3451292826074526781696164640812936020648164560457623720621585278841138,146889511369394916912506330647872024897,20771713129248412454085742837117256,754355902382684385412054052418853101335654373309690295,15482480807717672524053730647633880435937986560039717806663050038051477830959863312841,2525686645587860659281306333644,2525686645587860679074663117261,2810389112850198990,231612340889211072662130382104036242893998543444127729918680515375170230301182,34536232504509975474687]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 12717282448940595030852528428758412228836063906749716914859029852175340069909510068487478565461971279119712941017339280992657875216762914292344516775309197102567778911024755943521399471177455736513269450208502258636488182875123929855540769130027079411313601190276483309410239558538668358602324602632452542749645230631292914602584608198160479545269965734411288356948839277431981841046469798255627901107738534823272790078128429214503659000730161432771799431544937779841303669821268211039311513683414886321491211651188971646054173885447004179123490301359595029132571358294929350016948104240821266440008060384688527912662851152310505165360155671571129581032359687308443322306605928346676896671107726785622996090633818855735645579671316786254823800553165387401399123931945269890509809383300800778591279067973939817962971000657212179183498771191400716171021989844346710161609594983425369676177761151166486523247199300566749179110973063336925135549267445500025104103415802432470433996472138696319405537034914703621597700838308222380674878572488528171087318949272914073188251943111716203177574317667881603197872647781888700558650807978724911249965854322771991582087510183753727675240090253047414982802062861456008005914446736459839170076322490027507560373964811806027155975131407717495950408521096589699704649098997597494401899275655064069828795588442660284352321983020242789116687506446610189675153782029793573181032067441137104145467412610226991651644543397941657794372018340292381924325111873600335869056723771484295728606074892371780773751163147168516089203029916520349338372520025614909964603788994547167447290024832782501023296037123496312387108383186024942654407477966590114898131443603520118436038392377166782033197841775030132764769237253060205912974603626917285579462097457986584008197317152943204112037557258165511330691622153884944807361708602958968452182044063175055075642394099260957827135372851635237092917252971792697165988628452359004686746978533395631093413495860434738857449756604115410747378714295837422179571997036216564367038834315933765627972825196266160128155871436060088002588284185817038586351884500394360741179787390055634040630152314989613162691086114434056488270956529179177207836641929308198918517366069847496734027183715106521546110498443897929444545316216813316243115916931898786242054716296397093949231071527394975605087460051258208532484046102683968336348577106934317689469223214626366264447699361930110238053535456679735361607217652937292469520249483913004064701574669327847775147612544601760039461504115468740187275305349656197219231830487380175159752332008823644275007191185465406877738199217176534272327556927457296047349265396874388278905499108088160911701113323134701218880832719153375196131109597469891614541871799000084386074626375869189482731995689494769438275280446508283886278645423728158183075142283412525241411676141434585688)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [1393966071437825365387176421834016080835081,3773395991840173693419877052938,3377386961038708142478320349727,957895584603745436556448337924702371460187154923106904,308311358410295443220345433,27585225991437814761618774327341659,170161873994446093104884662605880504928,35569538438201992590008,37635880019229707383482,3333000207026238147,295011697790203145453449926,3763492480381300689676313408202,4100212171066924124448875197131,4594197233455870670,309522645683371894986715885,58441194852920746947310,162181069709958823165982806009686143727,2416724947079145512409830961913,84369642360467171517422278235083732143950259862784110381314825,295011108016880720856888153,295010370147117771401081692,2535609512847940792173610349407,250569863037253999955964889059222500192,3773381483992360453135567303525,3451292826074526781696160938851111468880247261378103608904664968475496,309520136169443359844512618,170161873717110042143558576968635265903,308311358410288846150579056,89161234958932730654191904971425666479394146497395,37635699906023689302901,231612340633086641805602563556846762908563786363087410943211755710540897465252,698965875376703725099501635355764144760163920109895402913549754899995988037705887979137380540851707648839101843842465623541192618458336888301277955045340159]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 114536364917953188371638162133540631297260760425687463537055243480210710508499728178339076398694993450894376542410690648619601953287129066129421637223551589633640579710376335402103225765650758489635017147360192856243887393108898690728650693497253700602085782490945566238976363467275313717633159856647354147880089673125380258182724696855595117668921362839070796954878157737310431712071435748319343637800420652728590446543295930478724241069750267141276434956259790997406663648763082231869137955104061107632442401460023547229900969542870392232251198036250986907196546746224136817107657990218767099991905769875917864290778824936863682895687694176858562879185246582061629424369771536109069549935333878463022562592169318938724665866201773274472768627433969323073718269257550658955131554119140594435606152016061459054107809015656735117821805004617261067552162609685107521013004615570304375700578032258455028742920382456504515566803419447574862814786633149005111643113116804435664836116499677600190104138085373562138919577197257625957568870378787279467412612698113175613416575761906473417585761361866994802951328185996079649066487406189968222406186162372845033470093664018170382669719687178267688543254940468805814445365241815722242472532891065209536423785972148761155742047165111470651038341966263474275267327445914450956010693938241664626196214058624089252020105423484090956138535112321726956192368513673135914922038492175330569269676639066459816881794071097115600710109657859551521075545444041998533816586872844165745830979448372941463090036989613481895124202029279168483210385616815687906502748833476924799111921644410190788932337699674660651919634897141801338394557091824628569784814656716602680201360011306366026905404868598889519967798599674798022315640493024654998717213088543595728589040750758465245927764180096702575069996485943785810986471048957320970962535752911784824466075865501623675587472514423901811831331401224964249643981165847774472843621460013593853359144789289672021681555293945212374395757064368533468391320179848481788069492253134528351957976772271525956423363385919160965014604709127518737793877630964218048452141338416344932472970822829407866891293793819934632430195191155168099775476462378695455097739132791174969109506730678057410837078116376501565195508032508471354872953893665208392271001146727866189803667762910731368942132794625621317997591099302899932717869775586269061620259974568019399843815641210764432984019729084483520285382097710131565136703871201838719106428080364090752523465600303159535093930566130470989163112668545284949294190641234901068761109390446982812848114722551607585920690827160799604322713360405024600393444652391416391254227532403394800119188249525651976065308077131550917091778868734396353032946343241995541820234442819722123786047158733135339097985529226401916521290040603255619172436920170030097752487133593493224177924)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [28272990799936128412753033696434847273188405621952136186958251246418539551,1393966071762264641311226637231107669406773,851195968728356029918745833635527076819940068127436036501059882410747612594981020477772010773523518862516,231612340902691044990658322485218754323949921151202612807425831638596612928877,1694941262541294137778036811794543428655733824962286702581507686694883030549368039485504370175]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1072550075874091705882771209965127365024505274369393533838168284373398718564420141953155444026626849329141774561462679275429893493995922777973986562040927461863757170277720006405376534302955854297460111797017584922351639317400830396795914594617785813100558496831536762869791804060058659836704993317258940428983895594424714834749191871376512665602597423151902351041642432333984035799112330801457290423643479929534609801440770601537876764474955345484674304419106301666369259803517705012451268873452848340305835961177741653092003968161667176761762271495871622121673003051653679049056667754042281428594168250839683094566311691841537206869587756698761703198253201761268634733533506178685847696138689671877795522794884972849378075842137226422494088074291153492124481938256271244379474655088532673137163526364300049574659926368607583849993814900177329687583004891607884834453288405505725317145987519523308681424049355659675990067583384576853777374386610278872683281932923951405421273871350791852356878271382838231389530034083095047289091738232774275230740599070170350373697047645166587246732234913249472202624302385598046961823256780609638274122927546598811078933855504625095846606287036903659415246517434069333632592147041083874685745423564625105596197224650447010382541740392344203608250967333291352371829857978253587884220682202521890905497379908276955908160663788577878069237692406017404118011280025960934683198700595587409767202474084295990059207745089776098710691204426782472401286434835108241141068839807151257143878259304485648435758364014841271522924618866390267793208975079413149659799915859161780415443948635240883128685055123983274904088653849791830066785021030899545404472628973170632585307306015975901164766829904013430508026775914584071099231045053457948780248184633905283077387551695534142814168531070771921222075858459425678940123480130969162299596466780031288500211497219021602645313768880235333511427891637706373429874932866184786191302520828152811585231968185795200795361327393547013063589629837418391419493987627980663416670511582815184132923106725849484432727846381688760896266081354247866951558076653564082025436058638071002973349234446508469525709276701997778193083195746964361886588374063163079673249963584397723201691876088908837878774172799366010169705002804244913792412340352764096359907218102270407615709053777225877834785770131444017261932566913011701775248592831406580396611567654873898795241747003625743187474359549849991482716315906301210698938942685477298439413046607240562803775907253988956129044513288258200515780239059403510540211285401720226418321833614062334115935453081981984375444343420946010098908340309012988285264786246261343195267041929499187643762558097539604303061211578378762766566165484)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3451292822257828175383426738852147679025499404904717639804487379072568,28883300214535773545686455465162305,275160580959274942571667651546674280006,3367337157157936372267916506773,272039155990419852456081047,3525801946881099906468215404201,28272990832848027952940248454432574160948729571113938107296152437590734716,3763488852275532122107911190397,28272990799936128633453333438084157384705318131564650247445334698265556902,309521760077484973330577320,11419370059878419667034321145006927511662147503,1290433822012900027748731151259301368969136,51428123614926781509029203792264161010735777383937746469369785,4697656368816818272226964950766834389118371371210408950899790622830406917281227635310267356606813835840600063]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 83356493457558439350055774969335374858968915763573876758767573135861410093933998807708007585498021850964049159843403439361615700399498093826807242853936534137581590782301595733262876422416101279394105253808626387735385951438015682350708882065104049117094252311041125394038122560419974590313957817457598937597107772476655057628995875538730968978081889728413989083772457207673597205078333730633225464755437041456672310300855973796164197843832531910140534230387185619431542850780375919577352641436705808944902769586693732870775361306905474650511541225271884537555888570880672202101854315218897378261029358691817936120197308777734480980998775201007915850415932703151766076714170817925881636069389487989992813841352050439304357994987472969874056699855035348123290877567102237590356221297197148946843925017301082905371852470701194997773770402284772014266254342298208631961176222725026667625641106762394909683268648637111996733959646944099218366616970026227786311083803797836316249907867137597647526154171195464001240366951934257407144105077037960270530530967685831849993896393431223836658478512885080509942760968146131140909246100029024687448587001607633302974666969217226433222520155954695161765103760477663619863428129201430683554456670930094179617836066829197691664688703500334197745733023347241746115124846792981421330531447183601938273923140279510927034708974834381288326351945546943919602958539449137171585120424673342685867478770975147829449623836949693996454826022918539875171724149938280362927523473429059331649767005697565661086864888474930871400706500517961739812470421985548805598893636841801964928738607055895771281114972918490431621809276282902898002669473353542111668719822632790399678212646779739472080013812920402590423395108823814863843649148515267172631655429758305937561517205230440210684011170192504154563212976392856527954249681512205793444455703819305137934372116254597144289361588958753453919814766638689609982748991972230127654862644785041861354690456092503082474968656937457448157459935404717958165196215508961507947016840265805719678766810675532937155951793290583349372356900657105522215952262241344131687310474413467617128733180623315219252348567831301809603318745648379323596851282137511087663504551647260498431718893974566817098802813386519309725336223884091323716332933921597794922814433131127743984574291164782826596794751065031195906841123755463491619155550256294849795851981716852570596076717896285488815964980025424796653103891120500007475112134611628132846741725332072469815299351112579438534610751364964142676908641175895931113828050030263438270686922486643251976945510568492204222923970590294414362347983704604101159483905482112635814339737370400394124398089056557220106485525205655765478809205760368959694223407517634031867545499169608470428956552441141733078392832049692423635536)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [421300393342020040936791551979176974296336496805081354606353725507,691195078513733810633897800689387654422647931349475066992523032653,24849252798051391402430733434810026820240289156637865527998672242705840213,3437763483385798708210850668308948026550430435853717503047351960483984,5517630546505467858773873305299802242476332641660117858459,14571684293200659119877708805882746191464482668682168041326107619091194648868511955120,28383014327474626359926215703578631837383802446812216981799127402475043006,28162252819000807674735863520031307650242872389238123904663575684999952618,673538883778155733933437276586771028418717333881501935,3397354828373543553939303439249015820029286486966197521197041328994570,3289483775309614729994954834429863721736191543440146367595242311432473,2416677796463207175065404619038,252568654493521373645191966818897377571,272041074794409155326163237,236615970878133726837543396001729263911,696981374021653712680776631060791145675049,6032575989925596563787872934822920513817188802872757762473,696981374021534866810227721660724198390189,1245234846323363366353826460863619618834997039046113725,2179001774795802811204803115457,2254113484646190218856530814700524784466373,28162414590201150358682651142829263954482908858126488499601004856854329832,230704402057230438548372830498456709936276206755828287271037184789454273886719]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1310956512413919893759598481140157193515648076426590058300103691185631017766807323751390245630987014007266891923159542122338193233405121578968302487749585617216285967824010330160778743127439575238462248375218320276088429278194244802818039807770219391129029308468697518527251458021801377123335052632915348453736403046557507202111719494500016429100944916945247176182455504617407734483410138793014907071264978594517642355245881666471483975797349077376178623931904951553708864667680574462246646489522202435893093731921685591299741925455033806034623639832607253552903580020857338903852199134796596758001957959138786891245900665504286403676660483796432641930959593397616614079529069976895972768253176047317106002380565287353878575569536145303413478608005864460654069083992945681144409990188262886506039981400602264239249053146877577377386029612557561555703992414966870121781388784312660766354959546758217965965080276422716072945314954571521957376247601037942139562278821872510263574524472669229566389654481193711072799878419525144838312794318375157759275886019894607515944845531263646576373249770454645301289118294307811358590952223459991581471776983471014848058491517189002491112507347869477113679602744630128230725509307319911160802759927968524320040477114846097879910683286208166010751470151453003025167608423975093607820321166449847111061897857126867383548269034946554854819263467451430455435185782997036720924928258766126921746662598980280754883750495191696801149769001506328964975405418670600277769878218019321830565298334637281507033179022173917695487475057169408135748102952741559327877967644227032470804378150363386730189053991270788400982776580707379357546792179929271810284109609703332925756371237571761946714705585363901814960077913704722945080503561472669768006314505596343042555860055710333125893406420614578331792341601202087066033746155644360257121162659629413462879660004331117823032939585323402560495872834446800296071958217432500508538075761176144800413652762415686011992612587598506099687103882511687168683659538364324775337995510593980801342404165683186504788628245030961759153706649501876574741249667325199395864361989761197518320291809809623532710253605761590279437050876100028651878081157652636340488153119619633344436534916214322580459184290003634182129491499963381359245797132496921456171637353723949253081650846831581093092494069942861834730439418782558715615692112725759878786277303841435423618899409702795445840663498343601269753695084249481497040899225131385377832207513769898463227920137105032637240288122625481626694300413193499692935086958743633692746276242844209686540014439297329609039511955115839484588854249821628832617460374242357288407351181530039740773578297055553272042114485367256682283071091643142584875444870133570182126307313953042334504291683355120654593870565723516380)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2047282292328552606456527005912323101604439,308309292032646025866492505,16950417572040057576789808327208887007385369200,3621195402294606449,661566263658693110365322996757351424641196974902491782,327668424522504,2684411477176924938,261151591571659518334745355,265991279761195515935079185,265991279527001735822719762,17850105204286952136353837123189524,1039000259016229631735865695609485988991017416063448734953078528591970534584054167084936084268,29856974738309073029393002677156729,295010369138117904313531267,696981374021623998492318399273165942963080,3437784876753069934907625383518555040073100078873813061132246984047582,127827129220007209756102225497732961129563135812839291244565685926166908293967355758918628,1889942222118124795939106535602590785489021516562098128660774454402950875043740658,121361441368284760179981868211060458244477491385560257163802440380618493284369613308705781,5517630546507028910937770448919709742755418026965536488440,20690415101969077588891134687362047]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 344520406023554186805126798544346965660532543427321793066774962177133896734654810977233948410293783340530351242181855424634315583015386380776267880654305985667248529470541572119397837141682909017603449587689779342940571996634365833283801834695130365233677191287753162519693984112059001624771011913246117422394470126265149530389821595860107192067708330230445966693624824456169756002983820430164414781966626656874692400671553873856022447524689548990484235505771813383572417817344959782402017187979593986115289439347023208482152452023478437668624230973897894308966551970689866296452058163942231487196510048807980475755665533940605389738632103720308136639160349792884948507987423977256299966589917648328628851564869833748591684782092585090277213427404816167194918403473814596727008882684631408420724958136544074059958081936864015450424498279405548346437665832812406493440558057337913384128642798592075280677622721766121135975435316369178612145183329464757437391128210837485195916521337807680620494794452865198407379477579180169793578754639323579758763655757819047105758047032754405114546057402609761262979640785853649511903120812678285859351545384657747177329552423347752939447928412943217401841675925217652750494667328947979017365535842074166759782594798921437689484996470661164713319029609984961547167146822195155760353201558160841352384075926431949334007662550775372648806493554111630687166217937058616681517390679821699092326802718678433469654925014084628282791071929395858063051121652550569450247020880938328941313667951896787518849364483590549007844856124270636541589276824507680924848887946947139396668324335279519824623982739129578059258971249115815064393944486106084892618715740343492647816770485048089268398876161076756053763389550587085739761061178727123970937192747863672164281830646319123590599432413684152932729882098871315569326294349265452984991962433693541403732245795200919607339095713743226326622343077071872500633439262230009127675141857390705910222867629163549312145210524568720395446202421113739304699261388515807777959102422475647656700025627969066758333906452997998501525554239172202351724901813215546796519612719155940767858834255590488318118439475841553257471398202396714253662710227104390696932448664784693512137527234547884306309137929506438838065028585026780465118794431335987285783432823533558985983500170552822844671533194414751392508635262709581249921356871178023457565678286296681716848283144569620556080064821448603894040457326164901772395706550529503416373983489184383953781916650984721765485785148649468329162533866177448967364898242200713982914892630638270712231303763035394972837746488066216640354956975410588633721896915168282964342908320370668861698925331217425238033074567094511435207068918647246968704512077388762837007560667443561391590763280462559453361735165)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2525685437252084528058115996672,20690543876752105810274801710054402,36602664210315654479013,281711595204945775912860840,3050424501049752422387882278289,299847991454552811915328914,265987294813891301225676179,28162333698840808611620012731361018415536286708561265932077601732495031806,3397062228162568364347141930495]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 179770612986344414945741035609771716367071454910612122452473672143396701622607192028092335425946082066642108385403463902021819548860340938119557156970499952906971112049963743125876060960540551194549621719830163228068639694809936592988841193152412035679384283374390479457115039574867544479293227675224944377621631772539142247976265739221789451901373828118533365867924672601707222557464878363374520092078009961299002895545919946071264011332118144723668760756034839280434582963282451214368446606723033631193596544268664765157793332557729314868225367805297438779312225568291277632911500692611943211866443995130450134566751399973474960468842790808843055517945382666459014595779380662090367050198004594001691883710309407314664958561812003953912285683891673518407910246288947421944779043719609786525707698701018576363223071118352500724347891376386288379736051288307268961090635361878129880856690065712473238987210279515178844615640469060947953880412724247571454189421433451385817144281230446598947252239835304485201903765764898322868468543351321749306716843521480824870751635898948077778254598487270278071952771022559376209949263086869463598310433293371417923244308721482141759983929296257474271307985576212457018176421470948060702549649215816451391472854993791646460388647090666478776603395635679019908942609303364663530172841887037013944597951627245344038700122101390995123078266909099619752361323624639365779326536192683737706537107861611763375550443626619454551582262448045034126594346661025447165479397803601448941551341864864789993471375717278176133341942312429052962152345672042364717383514745502241564725574722277375065517591539950037226654299539213413782799485355260189011895890000810321020045471765530874768116535925679647056515131469730430505670647542066310952626758641016707708782611282785364009680554608104953105637551124746983345783997862165418937420018923054112808494822389149639390873501800529418337470774433562331633478928601376944394336906070947129210275905375373550033693192964558296027118914350885278728390020605509618538034174883229722009944123149637333417457154640540483969780511357706214896772007472858949386465974560212531180489458387002112504646039448691007911181700282287317301906585049005414982394344458503634729598433723604731059768325721433516431257977602511929973030719539160715605433102957982981376601490413902159635688655583746318288856144689996251456223108396094153300864706132752029021079531782430284122259797039133355710414442774844837303051405581913105217248182751245019259872954399418279452900466133771430041741001464522198662878241217593617605752201134300025504128887484213794005793767506527822828391472310462293492998351521510172856494923868037103157429290979229825290054541761704299151492968)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [297428516934256610372697819,419651474041354784540301056127173398820823401258085986308230102871,1026790477939190596678750709684280771176835573017127174743261572878495465917156630560224984973,1889930461431921910103519100936098356832606053062857604054610405568750483914506190,3033359346262265276325026778815631175548426245217297892426172941254641,3405101791461588978,13738544065498457930364320006780606677332410359,2228560484715800064346817085433,33588908380309975719363027238043643,3723965442225992714942181818366,332092512813055]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 162717328330982340785579989471855101082613546444425453210201690088258867324344917057790764365157275932576697889876467090451067413716044233052283066223481616836177926677104575612343128199720471313838209809177509564568020456317728051459592984979257584843415117880105589692960120480976299752733221354172811639829668848789972712533619600445531508309490047237321910095288428541848712178056458885660473269261483990433013450170622720943491867291769820531471621839395405104375434256571259440471497778960376438811062474998622026918270675947224440254304013573643006054434253094160851865963874018600234417180599934600916258397781117669484983315608729784972269175868627922736184900888540761598378185176021564107283108607468804358001285651519418544425790300754403999588476373312748482625228982262237282083514335574248981511096489150177185322673864231885731122592043072726486932882403725151109765402608266243535308492425650981280254391393545133359680350732704104261925359425100818289692422386804328594494606485336736632796893597021514769308247183488260501573793817746877609471083985129288802924691393448829179233378577547862758495560908865237737986945635008737245034503494704423874050402413269697463693471639924679517774195488829560303096293926735911006855523277889220776976228297429241163726800823138312698270492580714375323791552456679396997082360497462143559342122873874833198694553267504731046238433428675023006776945032788616968928645404590966640279067283385077595751925442389588654196175342408695534200739742939428501630750910259244192852114141256106624897134232109513884631543706704381048899658764496967192957847150698766343104982761620997256605386387253668001254585043782487956313187592490679185115063423862895300281887680826688063569918804181820445472925631465592374730947109783495444552001632829569565723580244323794613564826147482760734645820372036005307138722536527173797043489949665409062962778785683886962912132514065219542868116546573190538423619452506519447284969651381851751548767046122169294320758451611199614923113426812695202609709172437819746929984375948295888272155439630995052312617896086987083826952049675238075087311420770271950738596275021070498507143629811891516650742402564502898889975952020069585291766404610583591032252128669582352260657117727902747118729622740329425462728047062734625850746587948945509614047293690646544139364822548925023238960653259770866145896419832493021491107587656580556819612443546403099939599169942435450191837886483596556455318362395935287080934743766589456664800069789741541129494722129035687182980828550027339393998244429302268446733687180727034350403985001736284248349871291264093503882315678938585389451964618346566997255420039032818736538313695339553426251590727484935634991738236313386495764542352035349)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [433248119996416,419648862644433228820462011468863905990265507287274644404453916677,37192869922289237246097,37192617700917553021075,272040188702045547884986602,10385792154261403776670171677901036,51226667791294145119441244495245020756115202884909589109817808,4100324601611032283322517438931,3723878398533872701730648801749,308309292032646041974292951,22828249414113858933189874522154375869058925385621001154954956709738652340750005715429,230704402043743882996240450589004468167796476570750807632951791355008443892222,3109930256892462812176023634431]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 23172668320051005415288262104114907012265052291317823469863446358391780842570069253078212466719209100156067838827345457694815135294666957371406276564108189222363674834791711583732080540750845688129874770463756646216007665095720396739686014625638503158579480585534812193271678015054832267664657728584577855127752453231419781328126248347760009542748498423730847181849865213306688475234438510833674438070945367253454397405785051319847171238352204978250478449870352119858114507372981179240747695615885958829502880020946437896163329676592397054454076163168184688713518779155216324055682656070983823811145822974527713777909035231465682838241918062552601305261098220756156017014865990656540167492488745044815839396894738426672034555281673405931465080688823638901002939673789478600974449821026373656106443050716760204450115179145040887710913064246399879837398517700508714891444285566654088977038031621610319146745636541378599698166739653009016882645831238798992715181453382006764138428491384596487276596358365388457228848327743306405800046947357490851171322280198407627032995545671899211781212501048344777973633051999641468913809989196201356780582385434049418004317798994617086779485830005881626364268865035182468980829425439428920262129874644595088066008609215529619382138267827524637414879330703998207435713368466850120963198392424374838857529610235845471022264725107768374495755300016331017801029077980635078476783844025698039477261926129525573990747190635401730849013651202511232141747532488324005532515583401964531480438107324844672081307621988865175955669741092570907778211607687323283308143664558643615963238346403317246993609637426044939155869387891730000243427222801931657700033596694591462753977591457946508638596848490127905873956396536250421311708830518151769490129999881237289259572645138495699275475059494545432098894841485679742684519558145474752478918557651617820821268248384104362172513198622639700684582817464430282826773680833779167080914057586934138096425883587119177598195166194171339747890647547752350688135547713510244780977579323936901244860120605113039649131003739436479459721832054936628967510572858279712512694291578596205523597985566127858976511339885759524039279390779651218693625278581775940471960641634698701104315885083624001418616938630126578046590946336841223002892801417700079880411675244399912660044619379165669286022271371569751593592464598870090042752689444303542360413810914232303354741234694679665379177502101024357865606758669530106247192161464612760918628669178684564420618202706115103986352238610046884234350979875568377323545509227090527220588303681234011257706788306212457741458730409757699378060880605034966551621260179126369251792494536962423236692907818569600298750821659968241091558531943804165496474597356423107562267236797834790438350332388959868567596)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [208709485307637860243042913879870751232,230706168944738427942861768994999489235563568188690187233319934841512196719235,35569466310229545763493,419648862546344500388701481144115130966931790680226290733087343584,464029343237089,464016995140578,3801475731665142755,36011575443127452582886,3909335605877949417,3909313611885724652,295010368921859365391844335,3909388382436475890,3909388382434509813,3909388385120895992,481642735682553,3909335605878342652,4017487970317321214,3873427771511030783]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 48064108978883605251996871517314300485372354868878606458793229985072037728820911915556037016602032728248415315207078674033623891639982017965542983521463473560096916306129106723750429387373881919047127372036299290308286823880289266311293053676965945325623042797370212915615734018529769435819906879485239284313810510461932449841540940472970163202006013191605651561713418876287264108411166327799348237042416109642980658458944928183729034471995864665390938115657861362279929437484278764830226074008646444146780151248464256184139908756817999656904400343746018728539240828068482607505320564160339656726086029521770858965356073735995302327897558734920972281092397235245013133125952195024489256517793389816399577093870064972565429641178798064120921434215761987126914974758943990763396608599733213582972972482816576326286235773488849446320724736363738168588784758215688373487554526077851439566772556061415530703298925724369509972940855873740576922256291220560412874774794877384700489253138913274759371625678771434797727331438173027564990359710261460689130584372632572406340526079605293742472591773096490096693662910189907510470560937874436266297194897766483833738744545978928263529280372834670010565466835941837444822740022245701233243636110428891858230401505015982964766894068036373061625197396013662418826092062862713627909759127677033076065925228627850433865853342022463661972697084627130451790447418918591562254155039466512343923389269101853396423901003696402528480777616070132612030410505707665603675827302935049192470793275830568981882783203052187110003897745928141129394936095455012571286220004033322976346301922333786376506338155280093886205517879149712664339191234262637962370040425404489321062610599892523184177237488582632086455814814400235895665674416234773779578799887631829016811636582650521915727704099954204039864989680805344835270670876592568700888533950028594516480733143918007408340139883040911049546059004119072920993988848129591117123587332324827777692142174472183100058976456343618673414401321727418339031508622642162525460674875357793760120121074656262648619261063098400917356200079080333953988142894625507643333589549101742304691026429955471212313126064521810812338344321527085067241449546738632792936068384059982606010710139490409758732180766393928709291672288383090305482941870539428908892022635686373472328677905199884799546432537741873752344096354099118756847960051187246780584484609930408962667431578521946275384975078225939111654337054813904469866600657414927305305551285273028542460726234382319532727963997923519454279076774838936784126131530009416714766593310561718478225248199090903882868246945788881811888488394846292578311419245999470551937099488432667778815509489991758290384064182381614575745494137533494475761652100916228177569629486866456183733267430165865535860573709537432)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2720464469087765505,543190959211523,3909313615106950149,3909335605876376584,4017688096197526537,3549128999011894283,30108635386924524422158,45941003082534824581178125067225321126249069977924755244946827766250226705,327677014590483,398126569092080755105112301590342537817009448424719382,538792912634904,464029343171609,538793987556378,4197618765567116317,3332927621004280862,3909388381899211807,3909388382436082721,3909388378676413475,295010370038993982719673380,295010370147111172987044901,261158675986180504375542822,309521317409705596817261607,253900693057180352771146792,3404994012745974827,551988125058093,309521021829217316309451824,309521021829358071515530289,393660598142002,2792522055609631796,3404848873453012022,3404862071351166009,3404848875600495676,3404994012746761278,26861179837974454256705,26861179837989486838852,340889142707269,464034445018182,3188794843964261448,1822441184408178196353467171915,3404994014356587598,4629973125887444049,3404994014357374036,4629964329794421847,4629973128034927705,227298716170479831587112029,2900529283439936608,2900529283439543395,4630107279459370084,1584749446703605406305039697000,2900458905031951467,3332927624225506413,3332804475701970030,3404862067592545392,3188689285478368370,3404862069740029045,3333066162691523703,2416674169685748197033971172474,3333066177724302460,3333066162690606206,3332927624226423937,26946952265777174287394178221043242105471112512988070345986029307413283975,4629977526081438858,3404862071350641805,3404994014357570704,3404862071351428243,4629977526083011734,4629977527155180697,4629977527156229276,4629977523933955230,4629977523935003808,543192569824417,543192570938530,551988661929124,543220756858021,3441027209423045800,222465965343991384744150185,261155133526670053709989034,295005647204097173703247019,27747218096864454395052,295005056800169633320158381,37783111678449780802734,309521317409705588227327151,229723652944902799149253808,20771604159083880686265386021045427,309517479982482315373724852,309521907705524752689808565,309521907705524744099873974,309517775202462693835424951,309517775202445088764478648,309517775130387494726550713,37783219778036588037306,309521907741557939702285499,309521907741557948292220092,309513052187373504032687293,309513052259448690256659646,309513052259448694551626943,309513052259431098070615232,309512757039468324679861441,3404994008987878596,3981597723841152197,3404994011135362247,3405128185109562568,3405128180814595273,3404835679313478860,265987294922175630145373389,265991427100947726281360590,212794558642941571084338383,265991427100947728428844240,251482546378114711788471505,262354761052225871796815062,17525487604537522976166258582242520,267204780931709796950394075,267204780931648221076178142,30108635455098540311776,552017923556577,552013628589282,552013628654819,552017923622116,552017921393893,4522104459341284582,285334240503034159461450983,4269929250501969128,4269929247278515434,4269929250499740908,4305958048057804014,4233759698275681519,295012584026615990945006832,4630221644776752369,4269863279804302579,4269685155697149173,4269863279802074359,4269863276580848889,286545526587043738820199677,4269924866682537214,286549955228785302863791361,4269775323435255042,286549955228785302861956357,286549955228758911361664264,4269801711714321673,4305962459794523402,3188794838594635021,2540322667446682894,3188794843963344144,2179001769039697793960267760915,2468265085219915029,3765255598414251288,3765220414042162458,3765255604856702237,2139341748600321390945778550049,3693261764239574307,2900458905031689510,24794892297952102761768,24794892297952102499626,24795396701117885367596,24795396701117885105454,24795396632935279281457,223678138114762767284749620,281713661005989285024941367,281713661005989281802798394,280502669871779273676965179,309520136601859309996361020,251482546378114710714729789,280502669871783671723476286,2540322671742043455,3693261792425690432,3693261768534934850,30107626648766975493444,3981522957050463557,2540126954376938824,30107626648766975100234,135596509685301224903184765609305326926,223678138114762764062606673,26861179736819384501588,280501489100014571170841941,297428516826132819005359446,481642737190231,3981663682461058393,3981663689977644379,3981663682459223389,3981663689975416159,3945494157615580513,3945494137751356771,4017692479480087909,4017692487533479271,4017692487533151593,285334240503047360043435370,285332469507516692287604075,227304030166014491901707628,4143764709392565613,34386910944130993800561,214005550966207418919863668,33945342142012089976182,3134881389465748856,230931693140550125918078331,3711348761387058556,288967807336567059718849917,4215751927169664382,269622632606906276981491073,269622632606972247679157636,309520136673969689182356869,309520136673916904034289030,3134819809297483144,1709724839472539217797954163102001209886090,2416686261009979831313793172876,3188924607005869453,23761586234516103382414,228505427714204695943628179,538793986377108,3981454772028720534,3981632903649838488,4630239236962796953,3981454775249946010,3981454775251781021,538793985328542,262354761052225875019613603,262354761052221473750304168,262354760872077488655484333,538792911586735,538783247910320,4414040056906139057,4413934498418935218,249912469606897051128860797345250067891,327677015377333,327677014459831,327661982074297,30830738376838321070445464707155386,340888605836731,3981393199377565117,267204779508510738827101633,3981632892912420291,3981659301863245252,4630186457182520773,3981632903652066759,3981632896133645769,4017696910007616970,4017696907860133323,3981632896135480781,3909309213839214032,3909335605341078995,3909388385120830934,3909388385120437721,3909388381897639388,464035518760413,3981659314748147166,4629946733313410529,4629973121592477155,4629977519638988262,4629964329795470825,4629964325499454956,4629973125888493039,4629973128035976688,3909335605339506162,3909335602118280692,3909388385118864887,3765255604858537466,3765464512067814908,3765460114021303806,4341929691678000639]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 236515245927593523852502077206214101014816153762664249489655414110028343023328941211164315163459434667408046093650050681064542657540592703981340500660880288202556560667330655332676475145465019788169028209081729403159172118001474618610452541970262559253288350040215536257774021123537130525255281593642274620369828555260663415993752087210677509524762893343059688510895627837054057843670751706679207203095649092810500686722970984252778696630660428586281560092964518110352937256690525216484571505879857140835267182513884756342669291722667918615386361075574159494111411860277662760113116075453667520689265821063133104286484530522970296179486104996678142199517317024322361520458125104208198113655652453974265999490133569098796687601367852467699857437619218227914788697784074916640451192253030528671780483237398905140094607584821912158480128061135011237863092059889659041659749200272306496129266633484704425398459436052464747543821127775251023252509497433758430242119004073812785262706132540892463688629500726304412311478525051862637981231138889755575687274983632875984742442622379532813459850130883624397761216152669999173421461454974475163677948910088446686962087801809675725419389370782412198921292808166825336276998456680743924443595896907386290257841901537963367813016481017687831800381029593428962943696806952965833320031244139700318194787204292678268205361127341949864796564509636205373474735781792536379909952015294294794791257221891257365909806770929437501229944900386821991458815687126127103173364072025505875906182758813430388493822408581254843239253928714405722046424426185043823779221295046520961984670855767904860365347176966631646798636778298739673152725795783307621495787091583885981226239592580295686655621912387844405377147059358926453782439318396060544838785817354341687565215414498765553096592565934213078803813852028872453704735050095813178956210962562658305893418863839149766975586770593106262141959657996854461614607702218601371792761908163510088595367773138397215580103565614219415845420344465752018505669639964704315307619987036487069219476871539090748660934110008488705534513010588013375143705005517910428376583041445665822517470874704478635797217044597320653344113530286942511003874223704972182628266337101189668705990106304039092926010703238493529438438838743363321271992947743032157103361319375555783663438758090574898689785384676995349107359446218147962037693721442772244653443427546381992848112174035672459350636962260899073613025984885916093276434123873025489010956228932479819679281319909713989842805542445100380202614441507361767595112784396610069584055707922707504506464993244451228784482354337567598160027211654112682827992161223125374324990835465681136056479100075850061151410437275623913591974167137226997983117799796897119798979838529709883250866391247363704897681552901596600216693347083913153561286026177600274254112467221429103425664129297956350558326480950358621733331301857790210468911980453617432504749466162103985000266050187967840258391845916748034155040748581401507799704015826291469489730992295986944562061457933052400648953481970592019762074475844953449018016533732801887697310087144020119189375908236277066924928102264583408025710980178353280961749280729082328547094053733633224118799145100888817369093255620217017400945789750286320430644234509528393327549019213128091583255345578296673982699798745022715265669506169049710772205537122589217394705835553270207800796625676517842560550393384076066934530094806784494786133822775820176234494501961728108750107054809809423807752739673746536581009804155748775809242775598438894535254981093260352006093149263530345831901819083433352815088738892845216797449897657909037749653809713734687482986365909480492908676929803561694697513330251533538004633935620031699984252525771166053877382438860229629)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3765460118317057536,3765460114019468802,32173914188804359439877,4197726519855433223,4197862859297277449,4197832090420266506,4197814485347747339,4197862857148483085,4197862859295966735,4197726517706638865,4197726519854122515,4269924875272472084,4197788097068680725,543207871759894,543207871956503,4450033669553014296,543220755547673,543220756661786,3981536154948093467,310712679785004512639501856,310712679712929322119513637,28188912916191249417771,3909531332636329516,3332995813542217261,3441165780369032750,3333035376365028912,3333035391398725170,3333035376365946420,4630116081994843701,3909531336394425910,4630107283754337847,265991427100934532141827640,265991426992848141084935737,285334240503047353600984634,285334240394947768404559419,2900529273776129596,2900529283439806013,3333052994590623294,2900379739120748097,2900529272702125636,2900458903957947975,3441156977833559624,3296967015181076042,2468265085220177483,2468130931916424782,3909456565845640783,393660597945936,402469310056017,402469307434578,309520136673969680592422483,309519841453954130643535444,3765460118314436182,37783183744840985626199,3188911412866336344,2972668238117619289,3080825021809444442,3044796222642996827,3044796200899724892,3044796222643258973,4215745300034668127,4215751927169205856,288967807336567059718391393,252695900208876776013219428,3044734633616623206,3188920201175385704,3044734620731459178,3188920201174730348,3188920188288910958,3188920188289828464,3765464516363568754,3765464512065980020,3765319387536967285,3765398552374167158,3765464516360947320,4269872090124404345,4017688111767111290,4305962468384458363,4017666091201021565,4017688109082429054,4017648513778927231,4017666099254085249,4017666099254412931,4450082058265380484,3188858635233543813,144901349133823219849134191889670358665,3188933395314919051,3441156982128526988,3188933382428444302,3188933382429361808,3441152570391807634,3441152553748612756,4161763684406019734,4161781306925729431,35274102256442300450456,3441134978205763226,4305931677227501211,3441126189897172636,3441134961562568350,4305949251964782240,4305958076243986081,4305958076243527330,4305958061211141795,4305826106662471332,4305896475406648998,4305949273708054183,2139414284150363155545570821801,12982267467400806311717228552013483,2079920626715704056644019046061,1584734937823747352389596235441,33945288105411482240691,297427630913880183925655221,288960574339203587943450297,261158970269240612908385980,1862017788374426322114429470399,309521021829217317921048258,2139411874859382312565744092868,227302258882196275537266375,279293744088092273029695177,19797097653767791632988659221415627,222468621639056402794038990,227299897410698060177753810,227304324917506126621853397,253896560878381844193494744,261153657138559822728283868,297429992673582371053258463,178940503226575527728793315,215210638998255837792585447,222468621639056406016050922,2139341748600753815682359772910,2139339328978659500904604518130,214000090081355298722170613,261148049256180663871883001,143569605772624238988365413941470873341,280502668286327467560158977,23761730499256014096130,166828499292906827820227497280958908163,143567333845580147722294597092966450954,2060181287704068120257170523916,17526062023222714032383129681839886,261158970233207414619784977,227305210361248067991783188,2179035627817570763241108293399,6007684863965195240802549576754259834619010565812435175194,733359968745751372168279957798705982312488815460239132,295009779653006064391702302,5296681772118077889846973316702874849295248828204732008225,19960307770096206695849335431415587,32616077380309752792869,571738715348881167388466147784695184427165194318923558,32470161141624292919080,295010370038774063212283691,19797810808792143845019493331158830,261158969818808070590875439,28041321078955369514803,287757109908769475543451446,20771623968550035493797628031813432,2535598631334360073257549317946,2535603468218824695829374125883,20771663611648611601989458031822653,37767556009301620366090350662058609150776882346545521549788996,114901268664105979441937213367970510007060960775071105563710416845006415480649,20771623995127216659456479262951247,193440528647535644902180692,295010368723722972020098903,288967954964510066754930520,1393954106114065040293544507804626042177372,2367204931050850553443844573021,35273904049691459274590,295005056259511152869820255,208704292347160039917607896424129578849,295010370146974803480037219,20771544684762912596447036462614376,30506893262560675186602127021328233,32616077380309752792939,6277850110828690433699075037393116337434977442547296257904,34536322565486465271666,34536232504485276043124,286533720436622982919669622,86603829616421097645305627977798080501811306645367,10571228424746867775851237815301226152680114041,2178967919116730649118830905213,261147459050506075830667135,1214212565989171578701220453029909023639425,4522067079435601794,34684058707055683258246,8519837540881466072062855913547922577394648967,2535552680641041085551484880779,2535552680641041085551486453647,309520136169463166354868112,1393950783449644545547652123200559959689108,2139382852079341359376980789143,9946829340583293572720397951166971528392525721,265991427100947724402313114,2535567196014765604528758212510,2157001441731687857568393309115791497512711514621212517635908968794018,4449939106989623203,298632867258570470497601446,20771663582629964478425108410550184,309521021757291681923483561,2535603467923100116571523139500,2198842661361722366229431207856,20771604179638571621174652308572083,163513948826649093879038051512514004918,309517479477901026290976699,11596609377322719030504063046916631594005408181759828532462652388850317143564208981982,2535523666421370264075031693282,37044827386399963760613,309521907543375366842173414,309517479982480116350470119,3765442532842063848,4269801719767418857,35273453658931121899499,2535588959633141468272687073264,252679664696085744502949874,309516888839801699788670965,421292557091237093685654570967537665662614987669772546870136162296,5296606933003422810524276393689255945904849469949901686779,13738544065495780246155582180547462574132316157,34683860383725737658367]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 36078547706318414233314696230656620895044178061373624557826675549443984484540154342124024416707186920991200141102695494864877589348261701611193405982857011117372539037302203320181299894799416493413086371475207220605779842402886638191053783417460183844561228939015356568611845946905152832325942361852689404886585701685983050639334675404122052038804269759614713056874828069871519527273604257860147698988620074607515904087298599451019920329454255281796715898084619282899231816716784865947900987535209267410447062221247347869582550770472507780327711183880336123513124620808742668170160003641060242971573368098884993983583791718908566934856926299301622617960271500948961613791557372387263637252995867046513083955150129565590351298700371814110758385839529440426179526408250894049056259636798348804311026472981867955213394227514467761488713096909424327010157764990388574374741743876161516514907881089021927704676660803961585164270154164180775786469954915403047852714115910541197275808921825498195832480234420604163533921754559902493335624786857693757318998790509642521370874257275390529804531316515656439934383191764998692730341228865894216600378599519065864405203674995669833406890881731625087166356008567808471799448349292775112436466641182195552284134685848305632440945683863755009504646029651170445409606107422119147217662778386752253092237395267748625687389852158156103727339844283486158589756946912232267505634160898440145866742938642191850530287007075945436712954493525664541990188282551841977494959040211518763440105936547018928000370649803001644075493740840926181966060073284780677084409920617776903418195632233045675260119427671729720735092576260624584005851306436210254258333830928506311335587802382253267051480013399150467460003530693443254147171709921761254755187293081702470517435804113891187568283736633405314323524638817357130393346483979562911232662919403185941001129935676961006740243238351524775612144007520094792552495697294633816642462788891448335708123011251475703833007831471618194788842184868362437421470265050235725948450004382864259890933237406643384200529368746082967466891710089404512856636525266607477430130110476904234171189373952695554551238856697565405510628730555129638125111514661615441962356990004664111872275016922856454764847606569030732406377417733553182347887195483340504903040894677514842039125385111241983327768786760302440484227944082818192136304523735981964078575091665572267815666587014153618114091716356911147617696496177145925017796513757842361586039069855526818177524980644264188813221088869969217012751499568519323003430829725177702099490237374652491820137314120987636033780926231731776154235624000586449875981957867092787083244909750435774079179379721923275114545167966037743181844015209720981923194157460482198983828679179743816822970759557339305782104207548638856804314759917872411504180036292725156409400805971678545918990058474201673281185735452633415654207482263159308657889618004707593996476287987094837764247007064473972825691225759486490926122716648434656015577559121611712616357721612645157138840814780262710881099171295923363596739840829450733251402307111459557978343986928148945927857341304855669343749877624047609802377244588412926361231938178564936733675958928358088905656658367781684062782303710880726054305357174999661028044285748408727995029132853240669012102754621937368636223041825222850456105268077079906406247507084593404707010751745381217024307973041428146414128847551976126751077280725836513289819548958060638829628549547322400053812867135787566196288637692666825636860763300164714246844020236490005853462577466905390084531307074486428933822461)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [34683860315545277483008,32617572777710674954243,261155133094205713235593222,43390417008346893982460232855936387034606067576101852892252169,208704292347160039917607896423324272651,33945288105411483813901,43390417008346893982487464749886032606094247871345816311580699,631592686645868510870641731507772452508926736569878556,332092513110045,340888606001182,2337443590205144230533671569439,287123064924724094276169424281807767586,13738544073474069125600190647202798552849467428,29856974723800044570442618959874085,281706577618392367849556007,10385831768338971542009828029909034,19148654818123022965204587353262127,2535598631332954807236491757690,16877005108871725987103547402504405,3723878399419406515654096603476,3141197484412541467732938613634659276124357938466025109510499502016910,2297877871589615669211180845455,17850550866327872476104103329417620,1393940811561922637386066330777558029453720,2535588955499953958034035722653,28272559412813666203430626646399243256119907851497635069469020749298420152,69999466669288429859337805921317694192856962820342130952124836097497755348141676614798654033189685728,315251826608820290352899408944913418105486893977677671170480276518160831715467048341796119037271540432014322403396093,20771346650620711256391693993134591]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 282666385719826935311969764571716140798181669368839869286846392326551321986862173247162940507812127230561411584988765715985982683631321349544204389433054712766764214064882005428892940022313679040358028497080067395051875855243845977922054445217553835160138043853092860615117036083826649450882468296609215521843802706148598990287821907551493702417204460912568349278797453885112967645220254267590199478393656938277329685494868473075158425205515349676096702205304829698679145830338774227319571933770756356676032886872999182915528432651055085716068448026397958535660271566963724859645205427270335215042113534711209897406471911914953525030678814386105683714184986138560379110418591886202926412504462060008409151850235824780044388507169145317469419984606130245293656339285354176799506249234397251589085010740676646750423992933007960935725413281087023440720620732662423584184740887897473149598303251126538993222181149289664864779167216464354450358978618886206128037047028651419547407225761315142784258311502702137754281183300130016961039076338370852376277643315336198830451893915139689830722507870909399883866065997478637470157132462621962765911917178395978359880486945086703089472505063618533561713465811019406423053099888393244737639005380546430625602138851843160166777446374444376523026169353236073160606906649746215358183668592417528237466055169450688141633886649188537049776514785808167446163295867820428010108241462319020329037750715895500322508734567118422028848906656873602472510779877992572752971775936928247372814767433738197450864681227464297297700046108908426727832674964379538328808120571655496878333005988720692021805785463130999573312907129014849389348454939385327542417346260856396062889403399412371227540999014766363489271684420842386891108715132557052387011539723826207688000212419401985213642508009635797784115193587265740245636099242719282735634201073283723412372037098908103522951901844013813176838243063204776297687900077286034408972085638244578101034085187881480999579248356968982281021448195564157326842579007234607510953994561582051819183913927495345294767221525930851059936696228012698522961635857761263577435943942132694083606739802760694712037346253978612009432352169873691280930392530742407462160117872508143207230683617244781631420463267329049667497001405725404450420902314564036926930921547970570714757373146738943787713494747208341288214657876143455489313841742937497963774343496795113628856200610343324475448412566900950848188740075153492226920029090895851771982835235702146555827798997803604662226198066944174619266698207962920315619749427985689496865142027043616370150557824111002428858190934274358531100714578742666574309876072327447496288740073024157072432440370453238632013157988039115077358328911171360611332734184118272100185579257820907988529535381552042524174164750513129952454334002582091931515690407036776423120572853419567384474444915676700654163010305009296350088002755370256)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2060145021258005555851467180596,36454964027177931065911,696981374021505145368362236227499430136377,6277724386609967177909765338104595199871036449278501866073,3733781919438541619676507982446,3451235226183308672337691137426723255010545662116809365962721608878753,5026887717811026371453207316910801529587915351250522229412,696981374021534855929304634939154931469009,38368784734734338002407988626715050107700676155770435785280257,2254113484646101083546334440602290145610501,2535528504486714880682568469254,1203363411144443282389293368076417704151819,227302996751809671010339597,4215789310565010190,309517479045548845933939483,2535530924107241687664913042221,1393954103679779698685740509165739033643849,303475654573278418782079818,1393950118429958826380440399029102621772622,26717821779985223325297274879233334112510584875865887664655243,28272734580043910396509627626033931266906820861898132164807171977498479568,1257898213499792208667982187473,231608585624659432030928120801711135045611813374282861287446203349407199546349,315253630766616362755715270680626994129115904498907318495466913024909267032495068997274628581796938386097199837760498,15543204033797725490566473307275037520647529521562558759528420845740214024507535281151]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 10415640824338236402731598970219828330369671143852302243808232134923008453628204789617170131339543479282526755526142672712699537940138282345862450049049832743926492401325359075895043909146301390579345534801271695911065736811463225163746879039178463945024143779537713297014199507706191305774256334192674795005444110513582850509832412714928551306621984571288164979376143491886389190879479752510424452652625171810423020479708753043754477067803955431236386553592747669675875692902004045526568343762511684639001729327775265255625945018464681254195277599953970494244605169614687650940405865289702733606031967052048691977755889351936665220875055093504869657700326572093218237688829202536349102255416478908030599675683725001822911221710483268417454777385283538347323210551612078176190678211794652827615642670977330087851752938995173390539504407338643929723233654938595281176363687638554450177020332867057105784492229597232863460800582160487037691020018671226440476470770407026477408317661093762580142491639635061860899841543955895221397742794809256563245547571376657296749550841659741336132771766865693272522750012203988386999722367909158613317966084010962981863821836345643510200552077794916677744242111557017308709915092272505322528420437255538934929987455054829970053434793920487594488536342297982393546544506860434579089431662437750393693614231718342261541395555005338502702578776942430892538414429774661685985111488175852586736193001111922021875892183631670101359650586898042509581924661547499283198889715561332094813717944945042279909348508670945864629213131888382904786019216886510621128267457480483512852793567894963124997244890215619101306495641079477361497874182672758623558113625030867407342368096935514657635491473434832995005784340191252193995376763552609514354657713627306699471172897551380528520070597674302468266659019467916226396932927345408902852436561905096447055775710695814347251755862405748339829269312157539100305554312753665370784370287374681218177180927665028701522294892510716471086440285806050075828448055157785562089461215730416695514298228837857357322183162680420787220477786064406294972466791991684024111928104072693587805259203183988978741259534352737036593033597097578158589219719899122425369812341682562436365380328115380409556034012933929447284980512018787073069287183576430459047001387450815373710915080349342563764363031948957706503078198395424824923692786498646806822874767704377865303521559720199448578074238177873059905620023253112549891946211953243126507950919056638924010548687989003801903790044051551108115985009078982317046526956309441099237826072377180854065170630769951318525004972718879801148256734419039524564997880082096443087052468838350308373412356016181299364070979449092664293021480750916531161293587172749998470776361802178352743681734264997075240057590746439588180254549833410285361024280565)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [133899181367607039001096189925446599433761906213289861527566486954063763229841,1393962748367885433997987246779476648938681,166215245851082694262954048243866015127543327727558047317201407487]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 649517672194133627129516768255068396750891619077302558281240543194964689191728118507783457274320895183739398605976057409380274744268134918564498642120473252500341815669762759618585826106919450256738177579378103666450460671689507270120103729669905865586001764455453122436488764686299371042227925105927137330606569106424192566785389870363355573632840791031166259793481533212485995898285937683083823417768399647564514049994059458416371266626929863525674592593985886820713398931195291682660127534826279165721787290515924533773027096064355384802552444839907295355231065533245335301284691150958614740714123784974921974858789928376599056348814973284562539119151145776816178557811259936405577032605188262305577324123885308633045751733031707947837854331388388776271653245013560597530266373536497587791288085472158102020135311787662623472566192392111101914693043040508629265148445314921153232867536853289342564169425472876017082991315903662964992985730509544514879345533549883331896107332563917880479470341518361803560754619239965958432504903194696399665361477644739381599921156589087725483055452867442051823772568778707574436337935580547506861657313258000665388025180782221830226880203464527950327786612617139479426750615541262696848310622861855792057989167865283923696783199128252593521806887262730738459844372831815095568504878976462045690332418735151770570859045638834820627087641781211435072329845994313902970174630710191089465128967553585104036448009677250796019286239388949732794992173228772873223597640444153714417862370472078137082927486138598828932085093069838615810887936558892756838236489574727002089718258908273471786172241240447957236684256260653340441164409681404524664759696764275435723087829996495236723065411291951372299719681099686306918975329521532268402367097179810173768196635825012948419995816360266133032422204610990937114685832967622456016513674989746194460868305444444413830044390915330813166253362975485049864417713574186782841380534488966683828399802931369024885046081924912158248478125226629796383636877711559140048549366123180751505771892344855741735389146216235580114312567936276317542654937981459678403757345480278507980123143452668757632058180720031129313085651617689020501691064275247271459489223238793475282021048599077920578893143600825860289887937988691581922768256625734455966921204251984033081918748070408604687557562310671978515333046697085307227200780088751201035263680320732193716727214245104773044106490054863563757456510550153828948940141977429555158714224762019249530995400034211101444189961232292243433955656800002886688716265968966598975074834859272313956722781328926242944122636260843150275790591186603973939200408579185721500245199831407244944676241393099834864913318596337528493993723612737317924707101)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [10304702164991035805320445764062724,3783299521305050677263940308485,295012730825764712262684204,253228318989209752806616308317693300276,1862077027363117149589393526360,227304325025605711818477146,93507940110418423715537309397350212915059126111189510126034123250652506697230262901558909,20289897918545874224374531881327350913581675437595364513959604,267203747914057069894880950,18743006656268116523824427928145605,122302606976210525231227183333777133384,215211524946524076824612682,62868275123024976572206926,3763492480381300654491941326675,335712661284277749999379424431065803723865180465899363525709680473,42186385556473070173842299791113701361237303738508622487280076151966551898,2149291208982562845188321857372,3525789856442185996880531574629,114633658214,113022586727,2476794179509905154725133547675770534328365023246998982515,2476175091301586310109243395956,3733781915305984538622388883318,288967364398536516628860791,157523903292698228546997120399262109562,20771049441046023515519247469793167,261155131941134673973366688,2979278173391800984924296421545794382868763103072459522164450656407473,28382960256172373445377121180826311427389819529775167741644446711744188360,263574018381736817709797331,24406246783261597209930187948063394124002103300507701480502540873555398634,250273620558495683493515248,388382869592138900493233702926734412887165722818803001014880849913,127329137805758076694359413108793777825020896659365353601990545968517450353483616595759103]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1094683435461501116143101282881346752624991161630241698959659687851656170489937870241169160548021309155822521432412322046112739454717860220934725496079069528724068179214310981355385921160373909976523128486097156299066667842833399422363765827285056018195716059165784678484560254747636100346795194791566875826395409568273621772291305836938123708308284575832142921454729355509922645130579163269881278828950931854840014485724853122061278835476102720665834535200380858644559389870803979975153113962363647514071880916484186132789724706601746342849181015753811844161934201196762990740660531705270692200712078787005742502252656154353873612721869080458504561564159988499773807424963965935524135319434204223138362038318881050642068655249336248146423569595156441063767607791606501934761979298778674392651301497108768161500178493423937590192985966768418967381755384255466359279151688986660238005352965542046484332951326163479533488693981607515453822309964735059185037236284902323897382312453727470672060262134916151814459191844636079294834045202827802317591463528422682060068397388619696729520994139871463365626853966571989850342230288351991169151884292507001228500075431175577823314556968656098086779733967942596601651576338511623406626666940216578012723194057805847631333582190705636173668811192444437627311830344739433940954401720615613836713366042640027440012724958997444176059597416297945402349671146424489218479974293507244368667416351751687620270749123212320680072082837167105463435996137795112569114286689357841273816093067141268821914058613117019471150342972103134388293992154730733023477162805025541522622202261195085733389082241271585109814162063163542345429363237371592281626969135565123255952095630377315601726249972265814570863190669426075870218848850821397275715159872231507019314003156198413157571132701201618146978740208229211898558159814021620601664461680665081237135360862897060320944807514062744060660566456974586855909240531587045484427852468442008664495835955644123867892988869622028337167583436796303537711400475228153428163572576548598620964442902517838111886379263225198828490698907725267427279207503042968935886425177552841767376138137302894752684774186474962426240746479622970239030626504901038450775684031339820122200600896397046261337657165873514534311503662771850901602563479020929888182505441990472887485025542041941129344046764447096686435007845482447226721246209868663944297121838649245152820034074081989642138874161815717525769849370121197477101492196385166239440278223726947158200134406593208160917811148048956476175324762541535332023305167728202475694308006404039931964360001109235639132619781319247300363206157483727930586587304166825626719851009342085173754965271578048484037383885898158542526181546217555398029168279473082864738898107743741659944209509691705006688696466922284440645737421932241350208870626142910593207779938411537487670077730244257876694039933862662406687975524669482755824979364983716355213004356632868403417215780393880946)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2535528504485741876639500750873,20771524928510009045533165497110554,24910016480193859176022469128139822086395489195990842914000989,288967364488604090190811257,19482031767178800025740,227297536119247087384547470,282921259344760264836665546,253228318989209753544558128860113293515,843988009397500809115655253593214241558752,383170293335498164294934427589270824533823187444224233,185962304875214828637735859492425238539939501506459454229874626933,1862006906713001397262152913270,218872396021638949480835243143572248639594218819131051496846807548,3119763660248158960297195819519]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 78345147829852467612587189582304815500810420134739777476656801361811276501866234835677303200623392887106236857621622620949547174320233574272376976367829533500406748353952576202538199194392652302749387543166297384351053728488938769680336615059719651951042405059829607726246542107044364209712167249549138605588492137369772534114798875546975561375581842167818490654891176158721287699160604563738306021732808962454279871286329723531653941539995507552927016119102389911993313449853748413399236111006958932314069312093143432555470184595430929284120347707174758071726311790622723715081611107878318617669375201048456935142566044028354926959591021609798373405491469909058191022597625311492405351881164806361350613057096844928028376336283133590329377938358368182847605253846659062158311708918349552737010944970923995392805187273866655392078432389536994712286603833663727046693562423044706747631933962055124230345673659491751320142689966510862119496330192878043603833491782239877714311593077529099899910851009274870971683084592389363817775684746373949084709522691764870217436302161283324633017640414449662250002051818351527707360846429106462600937627730907447864233243525973914147726371770462857940194059284677584700903913865330681598704076071765967823405171497430783220149209259335809455849285323356368330422372623172304539339606343328258413417062553033583330075291884335555003072974091459491668773302393509233846225827237393768109484357179194321624599217424704598986575228615173689069548644918483104590899443820642799991491882541768145237620250756683741685699406898352053663342095193945861781403402146935124097878314687128895283826775088879276283533059731439583108414528468595009425192542643555949297316721092809072270857477200965598387976416687846020492771322948207310505985039801535941090193395554314567499360426387472815357300163743600527240535300987002848890704307162870073749994552423977483161831567784178116211089457864790291688249494979878522302372377617136679026783654040522902788508158645661132987904738207341482691416670718187998000782954724664279459142172245453080355260899767146849055871757952499872778427253334113465095015283575441905693945328971906181888369127757970653152783154187626393320202318827623289270668817361105416159918342484676224269698865741515016615297542270099533818392919368960559136287345580894928073611183798887738972816157321182911920226502163549261101918229077456812390991119967215602779542137793677340823847596663884880625817835408824900800311389592664841610427782337117775741738496442722861730014316550913020376378013690834956918259450639257564823542748105000304281786824551853848323959155947424672425748950253960504604511777729507709455540983189374450831711408512551866518179269414536594138093697585530404449083227228073481585842210611223293459796629416300353965991596696329630397533683792057413980633934894012729)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080734133473633745173506402570392163,20289897918545874224341863444631476890348689864929671481807490,2476800171302224181895723890994440753046025707385811784324,24307414713596737822694233343511886110449663073322295600763700,207357680769936017467660344654100081267094786024158867295075193653,2188925842863928054217504740151,261155132914114527249060675,210644873235032918539131172603745792027705837386640455460089647987,212295199244070907663043947314899747995050576556148691023698219895,170158709047117440191325819968521393018,3783299521305122734864689222534,421269456621232052784534841394126626083159791068286180556068246478,9714441356889366074038090586678746976924116485696567459007339866016223124917992969174,218872396070723709599473631939572513970283279595355857364189336554,80392224977023064193799267565642874972431320896494,156669933669956543068467684581663819940741067649303489246151555874123652637493778742531071]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 987749595334142504229229197491521011932350944845231467808628920529093099343496204716482152948292824930214628404045756241379472690193059962866127214982589875537036906115898147931305591102570452302901465313565509662338510697313782899043693345155974415193403532225844189333860470279212662752585764026976877946778242693228402993594335680725210460802614510978694319523891339756649825652232027621502490781798137548586606423468598049822402133177074691592186349445294880308075934914022065570701322976960461752345726381158035064523294737647611769912695053010462685096821999990076746777826346301315596296448107125116043375411973955093586588383713916002173703188320224298087042532732461015521221915061914168268545339888855391552166324222532630869825772512983268438203893710609704244933196403248869066560599112871035251751385837325346380840770704618807004758477040189142202277336688815383410882099554751774443316743855930123122616942150981197910972801517930464278687928970653063169501136786195431720443655062086230267325015638920578769311549631986871256725082808834414475990771411206865791265477941681946887778302930340521196888996082085442932668955009129163072206106943792817262037774000662480258307157321674723587867394329199104704166541932715593532799968622440353312079701208420147423870716574064346786132124549093109760819273541674693084902316991630214286326115083583687241759953343501170547262812734851015104997965649000446507661073647180951303238660379812039315337836395001207448475573559128870278375263845392137774382745320114230342702064926573668403249452215939510581533592764409657537414513136312548509054465332776398086362620049636034857220232022391428378751579335569929518298738697428652439614685863392838365730374383139339941301511547357073580970873409851635003079694291916864094899252920634782595214265377581449672390318606210864028971511260675712417748493274714203443204040871768637265326246046914891662498349856142832006530618720801109313771411160512952975442384466055213614089919162470776170487055737506857888969865487046482054494424994344616611817802610417262419927889382950602582007964137086258332210865653790089703529582231029841997090898610229158879859460092686833088644214643829257467118556844427836531159979078416624437951539780677880348944629413346931847670617202485309281418501227449359306016895699971373144485856839796902605241357063248691583277949326524845435447886504047880594308074015808083449685355584152594488943004612197015044978520327728083850863860916621927779086973718698025614674173373604087123097480943996212604137512175508400999798215734224006661220148089374831873550393782861795183450227470945280575581815842925166283014910165323560620374676463086478763857885180296599535361960266403743527659625914011546112730282295191101568250720798295505823620720604471968053026358889)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2476794179509905122056696851801747301342792357553966830646,33913100087572523981766689873876024,85080733846266708632088552369308718145,2476803164457354335565477682916167234418506346380407231554,17850540996659252407963183596753988,1897333009977386536073950129128628927311738791253652496220185363645088007360500818,146231631844632595875175642670782010452,1548975216868278385250414073999132543927898930089336302494059086941482773549044865,1393962747637243261255917841398660347647107,9947330288072729101806140964998766930301015181,19229903306032594525466783772103910,80427056746302973590760540080161871117,13694426387326490942523892724761305913353893839473064016870970614930888036,19392330962053210693746513795274092,227316080436576925349198844478668723565,1023675710514405512932405553099498145338740,227316080436576925349198844478668723576,1007320886982410251457752455051406848185723,11419272027979552773917489687886957117475050879,15543107656779789011440883256775445525646711666639842069658886681542549353776439416215,28272748125848273807635271583947741143110650416893882802470575653998450115,127329138042925598455859685590153903269776512064302732788256373284546309341933816397321707,766327430658261055674761381043055210028668619351643631,22828686673088093007177678950055549953510415126109271977510485956026894032612763719167]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 23384650785842078034597637015008455851023138713805679621013204340416495482758759088963247253291293161426567006014442089330615669343472116250199854981843478660972273327692514589043159868541666596072457127158061273125438127732365275175142995851645966920102156440586177260443206158166979419149548367284388537114886857449916951971284149533486162219990158905047669863064422457170130817395446335053197389935122940087527261396185060397123459525270006571740820908576432337231140694912587147216421361575686661843688495846252869758267655089527369203913483787239214348674127293817623579005122818179434899424585286931245603913441535738572710365890376256558376847797498905609532165260910341225933125473484776743789500648172315762189063811569078715597077501621616660741321335329631876688643993895961187932979000285811401884572422070237149839932714376292200723979505087681924403535273334294465246986150575024594974639794373795284413398673535319987706376834201157760879602598721304102517701892355241586482112866400947769418346352026977898867048117077067446863235497492908194339096779476840383636324793440679118176541726303235615462680433373308727705620411747528993721916909200642472364836108395591125446122942693710184583799647332768602192213329946759411262528367414577248778296089294763272343883243599711788706503322046556434394794422977061091838323877711797425905371333182589505303307787044349798692604280185004300896375589178943383980292524093936354859066464011705737432973146202804648626556530042853379742289481793445044580359074002514482338341601704791908756956706049697592003199069622341151877958400075588993495986691321010707705422074567104506517654397893163491964703707131985133443238481656111368350269432792317453558083170745872717937674143290536871771009555354838932002695559949392670659397317227010960319760067812857543956789541308603030658627293121356567404518312261315744359654900869751256018564704028079930259199499713505507355208719655723075772383103832619539934388083873322631695834908461034458693817797964854228691729503111825969602275090739712993125974127004201195564779404023198971843380987014282762629842379491512212906574478334184231146603777566771330675881130822176084105453433615787972185598898877501913660130402988248549406367196478923861836064937611428661628429095315452804518795434339549907891262508868890754382458047524639470155342694738899570146761116247156710950571376731657442158324898747264613922043367555700933281774396219507794516541435065410229471376527721521039702246036447319459305779274581244066280718881261071991621167209811501738220090937989082390760805614255261745246158595492059806736571020737173303120355380760646850105564533326129130388094345233018061294061896248585577998923536044750594586627562281924113213478780653861597569421771014306638756307698422772649909243184913804772967901477266771881432617)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1399324177723679848062619240578382918735438,20770772142470139824442782507390592,1393918876865766270613911727824380323845771,288959394504172196780889740,2367161405736433252528250476173,766334008129285576809480287614196562318130034286057111,170161143778169461150926210684360349337,93547078051767582522187787124387058048439151384222,421296576741541313209083568463366148923004082764665133620974737073,11154516328549484571337474078207347454084888317639737180990933494304757513,30506011840789780536712614140761867,137388290844547119432824893310978871421217138431765,114900826682712343190705063712750905581857949151049056018361544802303496836892,18012364437589522808855196717831966,309521317247553995839919904,83750451204794063178276191465131005739,658863765047480833564429114803056401864493,3006297359428807280444208164933766326904842123569551540798898956130164,309521907597321788165478263,25953572505344592733751932872049119048728967849831345794488006145509054392,170160169994700918288914852595117217723,20771505051339579931934955896985534,29856974733472189069180194777520063,134469569977220532463045815274796621343597138565061,69996228926852528109876715609278856400620930781691936145493307412419238243271988091265504270591612927]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1286245988565064317529931893820933067558760384496100317825583085989986850407319161988136658536536249552353700917244771704147645767845415863079001018008298757955751229183816191361960931867571375405239523774077094389970610144561796135577836736953376280111489641528493754829965556079856893024023866764809282746302260978267546317411395453873199135680425759372944121382072076237912240141680540408613569959936490590856332084169729646232632461394736128109864786288451724348807458372201352281546008271549264181255307835092417443846736569024076890357613568204753020688326903386812703059179931318862167230349163891596485734159442164370367253916107628501901789434562456693981165973008528744212843493363974213529081622890871962195104434364709181180495155320883114860523277098259945175819578295409292927672388581322616131760752786393951354108781159285805737453632191272211349131435182373851051577866683745419390806274896465191674296854327823117546419162211026564975293402698109324900657074438473492801680072631840805991731133624917410950982548937758835328030251891493391569744239946854600930988296303263881208835424162906191002029171956794115282008112980319532504164721696691921525265533185733580912001444385949959707802804521812676954341507389635066157955065571074917711236066093878884888574745586380847077478124026968866813659911886411642570484915352960481792244109764275446113296569776119540175633214802400708763274260495789550811368284370055874059479970973565664298295002231904842572805917207810431454931899958243460290921833207572530597056559464826189129513113989800875861054104927498397464790331182247440584615208225117392928748448539241457063643997947566840300052297668501578560494429640113128617672657341246054031828289234120999965854484970015408750182824312835838248885717429643228086560803700301467467255410079562261561811766622140896450726474675204058547423769005854419783032317335418682883603452333522483381109268769855584163414528390291310501205112094026321615915176786115720090803882603703426049921075601388476085554023080100404172073195216413372135814306778114991854110776252832831038061947074378340194035202136108158997143575687349211811855022100415465823916773509783590451429297662755017400176681089696040940718407247777177790410872034823326826932487601304790634724604462240313397472663639011116876484812122726510251283270663733771035983948711936901994875766550669200682229916485313485880571283200936789220966292797277507830296170245260627018603596758051718034331460731474031194866154592418888948667402276830977691558448693661060537353373304562946281665787356812621449253210450164678319435784135912840112070546508654144050833996481885534842864011258716711970129921441435162528325231740180067811923487978810652725785361048618204964428388871222585355887170144681572527745095232971009160577328406068713718925602795446977708592)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1279545450722970522794575584202046189525063,204716121522546432317279392719275907147,27586226269962689858565979925829758,8251945478917522665645625362517447894324893828,236611995357477056886263443175060723941,1938403226779879984111465297202994679830759,1007320222206103540388153522864312408266995,227305210901653616742783282,302267613945190943207282995,309521317193286483294443829,20771604120392349878997682767059254,20771663609223527397586152624806199,34643504541972847946087474830399800,275159607076763946997125635692680599868,85080896432399607344208680686349736254,166214844067549736620516638837128627487807358120686126139338545471,20771663597138697861373962836728131,20771663597139435731136911218792772,30830530401702795198805484865247560,1862147413749195516107245573081217633114444,3050424500902124420003460176205,14026006779613299276307067564271967242850406987134596379812856661541017979,5715875685148335869828599109972608013852505656971367199408254903802237,696978715322273232442685178436080498792845,14026020259586632851626964897779510752665743805706807650099097213346142650,27747594198527414205361766840195519,231598204454452057479267637290273072586763189064631118252754408391384190048732,2965804783483016194031374447834034311275192329114058916472860613073407]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 368113393219181266756623304816898063880054632628283702636385096288311087029399001477645448925927208432415123941690689275771989159688687208865106304660523954023754119545728910657187183058319462851978666975097508582288406081083277614935515496063834568867360680858163688345082065323861540319338205500812154513061887900992875114716322716403395539270940161401533331483070489858151642819264991883860790900556100215672249441215380078794966914543272264166499596818747164168377140748525628104889829238879986651569370167966551397912452075750170367523893428179552518460732651228793822912365154829902540923449482419431476335003333764073154412524796182931429060763693404717130486067655004550193897241111730279598936188690418935128769061762197130813512434736530128489780113520327690568395533518975390030810926233482703721127145257277527592391939138248607482517458791664707112410872471335330643800340296509246472747780226059387110844404621639534841180673022280921367853116231569292649253266901671926014567554893477965463543609711549733771395168934406846508103991745902078153496259945184201821758168850727934460034618522222552744136842039061418096279889512583604713863034993222629893612765224757131134809067734339829221406828706415946290138833156472416623185352605122070602197699855067064156631826688917246899646708190287496614380812834077350136555393675759966983799623189549642325618239177688214522823009211195990052443481581456669904038592307190988485796033669409798418166169994470876177876142312892343017122931282609107071682153885030121715733466150738031996075037517809191890081236715734605942616775873524865937281153423705999557149553563259760588422237671907527412577159505949682094209444455079665629459245271555125453617723576525798907919528443122772462495932322339969654844188283005714528604305623995472481783508867716048402119738950354953787469335738293110440940679989186166687005750861675666184600873455327844580448313266397027885913153511284768219758353297969682659613362271951743016801242374489514872508941574460073926447736253058015942096272456780137551403146106947451757158346725051054623670085286857926817626813045622166406898431410181059533364674561619633911932854668033266803156732716830455445740851723158856312160182640874018304845012640972709929764617646859391808160199896355105082785127573470520787444467615876955225456690573819029330247754607070264751571083710416631237317763202693585698087625786046757137494066738384127840855916599326611800127590660338820676961690075180349530849900794221830395682055424784167984511298409599774673154213825588990338238615346452081733226762184939494956267561762816674275021705299210089357943639386484608611382780371611558499554817122223000266357310863538946697590495654643340325461377598277258531748657577097720403432820138877165351272532945714544948401140304372047318156392733300169348668139149639894380480388269)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [262354613460140125080574486,93545918293216596827508197420268712624887538702887,680631866995914133150873128832839021386292,265987294922151439010519623,691536856232048346562072438830242864880202,30830520495764186554722439661017676,28964152526570973050110250131806797,2179035620733156281831045225090,3763491271455481086040643918498,2178972751277585727135343860387,3050430553942991833956418378516,29074789135630457395989,2178967913803419855137935219513,17850105160760309445463618707544891,208999368677729677640745380267917644003445591430578414440008538957,1393962748367875472442148667154574142266237,14936031068509804429885108476349568353393796472832975987552917423677019557239702051736,204062855005766059514280472720245592488497383833677674849962711961,7553036052384052405337149813215043434320528370988997303197,93546721130923474832269878385766356003574120340411,6277811193596467248221428107121085544651152991052125232081,215327089922766112543144676481670972455968217700052578698542520288069174844411,170160575791453051214800194567644044287]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 10327021056475048198168394587944369267830729172529708389453909266723626711440346507387168660460794125527931639526965097651470808266633868817598009567458632633343592306040729333390700192089067232456743012347989429915361077837849815791623637865279661198893167564883411788527429684257020647686204561498749250411787207100154352878336135765763689612065122164630180997597353470420276763300085757468930897127973163723941437861533221665388992011306848308203830921128596685044548425424505683699363915525784277196450031135788508429914882985169625755583968313352280495277441377063471376763713503136011879255611185130662227909059605702957203363906672195321445489701016448661405758418652350163611021687366467146024596510708386003821240041936512568667221638490192631867754450075582702445297108827626153950081588449465239023137571557227061825044862279428374334297194274087172111231979955579343434964857379498116899643172059821190629076337105775403830798494325331262882719806852506174081252742726088896114982119957795778169181920133282847810804547075204031165720255481696096854536530608546556206770992859439282789463551629476990995251469307435848416961528494580489269147138926658431634604121942042254010572852906773404686710026843667813245764057838015074653250161089329728528789225832711826240512584985231123595474990156147661042314891164890555364853430532554833206469660353593090815757432049955249621405610800425581356464590840084564343462700563216571929434308179690162671821485471059383222917374978634596511355118491132677697842775692694678291372556079811339568204646385086869842830587221359124261030943505807283165735252750258539475634015304529697380669844880232988142347462134549034080574298961523564166354577526695450664132376018883286744071280943739384929723144624163753189385982976788135988136017878887442434248679304194944394945459799255286038768183119427749030397812037451558219824448642554159524396310461674687676910127125357077377054634108349294780769698362101320977144175913768134837440398865165583955428453348346974866800336341637518375456594870741616815896859459622003053614487969106721463169569286555193107044784143979930488590613170836930203627508327885327729949587384082080910785597738316127477724538996677035175253575030971667828757666675931953733863167888799305744816935687635168746419300239241344229609942019445329136283006825739046370173152448574907152141776560630231055713760980773468249623819778075566295538073670561410401627149239651657165773266223314404759133002726557642928813199621197479778677893768101470868522212540031752579844900499599065577843495993312326494107899611116509650619158567610531603861358147758949458262608499374675152352154213383244190440186907730405662095668363576839982245427978809032087949034905075871682109674631892238805585929808949217238733964429244205876653688552437075148132316185176217009603664895062)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [680631866995914133150873128832839021550854,5174360963117194666684139023187884317865041246,81484336727851632778955808289993254564726821412226,20289897936510287064294083134129870638136495113771794735193587,28272869465364173046263322181422424463980308794307652159242348359474896376,573441920101656007303958551284718053103645705503512651437256080922877236266480090249704994852771639483903]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 95528777404255516310354319825858542405038164837436705602926218087078494535117317867746464158017243258835932794612181969617166215988336109134151607473897674369596390538874405643296739912265493192015127968446846849152044639358506225231805547278741528650873196048663243109948167220171985562555411845047275087833466131014557243971324884176996612870466484795936836093993292008290768902022601513190340397084153842853594383062587203329394201888412689509974793590371228047619642204222618349766556604396895508979887240294001993053429643030119204754235430643712556579535380993472693732979159618896933938009903720227827135370549532457795971606715083458584152494143236824740205286151229889707005198096040692867448431145682246159174320128761933225866043751628029603462505662366307089234704022132833084957686998804133745448615722133351275415774907401413482704141779474809456896738703914429447432821959586592182982837989286266304205708843045849688068160415373291464532564977157749476529366266810637590200449196469047995139390242587960391338625453690199490969504277861708950487490771599672024496658492519630528249966326594556197913215718566278966185507976904693673433418930073999500037121063886033772859880156859973586852493015180782334248505701160796602813658272845981547328664399011239508065492090363554222076227329227346241915439197275973262006837202108332600067035819910504039105975910847907288825909388875106733904317800341921740417113926016574774095416715865452318569655251341292715990006567417073943269336395352909277725243622999139129007752675547467160057943014428473833473993402138350631844068524168405880417211600672787682637654038201796128798451072310424281809877827234484070595802258022383379535991951740186773213323187162591381749466497709840199897543710292491027124828997608383945471907928302457513604249882008549755858357440370364106164906700682220642284187333440957462262083674783010604383443129655410354213832332247239260005250728727244776498889211580649686214668628838123216473705586762970700376365032923061510987558353079911676984989800783099047202966503276574186593934943729837996664848637694367628248551918408676462036279259063043388697551804584748983355451360166024776409963647930002012315499342698291280137804513149278089280396837555791705512924790401090103005070443383894356565694147642669646757767022912464229031846566032509588211985400467488168072531448526575269013591215080755241289610893959006234099073033721182795820003946621374272093097999387800664576302685278786511798988812187445450256715680409405708046577504230528019999239178815575764211888394225191477387530577486333023576272364645217177375040429066090325737515964223395741463909746000654711056815223211355501024178471326761056999761072421485295782808273822751971958810514290446610435606171393495985270710962963323413361838430119074299928844908)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1823230599086309361424943250741136946082473333513959954107578833765084730279222792,1307417024586530142936145747466,261155132914114519732608524,19482031696802539789837,36962051812138113877957198485005180618429118454496037110439438,4100204908213838509451514830351,2476794179509994412150441520052452548776234343868385091091,1285044473919315515213890987942162798763544,83086648750906403705342397664388898335,1257898213499503969488221265460,2535569614457565370476894117472,5395006938627091488660001431296624598710370755571721690733,199126341382869240748126418426176369798856465727751683132132318996,1584742191379025358923307442049,2816208364499538223739522160456659189313217598133994764499454306348080945267105666,1685195793038248771643663418606130961702830298312020700723938488115123,199126341333814414009228579926620360511210971726821928362666254260,10385851615283154797059278435540922,2060145019929353439854069309372,193445989334196404470046655,28381666158987701769285635394196844477159742705991259323383049561321922521,1393934830117289168279579051821067371831261,1685180983497232880792207116393796988117597589532083165547845847769075,3451215476713313665129271412742425261684963001265999244563746385223674,1254212483989300380486191045212122043544152190155775999]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 51018582659863454634095357907437421992503934999438772526685196872965752239700220596952565038807066610577871121006152245444879550203516312858727347493175104478279231553996738284154388135457694843279517755374382034244933833656939038236817611720049150585774735367736892105044492952967914406857496928997182260534618356499500116350866992731824617321758137864797670907597726391038532854794442201333770978899861705079621961289988913733551229069357101143626746638226829390306724139654989498308092184011987499162366833814892925781936955805988950093611996225384526271460574800254042411994638284559162639884692496494514698976916582279641409931629892474221897850464795502014758483749882727196154877835317794853037694393893178234887359598161989417043630218504000683775977912846206970624888489784868456931606727402930988127467778780570314010583857245442098236497476051907666209888879069187812459143493964287522280191070999333279084109170313285447023796346731516730830884378861412682716757197727878211325408689699411144030921296447241685786067754074022729519199656499584681488356942563805262234952903471394954994017747407372355472713729119606040938151451526360301278270118861932210655112233253732556018744254684029271516865829707155973705883132732131160705731977283934599107517397932892685454446121384350437682255980603321566001744495369607650795435659846232821352513500646881789962329686723547682655955835150516632046659624426255835279949672896955377459780050925303010127606582956126114874141392692965671130955178489887108543477097866779662643386737027241194313711051329406664223102334760217155301110796177478900412001522319097703615984241038578280207921060686422262841466201828773006134681461752498699298568305096613722023175142466078109229952556904843532468910861360083000205923300920054995588590544283853784279075889271566891216757455621611693530846312168205052084923526166445770572245575032921589745750917633256351786997892430242828735399250627216456492967520120925680788978457792940993315835774593344824882789993754484386339772316017856095075443457530225838133420184206275067911054783168056799818430906465030400025170351603429073989522694914014925378692511514632731695776846992718087908242729283436409265533135502462878085670560582208938732178557115034395536129835114966310868352506726391622806318796066686860291064396212629708650207653658134413332075273049834633754917927977545354617324709310487123106579712514043372847229796401892837526877607049100838899343806576929704755725832846686442978666233555379115805083817438722446871270490636363166610505578654017131981045435541660018045845062134361915404463218595580374064786423111939211703574523346706806113971999111463248952516152879150373139337771054043293273837144217990041866872863742814198953787720422245386882779865846967925995717526559977979351836914820134082868959003372999361888997668497995037307381700300896)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [222456519205638648858435687,199126341333814416202150069181923940993674724397547734817084432664,25110883735726233049755312786973301148402988563778883834503504,1938453072505124126963317885601132298527057,1938453072505124126963317885601134714446162,152738340258759161422414621984490170010638815486294,124961793134527297363079825343017148804,2942693782233417524085855359986381039866466178275888750981,15700405264262248925558997399857179481373958580,2823644389938805964012798066874048947831121524736047868798841364084746261088068032,30993968195031113955200339623764419,28272869465352924479953509249493630729333920656089996738285868809627787720,514745978564699658014041306308965324539654410587001916325768143715526097633711414096156037950649428525556128876225023]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 401946457557725875301423747020911807194905548054023736548938361466112667582361794379731365606377777545906540515714883908615511510913359609949030510117131110956792018102042203594692043606838321863232181086176488959471935861171154693893051677078189705915364529024699610818693260811638198932698895218564394576460315053027206532237327507278326109477664744527096711347205256470248023932648445034779665855532902434329190761017189528445696440269898943800241128174439562686559804638350564846229360991680788433699337108942150016289536960326244740668666996123893612914240037781806886133584264795257482574401339884028549504081985563651813490876355140815645670946868801621857321558185291534176246026092639539312834351642278105758024416612282864381237833370779669019785547387053519251762523214489806540833147768373793700091462653980269764538789435729267617633273740189391442399014351440145870592009756723959618084809882432334710933150519880383861422983107518773519052142209491042083074408846382184251756477431022726855090257080890224994291099051325876592616204838159517144007536185673491519202681808329376863192231351251823363455299969031969175277155299095620604284855034841709216830315950070948699442926092006872016282793434738397448142568298128039966246137922748032207198521080959522769971261167909407449966956069066284580649687092402010179757289264283132631502413443000987786819632192077426987023946151959190663799381259270077801220538966599140669890318016814268354280894804174243426667367469953292789730607982897924128018054245795891149865657029927897493000412439537467910412283404972694838573622523434546768971098730728736765502097932588516292963734264335267420971999528738641442202368856635902979221192394841098289645079577868372463451568643739677234342678723366660143133809434949880354541340129614841215737557385390617381154832423268147989215268567387636725054059009238601831560200490764114070826889456127418215649014807535193251075151362428380823620769708296122765787709692073385984689171363721581776985413927586506547228489379476498865129268280201745688394294073828054023579589207931384154330571397717938555671983813551309766437068816034106603807693632717326024570558522296979218436402100548763899561422274765381446656051949356678151219516638048450000966517996834774983745045316909740317964065170392067035586276694887538104599437929330155811900044033941448375419327740617009707713495111920645894066912979527189462373195318511919962018315580885115305190358633151513256340042668445858447480476269986440053906924081219946781406071432625146269125655584623653045917928607980523824799065881425770928382908191217235783061702104685767465882707377616144026787230460894215734059754989792116625499021370021740847945550264170735263255769777580610471713214917587206154652408246241232022201406604345409195165031766175758421373)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [3367337155829680722554127016465,253228075402195085529418194936757117466,30911630298118483628291263470297694,344676195757896796601086975012868023702915036289702348821923263703142239462026,205712176212608821826420178654140250646092540631000601003951285160,3763488853161065920631754122156,34388009956585592349614,205712176212608819633498689410135757184718557434601568737729602494,103902954369517741068178660880907610957364373720623470905100500013568023002147709155957172426701431746,28272478396379711330359301016522327293968203162790764353113371230263731199]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 50817469401168432362860474272775299824452404409678477219365143273965861873579785387340647420345479366364069215246295264276404742690616775902642900042686451883778032104003326215512601942110353728782688416788813461349591065579238460313683122518377630801790901367243035107027287302320915232105320464568271655536557881026390266827919976838003328323356344942627223754832245951350737512950605718951710369714888590889670081053834463089660329072996014603193431098219827607801162100467257067127687443633815311751354576170704203539755703155556723774920728653888322551133018956032975690078360839620178455644051550720422505291223232900888165632187886696920537050306587357578001640212927508928390103443646930969474566538929150585752950151541498104955106890420920059750622710095119992794963402497690222153671936059224777179683092209285796147634867050899523909739608584572216556739027444885924589303365223299208437724444640074984530361820287389410870950680040923045318053595803249122812981318062675963259557766850724720711909328967981838526529093873586837427542060060725269557474667622684483927564333687169360722417612549101591159855004585375892014093694555728641662280969629561752996672519021794029645306223989631906299068546490550614770807526873866747716335099134290505260911550081051355247010511742930297193216442318736035420939125543937829217547076001231905727797707621812376789563665013645210909742411117071916955514088793712350588992527994266981705744081648557175660479777800127867265294653344463564463655953053084637131569944741578886430473725361738654761961442623552570722466737288459979762076429061658981122515487191671533274538464800983409895079650632911895835147868215507609459785332679007026870823093062317719442073684648864663814886917974917781156541108923132835132368379665580334344673051116669391406729953195987429577847443057762707870970628556754403624413602831499978563121179365612480623655518922191042948408840629047251077654205034359856856437570738065658239036417529547315059908496159857160603209034745309027119719263572625885810012202253150069437223425274272531921944350983128459267558268001104632976852446416732080325235175503424163710081873360089654382012674215556282984195933796925206002004598432957699428214200373604089361338625696349585669941844622299457472127032240137529904568163280503748176093120292609422942426447865184253035706021583968840404445374100928878726320372019590688170352025182233849779563371998635785002547983384280115328118233439890783457226963731728627735113302638984831337712619763901709513740646658340978287110381999897752729564994672788043122082282551320775361223387401102615777903807542712900167553793240617653347308249781594409929642782873526535290562273007245319793267137585016443679155085412109165661957116029916436347412583798936491101539192720130959244558927154603730998021)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [3065293424771268682831458512493984145136498780786133197840,212295199268590836316898163604115429734063861038981865470460847228,18824235340775347997534425465775267,265995558306801545015485606,571738715348875703594517844012390626240761819818517785,2139382853850444941256790140188,143571552982918521759669971539892659494,25111374155256878907139054217214591290934372250063098490283394,295005056259517751550961028,25110883735731348974519222585068326508966801813001636818347485,15497632914109742028543227503502814,1600876306770971467126735062188336490575051478302494760766060375670151696122799601,5661794512679581476766647157338267104880906334072267542808454368486903,309521021180690184077534713,25439347967225521846175954234718822102532909716041119749665928830898475421228450604543]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 982855760260540102139961829571134705159450665115298635926599084547682671258796080505862458844953119960323883611830600100028863772817501432351098540008361695531486618993112434568886552382514417994655533817326501821773888276622420537933645530815474118014988974612520214252701232461928025779979316113416165139275680023006202667969804195798574818491505626636469604362124884188589170053691528467728285151561937708216256902348897381812056818938100763611236758621166250547189146299128860613101980443329845790499029291368762832431388603737611294115504623237724143626274365467585971303971179915539073767424673987634266062790313770373025580315686301351207875166518782995532403252149572937049151244337229818389060151599904776978999350029714009864485662655979636605863172549803696123029916803801489058642635128919937542729041692682812893825894159544068483703286215307890409916228774887655409914974825568504457136550922486962172049112429887238619017077729693704171577648930658396622260163558813759190539365488464157152805438954575983299418596648931210883331371918027240423555359192568728629235927470604335675975918199138621735342189358856367013310140607489416596559827505698004432989013590923989621399240102863522266554589425323649317287645071314312925547497057554890820061271490502498577662159442516758971337958093216400051200648910082909264586090833368503869807199095033065562700735593957036489536060530226550500902274756140559225884008389676706451195166507816048900808915382850215884849029367322062452336353558967913083306114112919072687271271958362971897483498452920945368434719919665900043951221230303535008491758151024243404751791435111959189764857671340664139721016409817591424274312765952882959245366137906030140229767361075528380494226771393330077071540504301829771930475557424450693804142995005557775385361429680151422418062348558551636068417832204058786293001112160713665010999033717525111677477878969653880637998851018346933372171338615872399948123157753955606557085418835784645823072694388103281154677444139636481952656660336410768389565765343114871063766820702289944202975926571519872494525750709005704899915936330632054239311276613942157989516114186274199104414017822704776210080634818314789939675558017781350715464286960203641327187135153180853764109707516622492453139695525704180968286829935348204233511103071695119974295349801459068213192023664495603796403712351383506953999646895338995571619056656517870193716722399614002913564830301443918588446622508288922477754781631409718588843960193345531351107114399678199080149637859885040208424409328084823430138913640375044200191522058662483217827107062063011873487050920912716955837580916953825933192150022668400608886065248226242689487939466910176869482260455355765789018648273071543124963005983015804219602423025698043711031023102050506305583720474033550930699306313246905564267122441)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5174360963117194696409209141979780315047683596,277818063226809448945831058095985026665,3065293424771268682831458593663246312702071510780189239022,261145687928841642823149295,1197938163022808677817632328079687233103626,1181544793744917279282357325100405435983640,345591312190401812982985115753424941520647607639694827282159486709633032283940,18596551996449538074495,2535528505667036179848013309832,23965343830276556662634029952077573974237421213470894618883678043788961687,8544966769602121153536814896909368369378907912722119694309131256602707931987240445219484494620646,13175087107045116436668059984663199092935453150574074114317128305981281015939886901247]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 9967785416081064378897710947121412728133064597073538528737966300533084745408106782326665005714960726815770209499498418008801214010399994841864612416600670585543760330184644726816238523918634735477856345024258323300039773716722415636530587648142740994056844540857720206937378907955234290171117372381259191513441159377904155726996179920458497995460030698278020559390158816242477386461154009962399178052871742592813753888171404666747591214561982124624870076223841858344486401986528100302282741204715614805486664808871260720483151938356258167673347029398562037783085886829940090249954786344676996218452351963408689016369113285136617938868600758589169212048039985238349936434111996241577910964256659650840446696571306559006703897229953426841634122187482467614907627156295648249022707741288243760216466950518106441262966483715102566418749950224542943673967500590488277631976453087479913599937906200500192963666288520567791745269291034197223159579148306505127934944633545778894310459344808885473164167606966947076641534884133073214988657997220280233128434007977280267040028953647558320217906609439545611448926641345113059237286761735372807360346404617937908688995767962916933722845825220148520610442601784060555122814025874311272633397808300774877613872444137082311201485750147614240258500480055145999541132562801930579027534008008727550068101227699098566796556270134629766305919038589056466277655156388859597207534986697466898238020108010717115827119233402375698766486270360713810638711225861207683174171296881392027726945151429023912366029893047222854405924253368123981441464036360946499091090325610581469126139296340609365262812181184166956224304033021196117017463959674230436915993127893949989552372607972978403255666774462546171804847734767768377225193349553750778447844263028087110173914638643166801386634095133027226637035306382625366596237549924538504463168402872395617053985472312598127148191994470007056186783883144440161010517297314998087084353865121669657358806453662188638964421442588259105248654403828595054434387246883838773129883205750732063699086208746615124597972078633224614011172859320952406128406450816776144608107470846595068859865586195143974464217958844080320001364256407729960096473271897807926403432817653507357279199317342556440576948188593184006188697864892803783744088059414445463874780218109897050941288473028640232938803629586417377568963896501943067910936238274667553442864320130485817038057961527252174863932177036663102466191350581786932568977995605387828432521120743284966234936839371743105280723602651394590123898953149567395618267846715167897326508785054066741804102731115800064113564060949860525914535370838658865822959303345539950943121639232237855325178169134569992408466671650046820016244595746054667725738622176268247522345926434134345185439494187424932691036219785417304109123032343467938209104137789)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1043071838341732343068620776299732223874032639665699294597430716652962868098672877989196359788,5174322840856977451371709639765039052998994031,1043053937072997533308532486030912100912821601919035475727112474438264088694875481354793019510,85080409585220295445897991634620672122,84415795537805400529972387965500188802,139583219716643022757180117654748524502697732761777,2965801487250690767920557410069141322694088003067476749241885619546346,6277850114117916709369285306512331933640334888129493657839,3089882205865034220790378797467198376924171395856557697266,20771604043012242986506035001092393,24795396738501280459052,1862084285050087471287615645998,357111451480933378079817573639593290246738218461816041542298790245,34536232504480978463079,5397422868256819770357688302587926526751828329,32468539656637070862702,302266581756288517379811707,357098796353415307885540296946685943470362992295126447828121053566,2925353339727178217169603599253113990088052858316113125051746847189386,2925361571267481603279420575042959907371990486958990318743228722080215,84415795379338193840325076679113239037,2925353339727227286958464840233473222004387042239465167257155202607615]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 88772528838818012340657628715087525986541170713622698120893981825583981561359417423646975599368850674348147858030766226615329801480267920869064456017024291217522617198221144965914720307620125285974191961201906627745329192759804365306343109649766381959384553888041496258114144844299715323964367560576479612294390962220283126940031586439773559107600924770032120704279180810559142331519035962972404972172271118305703244253965092901545482619454046573360765056334060043785143835562695630766957567124171354588855222412994927027154603958082729529894436652110232209217532832987100303344748893525927144185181964363754517774655691106901184786563194305887519735079143336976745614246499326817319231656701248945010242938251482356798976488625296990971277815612008452751402818169729601969023546821782592113180695911160485246929523326332418358404662227051645631694067753090678453881761415713782872827015754819560133151646369747489900798648177309847526268056970452956129518713045213056257754637344523611791896310255093925316010111685592040718343473046391374208212866990832657164275734675205078089411999216654884442935617212042377863642720132832297539231045153236680414288593652482808490887000138782902068954466978653906658507242851810868682820806705605276814248232799266054161647453725134677380310516165658860784006209442577716360725339220793785166807849161117905181341493384895310041272489959704980174989565429338952941858926763363542478765988683325768431676071795534637603722905517210151102943705515732862826199905094320844119523535573965021635473813703862561297576871082868730358559115044010660534127425039571189107569819095394493660406920129087896461864321253231173523091808575402216960155361326775548030045002917737357202168445591043628762157646575691430018837541574312230252260633572501572550505722610727216169581268470047162003274925932286738235968002594876048871283039947117294475142949454766634494386705244942515120278897741344260768445829319494581159744329308562723467033600427861900108691279667819670437983474466194347497882884093700659616465925582901254594167485598980938992378389998511786256882043519764477021745874606545654324069160074134677377102591592466375096421932521906400794049088470166433853338274349926296496637763556698695202772519760621116237518355070717903212170616282634409231784480808100410881575893613958208987458195724462358995647047508237617834309806394962381212041101292443819358144138459353806427664836996549958623026147644220471326253827895566987303227323139843417660865843426785881602751262408800988580299019517065187779534813661444771169910770236373248880691465553975795204411973970001666405224885693915904931111994920161652659313770750413850523188220660833793364284736179905480236560050647165170718577681067584758218803794570148485717700301013629128493093206700465702581245885107028689497949849033510374167903857051210864937773091875451255915107959544760)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [287123064924724095604334960205500672563,236621812202202102685812492783981357653,43591161664235267075871618279137961219939706678565216096250737,261155132878006552507345785,207357881637185558049438101333967047516934028522470680263397632922,766339124098781596247067614757545962562179412978854826,1862084279737208899713297312683,658865095573719212306296994030896693799853,207357881637185558049438101329979282360317113338204543487010040752,207357881637185558049438101329979282360317113338150498092458339251,1698675766371824115491720472554794970102150586046290023678479073176575]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1202996201924007404067802073191553305683734610235121836307435997451279672998724141067251248919099256636583355449750647812806483962573644001799770276521592244988295848306398575334504639377471631225838481296921334951703333472149469451195794428129624107274420001402375724965870083251007482626378481540595830659467774466777457046731957146339639254505566309774266871239326171913947887608682331311438513349833201419528819569820861748348664415386028925616959360141077135854119586838955779017000790297920814141957135552425652257036865274315787809830877611327216045698215639039550538119919208595388969662245696046163093484597504788574498381011042436285595143396235501668386517740218284905471235641591218680856518186058827946225591599282074269578039894151287480863782093132026268090047938212602785518603914043686324688695781930045621947754408413697113969738106219811918037501136130657331443784132552416811205825813317533413754973633117648795024100902060007908117263645833076479267012153190082170399267737246117407848625247291958179354012324321050628937739857319061168957742071087122679787362728783531975851020173088064230049217717560039995938730220934969645532517762661844443663325761672870694491910766992344343971134614280498395715567874514713173331661969802250773365047374099399146502010138659297804237543820723400298413350654843453043720095718556399036060429691914988626481858535023625960723786993688189659992334169368747044497940598071085812840019786339776828790870377013109470520572138332149318692089753765580647189543465190976031824378778208860184954780054824698231180024397887319148361628052547658149251568397719706454387646485981528973229858774267025261180097930483521439539156375075426562889078484600481945961146974171165505012862138317154600688087308588247047309347383846126516943275097021632095182385090827687611623749475877496571901434934330558001003524250805131525129105192627086713710368704897221304323289007956908689022699116720967289717625847292239549018550696602870673766812710162857889094012866969819957530952803060446915182103834009732022602611639466293512557854501061394938964806032221260387683998393506303143413743108200787977410907370311623176420132392370088800977858922562452196119289195854948899714495062776582004150320858153751027484319530125044697228894609863063910818744220054648418831909118319887900010724434124329736858806862822616548772757770129030598201253847861769190879192933614951346112125408748849291857686330026715968400177005970628792700885369896382248581619381555237165047966875833329213844457387902563048307976012748247368446253160140505995199080830982464067073502400241176800363220307372780176910641313269293774784437463518905025203273785521563615508209415588388855990835628043202118478213757528297151116519364152607360278667465796299237364)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2139382853850444941243904977941,2030448966096610019133438323735,25312241410789252691581799478757236616249647624285947594697824,309521021829408666232450145,20771505123888708074341511910157410,20771534851374907582130056791616613,3109858921414632362678894292213,2060145019929677868381021695399,24307414713596737911984327753118732492394268373480705085304232,24307414719588529918664952617589589203719774635375854079864262,24307414713596737911984331740883889109309452639617481472896462,5296675777403424692038964107814222254595561117566321716687,24307414713596737911984327753118732492394268319435310533602790,24307414713596737911984334399339880679141198447231602033585659,696978715322273238485838284781750474993151]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1451972014540442673777086873328623739740291515679549621082492319734753125461454523459492216950118780429968486560317075703484653663662597821822347391288389951121822945950729135961612185102703002131246491226513834110976658991247886449419554619073957453244840564761793464280877218256231950211312674008083660885248141808369980068177324941249506074344179405086025512391358877364333513623824749606225641627641388209588558438807953007759847095243977837153733464712234459390617354647360357784955593580783333156142294935339319444402705981623707610238828762931179074223748056691534233215623876725791179579318755997002675858313238272992891367616921417696470738444899027509006491145545857848341008575849921750370938853178145055236393749467206210521588488647879785936228458080910610196148642375419736375904145349829097025583571702144256753531973108923191941869558730662447025483148158024661382129190426714362367177389622348803442397745371446042102217070313352828754647336883591519259686864670998813904298681660993090138356393246894110748260891091731830616217745588698064215567861963821991927629302294729179786002071831941082499640928469860996610349163622878357345910308164997015208438772745290045371413286630929752790229202759199361528534273621509135776670225433131438216867136521406065751166764328939547714768030433716532260017293191514640494266833761812291097089921515273384843018571783256036695044181773971574654327986783013405885208833205354927144917537504801256449005339086658707834199597634297445642423706989296894213032981457552056963271446067490169067080577640761517614905494062780962355020146659195391933643752036399957826541480050612266012520183806277004735574655248025213390615175686668853969684846849572686353279744854509333354082588820075538185870942402989124146979035377695592175118708110644157517954566121236174314899406836404918209630903319969826791941645964873173329541422558497363786609416768867019525487767095808916425088464665281397419636298877202544567467681479554100345586479237751763037331447278980466909545215488292363268385758328650041763016659471950317517831383901560004741936878219107035039448314559666630918808596712279173906722856156745422052451313947495242236330792173725468537787723427668175350810008484832663099754198324642114645893873002491061059393343188370034396691322702126538426978852530311875572232207888063476286972441350254915512074716033999841276868200008782729208124742847133893566442340073573245063388684808257932247889756845064667187275921722579346570145715005697673431486588743080470039736786581592491600135152627011068537660214410097437679469678633104548500467262862368061090172415104820432878310625140563860664391274721759791042817533041807944167223387715290585839568701566500802837593435930424167200920167043739046697438443734082769129219831394354679500732687848050759766054110738)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [309521022099644417903717912,20771604159091850724716283287858713,143573175942160591869517693272168623701,302343039490966114764539362627945464593266412984889308,454574999820965605759807453,3763491271455481086040912359390,85080409565402373894641550811883794400,35049202243182610560976807781363683,27586226269960476249261733025837030,236630168396481928782963299904695988203,2476794179509905122057361465799639759426818215872806678508,16714448743360997212434284463812589,2476794179509905203734434528562411808400437665096504864750,3065293424771268671941758238195323023937632169433466302447,2476794179509905203730446844575057060781726243915663831024,2476794179509905138391580016600362702693029515921656541169,2771054280925018011128980241007754165445411415612532617202,302343039490955217088815919995161462731082704579882995,4340533251894006433203738650872675783816986324977599016948,4340551210826125955338797537751900201502731857076687106037,4634568858617938873790405949425539163768769337691146973174,2476794179509994412155094223765122408173467618534788067319,2476794179509994412151106134050345006712686260592933236728,4634568858617938873790406436252896924682033588829421727740,4340362642038870972920679225520043815802403770036262170621,3405101782603427839]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 3464218429454621165277354892015468613560806683100170891173292110059462301858353810336993384285930925398089879816278019773210707493481458156416713144640690029328388735290205998393861969994006550928731050629815490731443893246322696343556069325370084401812595063607951761237923506511092579307914641560495387783799290297234171997421623937940237440334157860182781734994001099613214839003114504824772372267242973425922224984024454455413811801929792422203112274919557487186682162388871229427794263016600080752028148298220168762386340764468898709824593256813167797280400968100394760330478587404041698949143763085320600595025297615565627343705443930512113309562853560840863521054430510334108421018778941622872798462930320178083269868403715070240867028099846963395200364284459175187863263103880675295454387373545232798455891544268243910516987083043107918527704800595520573412399639884495285521628036232619630577320283732704439057654672827479784739164482844680470085563703676353026448530497985524957592751490928739126264280608790765777879944500968343337016434269659952299837673221129593808224754594779048843034684435159334386008298136739178576353740735193142429918901138597208664368825282474988540629818049867992340646551623280204471525682664956476036286200239644409314887218445927501671800444245140764610274095948634125272373132774868672864587116877294375941597569377972863823615590249647522655132651070803231458198071760028819017156176633785294342626619509127980410375032402953587452834342637827857558769656888199976269126651947566976161911798487679597488734501435504033137808879743536983811534238499847325128539225999762916081233317972695379328884837979099452220173741434473105018380964480846295550379309045085904835367770642584685413775846680896025299931281852509336137074113539550026325719240828512660723335693483126700722208685897156148129367996966931309524685521759879448164159130206477610115496418343778503965637198658002737101038156452634054049658985063929377338146196988254363508168957353610905850070822506731607804337851940890521066166484556186887721643147431776926011738225687462679807537648704097254597287146405161561675160737764226201321447244904518274614129780549579136276633392106803773764572790728417998597264257073572011040312940395954731270697403806420703930835730893748330445340132014946756761364610526443331368161286890533493253604094414288250924370394682730347829946020121363485728263504410707323048189627592039219035542914057048799231443110228386831456764129194049914286666455366264104730083425366822682224842558788865665227562856618599451880848596957007607720153162661809662259945871165173995324906428100229572456962690500996475673884510571448124475586610754605489256831121594341860646681479883931425374974377318821789959608801013320801202249851860461971332095619861768822720827803242774658704611978724669196714924718031776)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [4634637703749360677995599628491352014428692745693689966593,4340329714771688212985603320212679800513935379842153476098,4634568858617938873790406923030727412322123763563452592131,4305962470803566596,25914941257100989461802414715465605603645680412909822833487877,25914941316966654823840106531304416885802189411884179050885126,44195945704483312874884079414461054395624859743507828181200903,27156814112127991050249,406477995644531163086802954870711294680214015791368603261095538699,625317445856059864635145544639659101385237456775727024561551732748,261158970233192013135507469,454574852319145377717317646,2561484574323200971433440053066025085513787796252540263827655358574612,3451235228192005741595001915324611429653207842818037235519231197605913,261150114426746624975335452,3387157494937410473054398378013,5122598870948652945688118719663923082817943888532710058568720631099422,222465965307826231103483935,2139411868069124898237791006752,302343039490955215094892757055620087766595730629881889,2535598632217677814875058532386,1267801729533547841065360977955,3367459261470054914375728951333,4278467070700948196155867688998,3367459261469784698387616657447,148219307371725043276661224443210330152,1040019230171691080839106987120461500543017,236621487644023482079281198804541829163,10385792185695836846416494389260332,3065293424771268688275977681352741467530573708722750779440,2480578399218183729975104402218465813298056547271206301634966921048129,3451136479436204283934521879378501375098877143098152952642782829375587,401540878193847365609335329557885193522282270233229708166718189703,9946818448222859322386159841424130367430652056,111947935897,253437432658078701321957192563646423325832990775642528021395697821,3109858921414614335079802826910,1267796893830773849479407366304,262354613460140125080580257,44195823179679524526380991050185638877924481191485712055955619,10385792185696870026214208710013093,114901268596706113376784980120232095078185763348409142880493652947108184092839,93545249053028080751416586306079157500159229194409,295005056259649692946297003,1671701010163706645653896790044336633738759502886043867460177462718644,295010369642523277441134776,309521022099574049157312698,3377253974623127430855205384379,26946156858497264764964173821290717411453112366865292724820017812535931069,1017766366024558415000062848292606423134966480504516801,20771604120392646215853163745702082,205708359612154061262323168577511081893796499500980493836731183368,205712377079870343799289812772286402672421950019959838966114578847,205710569274570552435229828064932518864494112541591833324174864846,205708359612154063089869248492777529791604022137020192369810764262,28271251718806355976254635459342548516997041517205158130597624865137783295]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 9684922702406493983970776902962369807732471561937947785861462168985863463037320877464279891625309002041616129466591002141026922054492694258807173911384231635351597247517864394438502697183913448540683430167531206159700041145627249343111213352582790598602330713626136022346307725517821285602409866157711689073118594850705734975743979998785746357239378093380406708120207867692741645267334368722660822740126222923081363379387182740695661928357643206571012372865784294612757701181994687217036374518696616668315933641615271266906313347937093019618293843075611434816248309714884150157773640656896034661077992580513403818565824199644952797806645785420271800522863368488733925154210991960909577807359026336208468472567451475043328135968109693543615589127954400003445049909547904085296535278050013321665185221993785257093070612169060220765777300169333853543190038210642702112299144845034841421115317466421901746751756719777325681716432673176325505045746682601201623212677746112955508493064642273715990523550496062388366907356862232813662303019721577691823988815083556504155898289505651473900116861616708265332647042737643601607924350967594547247111598061715462147662914581125700350866227801310552163369209339551897456515328965273729332722266181649983984933683480751168295903952979857544623196426263715056984879729832590984378491605269472150230454950729595354950156515495448994728387508691728952520495425733364980545733614800044070202221577180549408919204049114562693613032816937286506107536243047093933352708542962782743295005540511848490079012689044974398048944583856363811633895306883255572664843769242641804736935060995922282439567214112000337682594456611935486249927969435950235458747016229684233366937395278319295706013855663558323115683351661201527558083847606844419495511088287995686144227864158808480287845983440737804429953569991926592808805737421353226862591468633481620759917972027047968158762044369391209236627432990757995240784072914403217616049637649394497364801565739373651417522646943225741513098377861795765792174077939428101968826608441595180280256100838020100203597545311077307964203729178695900256014152436236011254974551694357709637108466170506996684010551642514451248320757547030657467658688449878088293354461418116358370796307929210302823962115073932073562920490275313009517955826869135742360672290840557460691491526833439531796011957398150533854567000249579006434800472167098575669290017182446764992278686514622259060432969547132575545457043086645152805134301082184005176837443295579567192827109932416781678221535653340617710485913174751025858273674400909922893940295374190374743251566418878778832598543184918163789095857423067846564761000855526114043119776694281062117329765205426088118048446475052601845442481859825557696104712095019649986016838255052455231816415732601706763987750631677748290070116798697045498721554311298101381983443911619905720172717213416777646925505073661070041371641889430623793150157588145369040253806682213018978002404275372070934750865398204123007772899385922571582413212157)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2198847497065253061516075758304,2139382852078620761445294961377,36907109312860744030098652254807250975139226088163,3367308141019678125708656046823,249912469606897050685832703600873992938,3050435389646270299072333771499,171899645273911012010002873214751369680017871945743253494059409465123434296047,279811905220483191107787495941193790196,8578325284180245179464961598543928290546019726564993663482279493597187425902390156829024183284472,2157003091856290141720324317363861629761834147166223183388757475881724,19797493822388461071114506871927716,12981970327939978393006643297940452,1822441187802396988364280460269,25713485502326278075380562345347753601098941332275435342558191,231611125898766368990527594479731244929070237439752514488599911020804883379199]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 328716221947570955649260792539113376656904420085813153087493618604532004091840249136341683508241861002014376925551019251887858969227268974704224063924572912657852752453093515347329821329276412189128106062387483544821027695716510591129816824159340822869097564741407069610063572904506390548251366235907293169388754754102639608263630489361333612621787623508031266062810655693186715398677158337305258564463041852878626244052143457838543341518144742288292428147714626187374119905515592968919556478816840552879155298382080592161317464093188549130075008636447997845360804122068752577768185990532754894657422912289501300116522317380727381523744916082322339776368119402390483579538064897632470042759871495896955579648513096057770726627119450157662545716376060151816325396484085686061074106944877785287290304205796022147352983842837556097525610890073920317047180624051625394427732239730724829294604040048856315902065441552790561198635132510081230493812728553451953812812323049452276970734178709838457045179085960236992413664634039850276276402706469608338080224862041203479805217719858339590498955474637776213346222147474778771885501173510907510192774558040852805789037662704552434097807303065354389137856715391217654841841383675493311387075559501999618648276894969951376879774430812982793174612454443132928841541556713032840675100736061708067903353512303593729266800451622841495224362215288549509941576781255351568186551134141402246676332062007967138124588252233409603833170088724415214435038911817085465272833907680271947210477914285688850670306461949997883248127580318002965774553947899921086429849353924034036322751000515312188820353897864402092353352913742117595146578557059458389591301690007584619513103342327173900238932307742647727159917938713503747646253298760676301655480944596628894332239351006915647718267308809135240458222042211745244480817667378913862438454242794354857413513086368668715577785540521038305086848420898130043180267804526221307555609089575909234831067955472691070481387118377351562957358446599381193255979139128478865153227561853746037308517140355072070992301832887322485866487489018076081481486931042518886275069885080968643908485996268692980423226361694457633300422020896379925258988972028755219790985799973383589977925150664898202250094266652388611912326161967465339642933612464757731307959548971648091410692469848639441927571532914807171983838511984913776595159908270019000281594590131318381806764933599676680476194549053238542562961073716283137080849810565932205060051137754936937990199524524295095810160439852759908904376462886471474180127778917799179088509761535370713571079304082895722467441330167257441850936611271618612879178912811753547328385552632044326642926304822706516520152894451901236022580361749892447979461448667941415307369875232974002642548026083704405600849828031901129933289837220684934995716278392752)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [302343039490955215094568159271380852414401148094674169,199038747486211618409517294706879399336022849972052640360546620541472348468481,231611899083099874070482728539246170744944033591038026347899593962398004442407,207357680769930025675653658592693188819339707906916844390083360117,25713951401925346673936166418718556167840130759435448257508788,302343039490971559282410058019607919695951116225377717,25714074001568615945044835086480728192574820258565222945682936,20771534851374906537031040585987579,562813986016132009583715872574321467724414739432355670425909032447]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1870150806171744000392737458958232462735889418522040146398171151678483952407696976316743730176420810753798187360664866322092480771609660617307197452529359802748838078180655391568113199439401931680385033217240975084285192476553564903692826766255417004074387676721312565669999316502087653080577345890292949756126119565581743395055673660105703912229449222723053942794813244715478824024037899242267370219402931323636540874331196418992937468205740731649752480394106239850932204324345399044897249580482451472823095458901560383157141299363691360712229743834279133315013258398725899682334602368293814763435660414826619237305716338050828353618130348231033492133132632053863183158966922873997788829916854884756642268307794129295608375283780105011946146702288421852651308051086254340382740212999005790143112266766648961240146107487301872464883133540936554015456118333399271796297105434337813529671080369451460754562782453037194304987801309031146034741558745933817563751718158033852681316396926923452409132658649457106343805241700967833738913835342777318064841305066189731831651764847546540075466723127034658674702573435676264922493842767187975491684083123983764861467165550843076859008688145171172712929313017304748383533298219418008959367935399824568915475353607936700914689200530064227781683210235996603580435647120807212459089340026553116489196315474156296691610765979036105346836635090176523337275644501459235008810193025312076842233325480735776341784999075589621358752921618531887060632691285219510174991055217973536793509199228459759890411926900337735210150887404222133118910337675909998235801224857691138108492163239812626993705039136143345541462765981722523388705873714739176747067440974431058342898293802169909766099737129394740704460772084473539237273300912037254930445590705548160343989609407550665415432381539716050708265935894433643416569725817461401493381554509206270880020373488955766010867349149357272422502396635105822351067661593902673136388693838852218947497058942407302490236436764366709234266718203971054392823078761119179968745774439857539308732676346156992256007681754710385907727734185201221201562262211571178548876858813580827064593849200125736153079499277414480436745403443861743364778858928566725582343844394456846118645892889743243696642861837297327632642961018842475247632456413043615201787824228388748287374864102573112871649189422938254069383470117824322944110156196110275601822774580378987431584973020091717877610931301517468913369253725048770684640267891429821745648200988637063688346830028477767991311693406878661436301915114779574362285403378164949865446502949399891311610871526157747431282893368296737704525580604812421680925109331228039156855989515074060941225170620887145864354969466626021810893797372448584672964408847377839310574933504359817859512775300090083334576864854472416095180972)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [4505262367292571292736651886573144154583496540]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 349 s51 30208 (Replay.Compact.unpack 349 30208 760634083619411490951579415106794613137409245756417855145195450847211561390860113193503656947285376453326058282304781457553505407759729056535037946951798178834763946175640056788606277706307208917113679848425230870543198476093814235211100924968169184664864947323382118580140642294966541072922717341052143994969086193914700983769837724543228623407635578115754636649489092770595944792701226830197314347905883681028803760012243456435640290773134602772511192082374461605450707649585498309267698201057727114929271341100444850964247014421292951196707664217891962624070295558510249385534841407691011554213884441483990478056005807771341860769781389782874658529350705324769487694093825593394737288230861475149949626313581620790499176417095735284264726791750084268506291564265980827195468633356720926542007167811697123515210696280548262960064366688207998524107638954207557197234772823331495846809646913270908875247526553884505608096420177340059375688607445531769817810251315437521331233581060441565797654473122656473471478499054603750911723116883823922612211523959771339510057340878256933492207949993130024429269882734363593477580989390436274534908388821099617493932939827770163225800851718175142826880473814782065490010558577132819983029988319396180910016100666311704191176200391800195677028508594504216018228128618785698097889326563984737417373598811247905307062344989579449161264554769858997319814389932288599197508845285305474038248304331821098622441000149248428267528038595727946425196904180666080025782257195255430025138147708815816714835086666541989392296785602349367842253353432987303881278460708797623655094075858076316698592216443715732373849559175450310580106809763749886257101360028758189853564264740262217745886482697945571459021711745011180191788708309024841959895148768366252514912774867275040605200038906752631010832786969953841902588872350130304522884872768256334438044847499951743879258751317254477728)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2555108845552546453303379361808 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30556
  rw [show get s52 30556 = 2555108845552546453303379361808 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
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
  have choices : ∀ i : Nat, (2555108845552546453303379361808 : Nat).testBit i → i=4 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=33 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=94 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2555108845552546453303379361808 : Nat) < 2^k := lt_of_lt_of_le (show (2555108845552546453303379361808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2555108845552546453303379361808 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=33 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=94 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
