import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,59379802542092,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,2911758290802637288882579902485,46981746710,49129230359,62014132248,49129426969,62014328858,278079800105610851337310235,389272487235612,406864673280029,371679226531870,406866820894751,389272486318112,406864672362529,389274098044962,420060960624675,389274097127460,525614076891173,420060423622694,384874976874535,525613539889192,525617834987561,525613538971690,406868431835179,420063108370476,406868430917677,543208410681390,420062571368495,420062570450992,3268289863133344099724308058161,55572860978,58794086451,63089053748,58794151989,63089119286,63089512503,282920816622902522117689400,486040249208889,521224621297722,459650894303291,486039175204924,521223547293757,450852653797438,521227842523199,486039173369920,521223545458753,459651433074754,490438295785539,525622667874372,459651431239749,490437758652486,525622130741319,455251237245000,525626425970761,490437756817482,525622128906315,490441517404236,486042933760077,552014168559694,486042931925071,552014705430608,490440978436177,525628574109778,525628573192275,525630184984660,521231601340501,521231599505494,525629647851607,525629646016600,516831405510745,33021464666,31947067483,31946543196,31945494621,33020809310,33020285023,33019236448,26577834081,26576785506,22281818211,3664450022650534889795930886244,66311589989,67385331814,65774129255,65773604968,65772556393,67385397354,66311000171,66310475884,66309427309,67384741998,67384217711,67383169136,60941766769,60940718194,56645750899,302267762492004626020765812,556419732115573,547622564827254,547622564302967,547622563254392,556418657325177,556418656276602,538822176313467,538822175264892,538817880297597,279308438048894,266113761120383,266113760596096,266113759547521,279307900129410,560817778692227,547623101763716,547623101239429,547623100190854,560817241297031,560817240772744,560817239724169,543220759761034,279309511921803,274910928015500,274910926442637,279308972953742,560818852565135,556420268658832,556420268134545,556420267085970,560818315169939,560818314645652,560818313597077,552017925607574,295011697808224143180173471,398064284766373,398065358508203,468440545136817,30506893365331175986269552153202869,468433028944059,27585315141255268490995351576252604,36011917996005155180736,345287726633158,111413072071,102286266568,36750057930947762262220,113023029453,468434102685908,111950074069,102285480150,3496097431895766654288593293527,32470161148251430588633,295005647095979992025796826,297431763849446150641553627,3723878398533872666546276143324,3723878398533872686337485443293,249909873983393047769216939650610630879,101210689760,33207976841616005435619,101211738342,11151728447728343269381988608708802159084146930,28558900489821163078034899139006707,3486193907448872443835126157557,3477198968457203958,20284875877634163164006128634532092,110875087101,94768959742,85080165988320244103218655056420966658,27747505070471363116819264557584646,27747901236672704834013159349850375,3763492480381300689674971222280,138852468925220766119874317671600153695302872109330,32470107067667943395678,3909597323735077215,3909592900726428001,111412285794,3773395996563080669823899799907,696982703574168056091517481936670884893031,1911606726309908463647973577065,128623295813567179870875692030694344934688121721197,2738401896146440558,36749247256602929566065,162183665868291610893845926274540933491,2228558062140731386156382589307,309521907741522755330183548,309521907741452369405120893,10385811967347694962967165753135487,2466237714718169757560147808640,257530126738967899341623683,2468265072334999941,3855294611787321734,28558900489820572764194748492452232,2828570663970148749,305886126668049698814071185,379621450422038109478523286,3369037809532735895,2179001770663443881926211047886,2179001770368223919152820294096,5689261061405005936218692988183315919612532375346135601663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1484221106341718649642956622730670103548574685584010942976544832923385236247991577270940004549453345792246485691417110167322565842631927886214440297342271756374379946401384213276518271917197146168267671861650187193235307279270155969348462838790074726315615032629097131064067754531742603494162895041065862428752158088116821923656857376080695641618120608105525627982925998370685862664435119569125747222636290240007455361297955585011103834425379934677363831086782422255449999051062653139053297073953522754969197575437317025163707188098594786131412149445884215431994263253870363914672958132862005593671304172566953031299569795705029825422162245748555568607899533610901874358045654841237873695897574644549805035727557199216397403244478950702576249093808244648713341103731180633141461322080865828651645389138070112035868035087565277973533617321302656125250695565036779739564742436041927743874660861938330879334848392870689169839783033474966599249037676100058562989060948744942398835046365368134753775025941094767694741640769757835234676658839554745166641367231103525507206897093858284346895552315179778393010195523367788248582430677384427571925136153124865132582210549755292075758067297347700064974488728942865923449801645322778084741052560866719554890202016213469798730476677011011496963539986949416528393038796435262375949280612490886236007736527002745544747583048849725112370175745393583435022092376760298490731742160120122668129866511910227181727891998640388160368857036106686238306971005412857293381646715299779140750914901136296016052436606383556586859519913721256277048749917400104549087403974736518678102609132760305359594796992651364439877003544924813794135224478409791926614219073330682581319697734433322146293581287027509759995075226245225510425476763366418665275865906596800457585114227447881492529684848776194504642628554284285143729981336927879234169263633713976927209452582383641851384905129922559057230237087318793219927362231970639263251229207354872055285728366384619951167980156140849057712409539288305725532504222035420496431647193628994306793474024472115388548867741362573500274262976995044837971473567255565849233977052880020009504281363618498098793442453598318943364458140118728420131984368997104115353216932223737946928176194520937061654565635009900827527678532528189490190838253874801758098828644182666198368940064814409427102883938278112860752058467132315254647956060615251292566073603961636705217654797161735977311511117657675029765741534628819884457598616206117682437354673990624548503895799481897048287238523465571465873442560431709485852593868960910074936489158947640289590293694088215921620546158687533954257419172808359579172327608886714751688301546602816071094718554615419350875770809031107365465992020630708735425427619204454628234783897362930211983721907069154724494758493273943707100913719219635357605693382758149794077179992922378592045576910806267670034850823175950627887987773265908700432585508355409447808449345590108952903996783714171298729693123847489447644676727287839549267968496579476235723174287022855312055524306219124901940280322862914225991695411190490825796073522139304599315073331209748054469946604512708696371090762326864762724262903909252489971380725491283707777047461059968452667644194548684956730523970756051310041824417012357838752195499964190763231605891306217395727792050601604620623827428538540773051433409994840850296731811026879020944543983983371435273946977740258601446108217107294822474297184397225651317370599715610681107068740592597892131985999273214007443541383532490188736909089436179733691918608210247409376945084459070977857410484271860498101090439815143953511351324674)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [84776596149876802209080305343841342619630334022145,3603145811899355650,25962752096817538851023880478265859,295005647204097169408266760,757356370195538133252309799391474849563344567402074744,32027385115321048404615,30992789678531565876372492133438088,30992789678531565498054730271527562,39195906702,319167042423459685991584399,24795162540335207420560,29517817253581004346001,29517817271173190390418,29517817271175069602451,30108185121534821667476,30108185147923100734101,39846372423455736304279,3711313577287062169,3711348761659151003,3711348765417247389,26861305980577678693022,31583672463447323906719,31584104822205959606944,31584104822205691007649,32173968282603196322466,32174472690159777059491,32174472690159508329124,33650104160455031427749,33649960036470056161958,43388579648772437709480,4143711926126645930,3351060798986621612,4215751927441756846,4215778315720823472,120960507810481,129756600832690,116561923379891,129757137703604,129756062913205,402469848453814,411265941476023,398071264023224,411266478346937,411265403556538,27452034198080779260603,33650536567599693697724,33650680691583862575805,48110946184425621394111,3855534333513405121,4143764709665116867,4143782303461774021,48701314078768254816967,4215848693592888009,191337842971338,186939257492171,472847183614668,481643276636877,468448598135502,481643813507791,472846644646608,481642737668817,32174977212080062010066,226526510551763,235322603573972,508035851195093,516832481088214,4215875087778288344,20771713134087215073809799312282331,4486062474086585052,30992789678531565876379095108883165,3763488852275532137509664199390,2476177509891185314930331718373,2535609505025602480425011155687,2386981745581888718978416481004,10883961595050997543516239848597647362413990637,27747505066844585657975389919941358,401551526684218637772869156479019827300309910770923081423651443495,101211411240,401547308104056527483254398257075869583623388062014794423483142973,1862132127383825342005737649078592110105411,111411237700,102284432197,146230333483212245243601832639456514887,26947666793245005996308987365084115890796635575394107710332311175487394765,2179000561737624267297036571599,1053715655224404656260171102906525287379524951521137620,6179767404519511051716234464480784988693660292077326701532,212794558696984766614901725,5394962040932800067201897613979969801031544734059060433892,2149321438326321377866848048104,11151712096894279737106813166867458809428481013,2179007820014908451136674862071,51428270746474249407526292066056466903282450157769071364805631]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3248199918931143354535232112458084128643806918918711541674389499185733432548357105712451063364538734170813784782537689375520602573191570439952494466192257549460458105014224348943192962104955585192402263433441000065802997446151516229703899713253028613440284132334286024384810559407726468708846514406623812083819859243953461746777646688679433548326660744915386508015998240013579930542734517050995267737913338153460220423379301668391229736483689834541881149499965976074533620501787090309783073575081245875553726571707790058757127482956844896548747824827310869642450465282981335073719525642590853284798264791526108610617745342853040169711271376150948485972816505971353071004705150121072952091166567298694551969999241028272708653920379379886729129369860729091764615140876421181990911220082280175341913825889982124642701426520921915467999812338444447141997583973510717290429011563115574481902104258510737104513674976921925413390415959529235115052790578399532886309259503704000509795523225023724150096073197565252675630298126690416259416751442471280814679057186316343754371529453747608653652530098113024130021014067773171415469058385759710184672515130815936168107796259224758492004271850270495258704434985469241094432702983177278146110504820436381220952275675452388047188892515490778151833061141932718749336971846118619481702971307702210502704334189097378638916720334397299120526724054991112312734648600903560065587545787670744888653924504994902086725662027878313020175757792426125559021304110920855887243223864632794854456970466693522269054909246693563232888938808384144679572296860892252505233200827023500367273945067777905869506448097293171525976995664466770794908233215580331077450395476600606338332039306220435600466666864587817575287933681405773215672274988025151460804980700599310083444016392897615311537495297568331442741440302978703460779480385643026838928124293884181857921299503443654289016383607764929603889986282534816005560472922953898761523421031751236076135679084635917343069425067865130510381067097715373486003145128603380582389711675575347355753969780550775645695512687730693374798847182005069325300133410557730046961853014184753318196303670578810838862309986097493524769225887619587850996266669124219412834885493349634966615817371676555005126937179786425942808200795876992412462505993241170650722291667229974449414292933356351377321146439322185542152043717387992539243275282164921600863830114482357924278368492541940197243206034280739421985659388026964363405390318427608214867495255615601154831795096624853575582495624655104661223643364665461078340251244313944062061369718957962861273428732255189831336684790877141754690202877313182572117607370170594750834538754570637550381745826959880277064368695749305431631721473911764420037756172733447736496856292058141096472525779785649816521776915539809627102397066113590150730456380225768588619888253978081372981184511851145769439764395073539819811960197779439669033125995551252362144610756411049344108618572379788238230888995711635205353387616284607742859834003340309335859934332482898747521423696459473400586622283249856344822907591157232086550268)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37635699906033354150934,92082574360,49017299610960608409966047885532780967758145433334992280655025,30830530399283615123786941785871539,32027385062549857801397,2416692306082340262381890442422,401549718584679702562558472843937915039961939655247870271469032732,20771713132877993998183820599858462,2466271564641497293737410827552,20771713129250330392972684065051940,4169522296563682141103287571750,3773381483992414502928971339048,3050424501049752422387882792233,2466271564641623431916009690410,419653684047074223209553838654693453721373265296306092198428022071,15701586729957516055235879794950007807728588109,225278746261259907621311484283443046518785719725274675006341797787789597185463,526611480272997516203821086911700100134271334877751807768868066759,301058541002038669656856009,2466271562427293443953771582933,30830530399283615123786943664920022,3763492480381300654490598872535,931830060089175759171796396586638480234035860198762725888154964952254528334049007138002245630529083381247]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 273934439548250359849765505847877419583925749452736440060686074628055791862712333801722324691602259290839915601670273174098212538758535764525478619037238362704544134998988788816781785652140024818913129945640859600012275467482501694082899496821590677524505192526233856678846162644571108544875967046857517304113894640974112133531878681332548562230419667177021554423530645792492438158051836991097229069009588877573224551640826550390800181770931877980311495281175529385545627634521506005383802763149305460385733063729917136330057259398589551654376690143914037346642235942703659759415149680386218557714407009806611661441070767261496735552248690139711571221481254143166405781282913873071936039228582769806043721142244512313798854988053777748299117072688577738563658748319467745282865402251319530258703541814070629632617256966575659046285407059428514903466147884590494913962272294391078672737937311005208812862433836990072218743683323947070789146847036566736219048979488160529652797348786237883479962005958949326705899317976190368374809764643532878820001740553200941760473551837230836488409704509773649608357186832728151847126044970393050557252443374669387478719079621325419794473347255748828857727650231322037611315604424851664689472375651262791926877968357664215747889697494273920491267205776097212405778830000817055266445645731390683074603391147011765668161117426150546996765741474415743227647686136874647520867711977242762158858259710954998792795861277801353359156015770166419448395776648700173587209442475708653415795944940311227513639305272877253168400775662438130216975050639197353747921100016975372251672862470686338819364555957992804970143250429895593734096763846215104398720237365763534686624380940707954465266218857384210751482498973350288435075779694482575058905245296789264896714185111880601543064028686359997425471093576945213219800884862892160411710063837786421542030681121387980602290148971010693016735272769644746149070263339501267686403036052577072986622577130968290070290578342359929084056231268003053428509105467393735615085517003885115911410800260438981132819942557772492324639662582768288692914657972403969262319575575101428012875289914702474444823025968485080160677703819923053618225734035542064776325192338427261185540763444910229084862288239661139807999107321503332817497661399692444903019086126525065837511154324398543239496056965139253457346012682432892108886854432494218424606069546038475269163363474691188443946926667014271317841882605337265904861855384680090322337232548643383820231182036139145052487308327484068677390372230065000918195463833752892908594574912474076450169285373031727228014960034655183761967791738545249921207184822726722453501626637929429037739794648526433641510845236574032184140119646906959232309401122847144666815525256777915970641105135279565040539110984279183832258045)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3169357424292756897252252849769,85080896432399607344496919866110645878,393640733709944,3224852227480262266,249912470448704741061580539011792639611,79295964639637431379661910281873190269680679818879,547623098324723,4060598090105047969224826230516,3981650504696469237,295005647258146966304593654,2476113429001218344078231377656,251482546378110312668206841,113023686394,3496097431305398786334775842555,468448596137724,2416716486811801317281138251519,2846466286233032448,102821304066,3793203032468739777818262509315,696982703330798930958641585321491863443205,9087618921352024811394728581338889,102823270155,696982703574227489305465317472948042209037,2069121502376488532262019579972065099388695,9679683183549491135212635532455144254875277087,3723878398533872666537954481957,309522645683396082896181050,4630230433353635643,5689261061405005936204069127321560607808632594081436309311,297428516934245611226208064,295010370129103360006690626,20771713134087215127826616226355011,166173703189637101787670385428721014599,309521907705489559727773512,110339331913,110874171210,20690533973234595540424794495194955,4110115682525797128192438310732,2535609509748563508814213519182,696979375635865440794415236090391373354831,102284236624,80392091314101360415056021782787210102763183478620,309522350427347328759076701,112487012190,115168024415,101209380704,114632464225,309517775202462680950511458,2535609512109710710468713060196,37783526058004213340006,112486946663,3733781919438559667069225146217,3486308759976618446889656784746,169494257635361510844028435956245075819,277818063226805817298431785350772955029,3387146614605051960193750603670,170160007765139486311758703506971989916,396613204741016706501917266449126444863128077716912314960472086526,170161711438020126048604974039030962175]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 28109293015322922364125425977319647787302618036524336861797621246548567803422011276605171687670914731974947925758664489351030677942468233457659072787719385311483280489655036214227629381279351343282509660612108600189024009459146890683779355551125626317795941366460094486058408854710496038896570885174879665885414480885408856717291379396343189990471295579295571545361234227797978820063915686644423333649771774093214487165240455953416182290306051553717811019858261948046809446025585207988293530904622359986420606285107748369000439677581582954329639387979413072750168905083739333673067228673571248476043105979735205723242560417771705352245621710165210011767309789210555492619540667063545043471670876908112951712639750058915860417324566201578869470024446313243236181838547725123551664292730208515768241243974060451642300806598747487726181199776869799649999737993117188987683368888613143044535216316340425929211608930020656507456922917072283118154218256787876460310344432249607602179705294824846495619115063762033800819387499679889674089635094080918386344688873995425726611195569265824076699590027728876862186084545263496029553381883644572565043403914921882805489751729718298232230718471948561081978387477887250310997472647592115531454350661531515429429596915111043698658412078838307663939250860539723847511319326829817913895970261578694567666372698798133261172717129717766406956745418001236935223112417357159592573257252876373462741735545501519463297173455783430800791392874344785668157429770417989615036947435775272070643439669942500795503418828809174438234606868570977578316233867742433853232903931077134344655608363064043936628419234535807374928868689475418876178200079710106622011680488165410881854922876785987576925203317646590146185756884407849378938944880051200221040356481478383515901465085598944040495907132090828656244312243683606637609001881103346349979982754380128426030179013607620492995502967771280940559200207643081571508503607848696922752618717601380129664873393215965542745006819578566050105308207884996039738549061224893829488022721699786689074143800022839610355411730957084577456185572156788335370449404132288523327183148238321131537732020611932062755218024805590551758231087731577251982660762719335396980094845606725704688217680674919092469225390081551793040727603661809018924516872357655464662722998827289377110314249811657326954621716085968063319949458502310857412844076017560788921234386439898493671924446997294278147229526121401089511016480686931019888539557940676689374730181634727059037072438529531198034443231272515463190704255178634266690553348969429609402905319132333263661810455994994093959619407419060041123681642063475417429919794160859415824607958359700371734439603790677945087124768990939491490763765241456209373037083502912070315991587646180763969844463565765506982919902978067159416305836133999423388791084046319666886752828615749696647286224743370811666884629316724635209172218736104991469590959590224176212995731639819852207095877)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20771693319789193640304440762832981,25962752021863400147132920974055543,2535592584787088904005767174278,261155133526665655663466638,237277583079404843588110059891242178869,113021458742,102284040503,696981373615926288814909220071280999536957,309522350427347328489658686,3783299521305122741461758974271,3783298311640982981925326920000,2416724951801295813707712207264,111949289889,2900663432448317865,305886126668049698814073259,694489873920272728575506689484113264936657720730622385,30992789678531565876407676505528754,298635670749404501880969651,84776595937513352750037331154818921284401545779636,268413411711560619584592311,302259202013680962824378808,308312096280054001072413115,220754292464857735396834107626819250245856231756506974374357124022838852229569,2139403405146746744934171711939,26947545466903186456355727719236224971542319185687044062758248524114467276,301051014243997462827768269,30993433484732839216586597277997523,31732021037371931007445,2179001774795568617424694122966,381794824928265496855788652157172233050643541975779619861877397981,308312834257920928134240735,30506001942105612290022095569295840,30830500685095895032009041818556898,301051014243997454774671843,110876400100,82955901413,92084541927,113022507496,91545836009,309522645737434884141357546,110338546155,3909566521305733612,3441099793833662957,3909566521306520046,94768896495,309522350517476503427226096,3333000191993846258,2535607095586705378292838963700,86177913333,115169991158,91546622455,631622565933907760608991022519300987165177,111948765690,101211347451,309521021829358088429115900,2900667845796960765,111946930686,2505891698054917966436411120127]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 12551096468652722179119790297544836853430110766140622272505785477678722597189015625148523721399649007472323717979919822525246597189947851401881722614167540768025622295369172473730366571553958625950386920760965139853771053279965325647996114328399904597655427086069447203183976415945059599378824091490707999788431603106819633064606614907501236152581167382640265784705882079237919711612614912314819995705543180513978677292842561771900691372062927756862295575220275224515434859864527494998532332025226240982504576512396466787554220568868277314846248043101657592328344382981704716831150444237642927411882597472141091655176983292169284041384018598141063605179953236496598718158374221094238716558660134347012659700931927080430471659681178091740264721258324655225535878282149738108960922261712044873917746130987547153648482618889641383555865237762378893963421648235914915533928213109891601709314670474223037931733199378251393954846641687772882543829607800361570923427021090915350199967763114271432154884519431645667023052002365303681293005995309244246986465422438897054386753698820350593202092749427329800709711464472522519549023585161503787769896946752064383620848754015023663406221192281417357162078773314575750760129191305750956495275766539623272395629665869545077581171688708190477324210913013909719476198033654834616183095531707920871269187834494915449909200202260419289606206371347218357049770597342566091140635088288129427673266967563662978836326542540821007996647717111680757999324332226109431448564349232000638886302217678491622241626423686044927324116011031336236928368804583341594452505618441824570859569902346778652471262762313091787352071218512104490646078150044026549930288022964158253630134912477670354817529343659349887291306764459107004083625755157456117403658681979083286801811705602624641242034964690318727157796140433414394745593256795773543179756205341311628440773219622172737100354247710604816149110777375802109478355803432698134366829926219530705330708645219605591444404631447959311257301499869238106764938883076323217808058365800265280910828882085665084672480658190851838069750923057736566357990461694653360134889977492118682528117901221269765043532332701725527618757054163453946414320711624705723930136717877109106087343504370852469214340524996439810699759064840919966001142617327076795813051953320298611926381710776608411139242645257266803229461119178326672250113926936487688303652387444142080078662239404860236952878540185768856717132178090781201381403117394951978339356101106646405487261302859640338826232145658483690105231571801208846743980142967889239688696340000497330074964510506148526085191300127549437509907328127072903857920127261043655244151284499611233958179597862498127201497303493645690622689292190595216854219130622791047142648104569138967714431321565163080517685933687808112916554472857110393811317937726543666644169992716645992225606893050481655285301359949659793596024660708286914642484923306981633270653733121564384753094771536)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [279293744178296237845060098,111947717124,116243077637,3441099793833466375,543216461879816,268413411711560621195205130,413470488450011326327757326,538817878432272,2139414284149948771611616123412,309522645665377284733540885,538809288497686,114634430999,102283254296,3367343204000553657863777163802,4053725690921359901,525612734585375,101210298912,4053699314453060129,3733769825604958437173826886178,3367337156567550485514051787300,2828601454055201318,2079929089491877701312470161961,3060342529211794655077980969514,393664624466475,3367337155829644656380692011564,3477168178373073453,4630195248981482030,1916638458125018507984374061391177277512242,272039746142106232361491003,115170384444,3981650504697387581,3723869935314923325417062144574,84567300671,3060335275214119078536250464832,116241898049,4053699299419363906,110873254467,305885389230775280165591623,309521760131528172884662857,2386991418316611182935186610765,30505942512520507894589773817059924,547622561389141,305894982708713084797327958,30505942512520507606339600282032727,4053730104537193051,2525703575124884535462131931741,36601799413621196593759,295009779743183624014010976,102285089377,696981374102783342631869197443093026708069,309521021829358072054553192,116241767017,3377206820907361338047855204971,37340551996459176794733,30993433484724132335303426693503598,4269795122701572720,308309292032646041167403634,393664624663155,20771713123204816301605542233119349,696975387951878081210207442167602361277047,4110115690790947402684741458553,268405146561409287078222458,327668424645244,696978715159736629234064565714914112051838,2337496786336146917072230193795,3377255187534002279944459917956,111409928837,658863764641812813898437478573513919568519,305885979526554850129713800,24989077507762982923831712154262153,30830530399283615339979525578431114,30830500677841897176270915827014283,30505982130228542017157719531494030,5397411977226668260492606669339623680289413779,309522350427347330101254804,5397411966592032690811538443923233571445807776,116242684577,301056770132437247518087843,113020541604,19797543371422103634332423969348277,212792345033652725940263606,3525801946881099899862286211769,15659604967093457588579049094683323,3350812277410798268,301051014117890070554483389,301051013685478532941748927,229719520333741153487624896,77050190529,20284875799048671740443613452081872,2228553230422868340097043962590,35274264416836689205983,25962752021863252519082159650937568,30830530399284500837703067544492770,2466273990020489118531663436515,4238861454876626951274250377956,308313423688925805147921127,301058541308287843707919081,696978715159736631650144885105955707689707,106579598060,295010370147111160102132461,228510151251755411174759150,35569466286038946716401,5397411964598190984354390587927331351781055221,24989077518643758166336331831712502,28558900526089675608296515823442679,28558890615315806407566541582211832,4323598591941188345,18256347678913287934654244387068668,149556000185657659631186443031540833024,37783417958417406106370,301054408534926234663262981,25962752096817538851017276697516807,2466248598445738116050577988361,3367337155091774904431989627665,2846554257901984534,18256308055159443653868521228507929,3723878398533872664338930375453,3723982367187467326339911818014,22717170371062338806881139238247199,4017683700299799328,2139420337929748923379275766563,5397422868256251734110376250063887433432963879,2139420337929586730020476230440,309521760131563369876167465,2505891698054917966436410792748,115708173101,261158970269176840963726126,309521760131563365849602863,2060181287704392399250813885234,696975387951878081210207604305985844943667,25962752096817538833002884093713204,2535573240645719407059767663413,305894982456511505664252727,229723652836803212342008632,2228553230421985696149980945213,696981374102783336584288512231770889919295,538817876073280,4630261234711534401,3405119383649786690,24989166711981803514082005567019843,3050432971794649077610860649284,15659604969511309263837104999996231,1677039787589145493184710281564888775662416,3387150241382492785279350119249,4486062470865820498,551988664081236,3387186512698874105117072890709,305886717450398385488665431,3405132584231770968,281805747016070815818368521879325121371,19960119603223666601579153784281948,4630248025539615582,301054408372735060392057695,2047364698541441415170712255066095569476449,205376111140952779020607747143664016231,35274390528624593083240,85080409565408419409273415886410095465,3723878398533872664343494794090,28558900489821458297999871284517745,82219102181609616216117009391727182674141669792646,3763604910925408868345191472007,3773395996563116707419159272328,276875892503038181134441353,90623450285448192985648392498238315632123452103569,261158970233148043407825810,464033369693076,4129922732009881355036944898965,32470161110855148247958,3367343204000643734258934487960,3367337155829680722565669723033,2466237714718043645774659853210,301058541308323032106539931,3783299521305050677263940033436,511845829367529386793741775046173029702557,461828554846755164491029406,305894982708768070848748447,631625222361400860410559277021735380720544,253902021312825652406754210,3763492480381300654490599136163,464033369758628,227301668694507496554765221,2069121502376488532259658396724028643089318,3763492480381300654490330504103,168831915574386437210405419417130965930,25962752021863695313052498836102059,305890112173789270858406828,253902021276796855387790253,1851340786573205404646491160347910930570159,25962742186043669650287302456286128,2228553227175755047148752346034,2505885651211994240328923126712,261159413819881673613482938,2047288275071379202564536148503400390859711,213350911158652800849216742856032132040,110337104841,92083493834,4630248007016651723,1742393945000874939382005333612955840814032,3377240671420984715371491236818,4485992089236020179,301058098586432271553436629,301056770294758174899346391,165506411458017094789034281427580099546,30992789678532008598214867998972892,29517763210385475902429,36749247195020614605792,301050276302176912354679778,80427705743796209186721612236208446435,3179184782133857213492353768420,45803153812212018874504323989431710922491909462046297550887920,5419550830796021552959839837841738820487604361680977533947,4630230441943571452,3763492480381300654496773184509,151280673870445620758574975965132173845189538552831]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 44962125758215647839029606624637815503025494734945445798392065644758429485749300969645641549814187527782306868543277854782356006380915332926167842097721626211369324681123481391654023597408401619844277909144240600520548536543411483405677747373637245806205593506902191436183572015283688207248291767224761654668531439784832313472157880409144926375583312709872535088120397524840492383809968909561147976385419848858688312719222206847122518609430299793202607076817916100986648685432908922032948276588853667408750020541046039997582619869597721560027924832112511856424495020794527522695751460764695459833816433323466477420328623234572959911113486136632413212993977326285401699269270356668723932959228873900523320517251336254150719830741223936997597662774402444834827733541179342359759680549810176073074144878961866775035218016065561253098990563823265130595068421230015915214699983805115934648513577119859019901727090458906303369373095159363931890648124461333233972810100538247621423570554145556755946031652086493672296418586317234801266223151623089155509897962509413659355198012516888622210840272095386371290226901491747733164905039787202466982183287488517626028767688696914065541253665189469722723126619300632289258621105961224353974889831534314458888882007379627070939250742838154226778503561201791032130937599789639141528459348768342719146021339466217976384620167035296639688137249142961435002323774407692087994686460926723784681798035007103134504143057663215912844439750169784680974084603689222117606767306022783373230701802593095768195142360783221689359023228033168202411276793865192357825854139680907166583666595307158363554654801107816481855689998492980726158024457126402278250653791415789128206962966125712347129443893816058405078451130004432838019226819655842144690478997148438861568759276709120685029708707931226212952016624082443081903070813693183139472141123077010088522295805844415156785521561030133171161568967272173195100933096489669665971072084557482869968577402436609128248810092300087412930895441371864252019824462791500853964815750567602703163943646996432276216092647758202083145306491155211788458657837143193611079312462267362076934173411768007137398119041204895223698742788760327912630769269199344240714571424171068255677316841263674659388024769534599192001485778726939982925327635430705329423226230290451161572087858652366965130211041153204717025578852746175410964867414716230793262672546647803032828807809128780861894941840773013011765113724829384040570505639746994183657353648098678373367276106325913393473936254615892086321911918332087839222399669143386464346549042959680589242349336322142502848485322012320293563823495993982614404908684164952151085635816797564155828443128909858660360965694486457043795180922847859687428242808931952097030133261138571030801689599861695931454770290768470464680381271627127840237629539954383183599063156385090466749186957076942997561235378690335125772001394912276207881401957318186720636263387481714247745166700356460219338237166681776959324703708185292877219599889939071617771179401346180013680858059857021055287490050242039924503690676756398323359342465189750428926625578740928713029774943645994569616063504220200174651492827390886747748145474781919100238353252828027382810304440683601237417125627335747286591558439108213961252687239965634871544231758696077352235290494606044607226193413238988172708957824191483302193891707633850643241755715926865196661350982542784216056647440576707311640507070031352965476337303623041736887181187044414013373883742209842840591513867110723875708448522461816141302558537383027389867488942307679690302239376017388146993007068725623781159792329230039010092270036)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [15745023091536398202709564798879574753651923972,2525669720921750189614031707141,17850659854619059009275737274326024,3981527350535789577,146892432085930503468685570847589276692,268414002115584923433704469,696962762638974782829834699979537490385944,5709649634588562268607797672161985380414725149,4630261228268690462,168167706273830821572112055185643936805,80757600544266084901756893431337685036722810919981,696981374102783336587683127520880899267631,277818063068330149456789276096889232434,3733767402735228284338795322420,3377240671421092814961251064888,2047282288190812301547500559860902143990841,2846404714655751226,2069121502376488532259658396730630276258877,189425375231147869802389764286326643779,2900654636356607045,23762162853617411595335,105505987656,308313424697861878548536393,309522645521213707139390539,2535607095586705494855033199708,1388512247835126613277872443536697366158513,309521317409670403855228082,275160580959274943605189786606227823797,78562805465716443806727898493126680074262558973119,27585275527173273435013798521609408,27586206572935639493398867787685061,14273865431993353348070682093730044500532698315,2179001774795568617424693632205,20528274693987530789730627412204753,295011108088938316237151443,309518217924320462598315221,208701534226686264848368706165713476825,3909592909584800986,24989077512599129068293972283923675,32470161148255189769437,3783433712218764044866279120094,37783490024808610929888,4594166460012502241,33208156686498232376548,4053593749522488549,2535607091159018465829089352937,4486128434318417131,3763492480381300687475947511021,694469411068465754450228393973735807752547609308732656,30830530399284500837685474016795889,30830500685096632955806379701869811,295011108088938300935806201,25475914766627096899847910121708794,25477232093217512236695174521986304,85080734113695608073625505294596218117,30992789678531565876357098164428038,2387020436816935488611519831304,4323721752278637833,257530865419563517665385750,1393964077190173596047091837218573157539097,291385068013400438760283418,10304702164991478401066422056656157,308309292032646041163242788,11374420037250576941037591464803903777348164921,763324407358723901857627744488205190020639163983240518,694481834233889050798561393978499795600985310047411579,2535609509748473419240485952893,3367337155829698741366789119358,2535609509748473419229479869824,37635573774458804379010,11419310163534727928392218196675337698314853768,162184477164676966329528653120705011082,114741616421123457884338242606159006992944555531660,169492229374503421885751605616643448217,37635916100809458982298,251480184870609704674925979,37635663831053085711772,20771713134087215055784415351217567,227318677565578017557153854616320646562,302259497341747723753037219,2476109802223597352983478246820,51428270746469863965841418960250176566391359641579014228417972,51227354412167336003626922179305677203250190951463747401981439]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13067259357738285501356648008732529252646112741951803760436200972408440639209696384656979952959689244954128965406100119768345161563397162303065061632956260057877621950314790888178751232890103217102464671182072569350653425691211925490855210133238995134369009368141364411170371784135777572526600942778933169844607866934958229706190047527985293470913712836389622271432711726647656869863822351749173899758117925813762134284247135107730932308687700822067070680643111219516667268724722066237009883178759148637858182951305305779149621348641528899051468497694620616276992641476922425377925735518334350099205995679520522073001413710876371258095685042993979048483676615949451145887690821933775320184917242110482450607548066529721599881985935469241338578125220163301684788582567684336374675313840457339267986591591129630126076534386742175930471534943092079149019902025894057603237138921457122192437662098711288799200665697604589903740507996677815307189655963032334049753518326368472332996037147334438850007380390461382254959315456651341098844150876391751586927289419594774291297417097776579500339284240487501888899172399629631723980022403021571335493840002364765634857526269430395778791762207851113074190694889522223194673480451747594859804842832240100033924172458727303639334097285744211526978268521706703778738139610986083623883288114309121786362390769087133770267146102198301432912950164534887156202006139043663390872027874403430894313352509499463875768063011311369511571917588670192986959253920812293930043217691600585312628961972268115497172408803563045493838589838667202444518877313553240397644878620979909217655083220353597926166663131118159598540186983598849554730593219540336445504460237580074457374714506047278049400367935469382527407911113744637387966652027302713280511709200242207255629585625897263367572814679277361854286651947079293503822286003515855461103827315451505888389254380699526757235262271003065482950701025982712095529045425985569188273050238654312200478616546272111466041796975696137639944184978661441353002485891039015420336921304541192035704054943123274418115174974251894168876944228109190056095961994646113520711946540942429367600911143850495229862541928748407792646045280786855147914711920432934838370440037693487806274455099912024665286691374497999553793696920568259603308002953667514628823290241395534899214599361752437109667557156668715501361561379567606618307263231073909162888969797319009323040954814150573974837935774513557785915073577844010111952363414160891024483240639773239653839927183424143970118754122784146887562271034670610488534123419199144943780972732632061640471222585449921069379846085422696685401605445246642209383874430150392955455065814948833507298489942959410835285324940655642817789519104970085291938716701980127468172586808788823479032885758409778396629557734764803502286153559569360142045809525071922118097704479396229350989084428034599106840710432236634039788845956452470604689124446855478905676973515290694892671365193061339543236938857952477158817001269434745747110627644)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2900667843649478157,3050424500902124420003460685470,301058541002001273374514847,35274444571820121530026,37340191303813672115886,82955771567,631622563905409290578813469398817653268145,3367453216250228667713392877234,23041728506161468258095874416713395,170161873984538946456008863838900363093,51428123614927877367555629664951562926574040071540902487269211,696975387951878086046353748768245974441858,51227354412167335824845225048058524290118337418441076121182161,20528264782003407333726484861591512,102822354905,2810459481594175450,305890850043303696322568155,305890850043220131828047837,6228819237372795597559824603025893743310483418890627751928,86182180111271453100173096861016277477154262668200334596874239]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1749291502439669643372950686081186644244442753979252361099277914906296859961930414062215558176529276863081945578207347919434644369643114642835497830995925115313063717899983437077339808829247571385760418784107963304870540114347870426671358978370311057924854922883586410351934498243942187614492859221194195199574903664619726964303993800762259516917168433761070502211295801989097268671936578540933635376921870618867359338480898245578288486480685367056545295397198433650111873935047207768975806290727530838212879764531211306085289873885321540503012016522606037997947661821627940099705888450666839178517580249102011479685403363298406528533040224518843925216219435968442132918862710185600493906458573366998341780233510958880354140300560115243992493112408248212141979565275993814323366835708299158364696736656384862294032445446415044229325272226513687377164163603536107702067598986810158847159633372405463629231730437477068190561269924188118029828309688674284376380782786100761704914828457894711270271363783808665496651831764735588651408388949516675380334665003671207207897341858002835771221752894942089271291675470146764788672316765506796019280547231198300338605552992079520674053042930105328330566969309388410180889240586737378417594329590632009142820310730500434055656814839611081073682502705066733215626911498958550010785988140416778836389678017782419307090535598081719067395622638261232718210872526231963285587060381466500993521715607706320236625528198787647876653846962803165092641964545078982566959312865169293186481767411306786468502038038530470090763944909350359843166304628654142350664799075247686878075759727643224888074235653810419459794400421052292149037857054452648121880911949619106168294124776440469359857149697616908192339174592529504033612417965895309070821914609160006847038181166887870349812549298208313208996602822075380974274366271138193030257163527588612259437426521781261193449777651166097115012489834712443691149899879555018685656512816528624104327597743537594943596139664149415033311167871963235698474136990877112619892292772962701231745621180475562106871564124398099842194928940592356351740170189174227107175956363782282799563883181124072291193686838922758955230467804730282128690625582401363645982267020269364129759885607431441281936972734225479457342586304702614839990879575298984071077818304547473768497182105149812800642703604170019457370711434335323448476018302141189902120865229441919523654336373334974794816194200875069056787577939396851304069283448362734340374187040547959793731978040871260581387048279272020906218922300682613807069601869355571824576108562229263546293886613242659819986109931304230684735295079008736205505161918238612353271112444077871656820430627284985073149790423779526258457272186540812712006503519997577070701706837218907774776838034867625393593081939198804613307173141215318948)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2436534410725430145578361462904,30993433484724132335303425351327907,3486192702064917774345849053349,9367570668029499707731476739769147389317291459061530370221,3410823284581263819348802617942139753473008338337493055276837673279762,11419342835955294181759889818527403534814978333,3410823284581263702604417203358947373092214822168984515915860123492685,18733644194633106411679046253890978254909219156,3729330174547206486,70712238364488174925977890482771198624489848222306039254098372,27941464347289713232625321162028506100187320464855696699783906825114919423]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 53862819645845375856369603850332521037524593842302590304139135170858874576391694249794046260154924122229612168899485223607410428070979737601339319549985615191531856505346854732075642509635938609491497377475117196153154638739734239314898515372451421517053950184590783637107744583712207242921835892713409281458457299702213796181055714693380341107472054156989731117322943055059646377414192267508667357093956816669246609532136844654578190068305649578751363374047355892962777289241100302070095650134459930548610409124419991411831570107790109312372533131475300031215677809048596975234438732500539261874858538014541896574812059279276533858119576700174149975390697354280741639672296231749447556023652759342572940965075218049600314620478005468619980318840596335485201827450253222669964123906418468555389810177819161079933636546679745239725383507162072591883667129067928037452094387408072540022361386420891105248313884581804183918110209382491033907396813886844362938838133824192187851356376647929616560956404252590885680309337188659969169079080805024316630054949316779671161750332586559536047461177742060549211564000359482934100496267966153417199346416565606268438384656953408920704675008102903400539066943821418739424356095177171122664041702727943831323651396344363829227056013776426944501557001085115292505148028220760071970418858694156983226319694738635168646103331852656155557823255455653057716143679383897819022860556954705463533315417298085256914615082589476822710673116773280052514298535117269969924039657311003335747891183682130079655870384325646472104716279366182230659899770655368389491507311748292632285970434671847202347914839511464947031809343088385446749425043723091674364541479534270792281625307218351495386209238395760536281411233133615962654347944303602225160702967441655647944344331483426681415019209510475020068758585248764081793925997940760414954274976960732722918182833822223331762714559886210550687149832355844438987822752387625489646083156166054755885918466734746553143910017345892850050891460086020301246931514418667088753815678018328633347412608939591735618276922415667361065839273084308244644200921209964707672807373075148824643625222956916463312178519465681865907252545164140495875520399430467381911881733634345707849708108153670166042849084283580370215756046661475112665993460920707507470776015595739974702413990713492802698749946291449078066112001986176293792800356401865052274411698440948888463993428483805243395013650863494607637353929920211305931560598852875768578393445892429941458305985245025512107245488427315563172150008748780151568738664264256400499346132466497069939209461361278260835647325896722258025649481734229183203433334498232809803749319363119329498913170854441285871051821609130184531968153937774669267521030905913012450257109395962623159878144361821)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [472846642586145,1851340786573205404646491160354512563741233,4269801720039973427,1916598574063458259509621684160089956557369,4558164054496518714,20771653705711036479938130102231613,4486062439458415170,15165900697084577683202110967681303104272867930,302259497341730127272026715,2505891696283688228803264848652,2476109802223759482598521217805,302259497341730100159816489,1020757329883428998073206974900524180074499395591742255,22717170354137377332263135310553904,22717170354137377278219939782107953,186110175648617515027247286822346826549,186110175490105579411574844420644283192,1393964741804221002479084519859043618005822,5709649635920062161694806778472223415649051457,115706864450,3387157494051966750919270114115,50825227567274327614942041571052214051774395306430432373285727,302259497341747719458071392,58441194949686898074465,696982702843813091484814840602585442427757,472846644159342,23041728512206245416510369722671985,2535609513438380744113234322291,33207039987321870984054,28558900526089675608296530587427703,233954513109726622583165178580992697208,44215688136765848354544851253781921725171383280505,30992789678531565876357098969736058,4594223630059447164,4269832506096919421,28272963881132700459203198856047049980516622136251221014997098670504452990,27747218134252147843968,3387150244924393752633693905794,265991427100954327112655748,308311653612226236653708165,19797890041791246993900453969011592,19554471415985302552983754734674828,84776595937513352750037331154818921284401545782159,3723995678507222218809292891029,2079954478262363281442927649686,3723877190198438995841274094487,261155133526670056931206040,3733781919438559667073520116633,84776595714280808971079497748603215555945403163547,2535609513438380717723344642972,25475964356764217491943253638816673,296222099457449857416766374,3302975268983607711973310702934879023700193469410010603017764476462054,27057973403513714376389578480261364244875940457603871640591594021800289276,30911630316248091277874602942538749,5709671416650001251798337555017499600568853503]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 12142071083215440420408412104675777872862937223744616979957755668692994171612733718059429982839115530362778928022504687356123980711182921350344176552216105512264753087813941833474144536184898351913659495003073916987393246076147072489901392103064536223849542598237364418536053418779992706560281099824453274755084169636719725704620259446862304360180459852778194503493548822154378765686698858783013676208384027864020543459797872048826673211210411823719258291608853019242339815900408192982081698193469355514201787859811677401407595259331778083113106759661284588593327147913483508614951811264320430647602465615257409300437133895229758230648322641393453926192545498808054691220478500558887366972131140924027970234160045324228898672266815289683474990618821274902336499393393424227458729367424560778846593236725004440217104880843812453555106906524438958190639839439701667812786485266558624435922494182254439724851140699616702567585569918327077450907660029190744173080132989848658281096723379996312191566700194032635036003015852164031742171816874924581409772758938367173906151299801038996970283084850784128159354107067899726929194571353306892135304750740795131005563550407565347201822459611057152634696675112826759868388351149888018647312531028533481249490130096632795341078649598130910147225204307722209556780057059174207347317369106001628096730763710263670480659177948240584703981210757236085811665762939892910848894801606287218141014561243666446409123217011850074608027475742986717980230679343067950889847648986943519405611383203549486873249759358341365920820876747050983483922659710288237581312626546772522272552642524496353295192770015628873806639201316863227595905235913238857931573443243169045461035474975248347802526289748379197717519165731814561747245529884242737842646344992257850400461505462611308086887493486689323308632268010948806100737534717191308919354490013089544169158706647861548900162694548815351431205312639248906242859427381647445018064229722692169133595854551086487680515983649094479626485061888588784923097124914522082311930293090810158620805512972610881182527024582432249686305304425680769448753499857766517474136287423676795953966718089892213567896956188137037044994400715879414506812789172038163750495163962280183872002228786776532804596898728804049962402042218114356454663366075609987527529683102646096856041591032752538996087271363678724598424468036559434002923153755188029607684457960651735591779091484230057486542601625857424624840710389510149641062175185105372176469562075012054800618966903550507970679320512526207383732846842845966591061151419758292734066021856200663706366157332329534972074583630437145202622816274218721978135549688384008755100206617058825377034885936801434385088507369892771475347120018985769439663958567086954778999570696008654993705103318481862958281946775534367281622429612625590296984978586092946448542682029771386654865262737109409978141334606875354769622053981155959855732426702709201494021639796306132951081358290011427896016274740)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [696981374102783347463882910898697907348480,2179007819424666690570567656468,18256347675286510475810356862952469,694481836954596298572909622292103666845242138651173932,6008077014455207448840579962067327136103484480826613605518,4110191854149645906175587263631,3050424501049698372588841575570,3050428136091370625695794996478,85080409565396324542186084122766222592,2525689064472805861821340198146,1388512247267268692208607853587410241463559,2864621454982063368,2535609509748563508813944890639,105019397459191629877923973835258471696,1388501613280131897320932084925565281903891,379625583609616523757004164,733407838678614139356127055254997409055664654770414982,696978715159776246944607985985818578265480,34125671748094480240818802406929464896821587930411529848832619536617743776,28162535909961152708273095240459531233511676327592698955080313170085455305,77102688326059419759988004473973384653,37635916100809458984398,4341964877123036623,8544987157869528497487554035295820602542866552046082353816735161215521264503444341883980065940990,2535607094258431821964628207103]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 96765050101330049046727863273246542322452124451871838676490232219703925746668091872318640063830248193503354040425032715771007463757841057196546965448899946877710084561911688761168452723180357181134282209612482675999164744308821168563322724121705605334076067790708705337072629917448637975993312846491552655624415975183659088759091741986395611851317127502894075085685131981842551372718232682924725003615119686829499069461653602671288853392229396236074659810055759752556260642690369306375187069271937067333885136313781667966477693165385979575773575849468067623638082343054659945337401405661209290705377632359873631475634838739702176368151780643845410676687320480154367884763334602679676220945337694296381930973013137710767577322744432159890989800394783936208028279084889332949747232567218136381401410551251858232201242133983413437455602968276180051402119007197243963414089056530776271340016249116697120716884186486581606706536709020590649400206239575307650566584314541435582364583280268100682370863116840008626731782013443678019391969595397803415850564543699088063256233209808460988931235793627565734428364105576234341486900513483038545293277045524808833692870720590600730668291840559427448687247744987691226499866900295759947841797073008119200348854579501619775011661501930744911796873882481706867046367294087517068476895822499578365860236796630435341427408365367956145521407873250661199124094824034852217317429316744730271539472050779488039515844320177677281419380994728265764888564792351732165846795940155542466090423028967888419990717654333487560632060799999735937037339316708958858265395018816229274458566933969361042923125314964055519107368462699754946404932132953381551526896637990431751057586807985988333522975403785816410735903309131036056956854580471708699065304363327086277927220988022016289556405939424719312415908560299041685603155187126631076828069750507587559435900190051183129607656005055008943622829912773668811424691532968438202129943396563497337125826474187953214378743055979728427634258121455967704244616419494058095454103118401967661951515508627025046474503183617903311581755146902515520251455671560003106515618977260900258060792017269807763400488221502540614013279455825055401943149173813043456728838125185941537569889158328399669902850224833371357670351261255973817284796004168340761165477791500812256542761686174820796432066133829468024904961106387902275053568102955710315732652366171527150894761941167265277281962888817285416297621662600079069086147035356440790370552757315785671928593366067785189598184786075343526360381252689437838300723203926946911322373716232456983641397394519629907178025729553789256652832611969588275767483326419694586471815315620383007974705133994118482253135862333734960351063551648741397257569841451300373357415796816305215563726543362775455699108455255399274126644)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [265995560126508718927521384,51227354433119423476375460015398576170812540787050847537637041,20690563683795981453724519863494327,169497097697633707674127224990917895867,10036386238300503767513685159306616903476094781,658863764641565211383027917356005025687358,51227354433119423476397304549173771154804767352242502343501720,419654487516114317118468307460725417580012952989395673397544265661,1856657694175027646035717114083580578277316,80427705694272562690952336529597310925,573444381059212727131765210907573887567648501147409989757053182951571200783567051219575530336789685774309,827643819040266311442262920089213434734571,28162535929708613515956152035581679775900307642588604493369179316307798015]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 68988256706840140393529664713625670901328155928989746550208403736041193677550555400964547049721101780450571917911756355994354123265268290282018331333948812494074580749209125815143087413665636317913688261624001014980075788406064474271942809423566480051351466065996328983729884886626922503014767932304878053079075115796012587031090646622453767146508242195792966191033027448697187236084928065977224621957845175673737372181354790376927637917864958715211335053104236644620041443337638445136027598128587416229550030559741343692363082309550458414676473386880475088059226200404947152163095186443095003102308282750792390426127515239307762530975188147264147775123691289154069501442878702671595737918282894335601097177683078879868845239843967971255675943238813417984486552172207330978397147260940681057570998115188301402894755935755473726589245675074956508612566976569585316992308251630265439697377662680896370895241438944002656240775148562762840177541315417304366812946660719292059481157390445948009392472437316884175740156178976007857964831143428254437831252406756490517212422892441020990928207477715311325863442683169591863378608894128898316402122198502330952810030483400728215163855646679199742250846271229262243226736330102379291999161822461836282525761452047615431299405333296378769415724703278674943793590852372564370353763538203987799798083330783146974617304830160061268253460745553475353412798615318030641951030701622894963785307214248976148776815357695717849089296204841736941039627282337145748325741432709854742445336123173734071496602972523099929965152083463947215363934783776863131828843021061488873364032518615017874415932413696706900457155535410685680828991436853117846433079547116928579129435099097291006019813576735245369386362436447949106625610819781712415367416967187254097279657900657194895812686745001243402443868589345203761171653625213332921558103149350027739462740724085597224890374849654928375996236232386660042017240525567687576289662206655922349260702936717394390074316063414375109492422631180819805641393123673229014010206488107801397727715617298335232621213192191674638522270051964847119748538493847053826899069068856555987955486384202663489105579508291404869099047551870696822268305311439392456885880432915682885797964454504349676928380815672437820380804509843342439841441579302012013532210806755967569667184149377844476925996017415906288808481994942905014104365486144235119827521560056932993928452527904206923018635027423221364296643277286813935792873635896776378848172794882523760842733161898890331805356942929508798630426824119416706083235063703601270883242732246894321424024809916700600757440492116449734343287932097696031373077838927102207020961336315121584771940994797489401868881439455389408697117399057129985734121635525018939934893102287901494497368)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [20690563677750319049715484291541027,51227354397199001207507988145814420982960607634101338282305790,2535607095586705459666366146816,20771713134086034446171294494173442,19473341764272217500552294321596675,1393966071762393449945506189550689575053572,37635916100809458985221,35274444560822589335831,419654487221854217893823362869943081756243160115463997139540420946,631625224633337783838457141342288332073302,20690563677750319049711083023444314,3437809559321429752997530837687089169484388946345434386395662547069305,2416730996873926539914798475668,3437809560928539463704996032707040853991235171535387136886052139477486,3723878398533872664346716023279,2535592586705766442868199959031,573443013860611304644669994199744455627537073261861105763653622320439962386384215682153080481335273761279]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 3347391944282608287156026989887834887216323260080928490414090349732942475950321561567610000359900978409063044868826304758992588741339740240785644942485155688180569276973655975353475952830108762557483275270418433843722693053222142321872113478343352259988416331118806648118995258113281406971814403312810444102204302395998841767433060817991740840850189468650353560714434469875498589795369781059482498288645815991312036600451954377626130003297966865752559807361509300101625650727627248698983786694078637174585439826853810269632495154196318267233706866090860243819733639208013578492064069981124900521103214447762369530988744756458238828694838219970658920729865333629632775715473668099021082117783852550634399191351617232466023930719141536154879271097141259468081810411420003299986824135326863793615845251388392721457034167286270663134666275396852498184420826004322071885739652620719499375509252607096927855405974205390740775102533322859929328865350480018864815520454168388720408487548302719886286580319888688955220283011652333004004711873057487602793829659670571414631858841474194666181583053316170487073189270805229533585197302580888812746060987118535538819441410126589747749886576384034945108134128575047505226677652979730810389337735767251674038116746695196892122452336669181337363873348956512097402534868830261287252457894211943644408548493237693320613184486056433272635229059012699740672233518136616381556041904331307537991367113855579371575747930547819301890093139125483814261386698583238600109002834022640081853242374549289663787343670800807058897105581617320073175873280103747681343898499270504073506888398091271036036723945280554093766468099018140896002045235237879427066998083357144179901447059428678649520548804127426657593390337543826212003594114509216952399874883859286755359268428885357064647792953514522444593464667806953375760817233012254733126626160463572852289106606743842524782513555043986821178900081516533796133925317021613501829547391898727701128745400280865627788979999489118739007929377322555735553791954901842648370477216138447761682293013740363850303963278663499524300105873196992208112553145863636482657124656954103525159491958398881551347145176746306322822532497337594440484246274464764096954410977265747683366219360359055940060314456747248638212816462153042518403188998489580940838407121578668272590937252621562506478726046609798071206986336213138386545183413891491979629058281689996513593893988324483245634100811606925634716540592313286736952374744328695834249751100469087098698811552841721180986418711726417644432986112655080833530268734413493047738081709215237817222720490893247136725017381863879908290272097282866219111952529966694182595962737798067386277521239735969557672968156039184375362056170552854694068238839643037687757032149750135002205946031676353229232240569281170182158647518769339603652)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [37635916076618324093475,309522645683349901532932676,37635916048028336597574,143573987109859426783292477270082628296,2416681425749423072234569640862,37635663806857926159276,37635807867068273142701,6277865081356184566142751337950961747344009166211897371582,1393966071762452872272037522319671197084625,20771713134083672740419935598291923,1393966071762383533127007692584784856624087,6253339159814331202088377459205861936396486482687525563384,2416686261895009066154968361983]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 246259564111627710564798022592769088086344998901127455035728230182619609749290462907929457505492802171829547312406285835613249914515889118098408050585767643118051459135982219031106490240544123657403131975540514560488003975829292910388292955485942243285399398775578768717270029379820369806107634258459667338004949965647239479350963655257988159850423754011989669663076101832280525384536544903203682117952641855058373304384799329079694581308419106132002383229178928487743461665581018692257215864576056222340942731012032653580625349041294760495333228218923926104984825675669201931161287272431682359048795933347610113832530984627620654417090117707811752273982445551783594801307833836555494053013429121515805220433519487117533038426719372297935992346639817189965889609860973539990829824341128603539646074820222854938195802724358683517266044884143859824393477090471154225214845661902077517239923404423681002608091261196512433204422777468089410698672568796628918436481412645899458972461202155494157826410979412693204474315661493576272527745284087482718716162331603765476658753608040471751479042850322759133206029420406798012153246221975285508469375888288922299434246282082767849664011160717573700136439405758577429560227856559422322583490748346993816179634226107206174920848812458666516448863730700226893062438692881237951969890949842672359468707311684344756832853642835154026522687346738775617942829098864748779918265619091687339515756139674821319449225354423099027479947877812137885767547849909007495600542103714936805269401883216095337682132025469130145879592198026813106383933166273978499011626178774981642176595003779319265124290514996821225694155216307879476906591986560615537399124659686422998811341465196057092039196062501711899652614042143402604350048682754644545188135486865790141992280244553358011236349328445657045511898074006117858348730862365859327415970515773577960711333339409423956480278867789209292876320613223588482931208753716501287687575913919303872247135778683564661248926918759869928163890213566682080114228968066409133542235669184237801433561217326907033773210987936079802330034903790170134746065183746462885346444862527893912397078742292682259569905605989393751723481972482501663052963209214164847803918617784946629897782142829950032563625034746334163638293497659191089882489294643116676144288392668696963239756158480077171452216881562833696166526898817230979806734257037947272650536173864806576699936303609015299703663540018759871425313601629477437813003293964525843088302714808273150765556434270024809767654797458373017188336007311883297729645688786908809234479592311968524221472193631151731764368185762325960842327993588137155455141330392880979976435463820274421316567554501912043729553264623769871949518478161236877880055383371215545225868992917158062255075553879866286310104620468420)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [36011359356102146698241,2228553225847157128276899802114,2594172349196971011,1897368296564511473643525248829253809239808746851949034663054628100523733486578746,261158970827684766871891005,25475914770253874358691797645831231,2228553225847193157073919126593,15543241085456477992087759641878269336615955379440904981561226745628874217563034659963,261154690570570116933528701,1245246174432929026061022747732959476967912064137604231,252570844993723508733944868938359680138,1388501613280131897320932553352704697347217,127328834537980952704649593336368830075304773145633442131796394411285885122054359683083437,2535592584787088904004961873070,11374605215990840502853080362509074617657339059,127330230883124810465760136365353837976931218985532800099201630132647929637935293047155901,680645161547571199489440275286449560628415,20771713135295107641551540827729091,376352563012089092599870548612212909713223294087763153982650000355977918721267,401549718707288331509271312125508264487290253059810037449997331703,1897368296564511473643523605790471666358061023440211889202022105310673723265035612,1128513115656149547521669260328633063972963357056576903,15543241085456477992087764262536044909332766680419317287541488244283991586787685739920,231612340889222591997500628728756940817142364337608729058181583180807067315621,275160580959274943604685319674408873383,9220259514800698467093589022469275402437004170811068394928,1043089251394558446430880504132378545522214753908894607175802924884316653278318413386319572423,51428270671600053449543503050119716283497662409776405041262037,169494825839859850747184156176257068507,8544987153392526618542165442442289646489956220384958983667385131396561271515258975607476858564090,55909173198941021569742202923484738037960764173823]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 721811430974100335300493679038230760345564434691413548394537747601346910580438052559221722777748374608853504036086480113733244461314938135180297598815755985215703864807906347673135240727858204516846331767697826395610750618421318646785507923610639864397759353603028637743729859970607034462175351949220639224397776598626805666275901314944818616040195436030831952226145573219607343596495439097624571118560148758268299991918001044433109827723406303053053593795512020715736387038338842504943497023949948367916669437868233956068097980389876769008784207923921912739507816869455920461705668294796859180683098913090290079131190228154239184026323666494695146270365362793468295801850317428382890805859748963705353478842903621373978019338063191010657952167652928962272993534436041929281725644515696010202811734834466661315051143066614424859843290961115972260030728004216142624000843838579798748550605566511359022511378711583018096011273331930295768710255083775824923795262584600121101805152442367424749912577933725485204998223769922689015194123049875165251460213654145945266368065873384347033948375370385704687955346681157543551109839231577352690387353012766097136829816081776446500625364418588916442409769340963328013611573119503077888013206490095300458266415855839125236604189317641155052623751462437444430896589208535764706147674871280788175173914461384091477150034115458921154607777032473202590576795723278597934142596632730603439870087206979440360804549950508210630794356745435921981816479559278677325944541375444346301357240776477240547200214448786657429569231790402806334587110582816250456262158381643809317149897642740189952148538214647896655619067951879304612714317261712418508499228035144544671807783649517079907667553099398469741427082353490348598194303445013601373265024396151880827072362667032924009952904949598525972038475204266343206866333886491533322006225230608066584497061794337147704271060885172439963266066786971297911553747611962448834089268309446612225967022398763598233124494324048448590780328004227714698209511881185994116900011916392367289553208852336185677568477055067542128109867854635961136530314303205266787549519898965438288177127157718666082552133053914691354260658979173197727047643253829005995555544492541304152313307955034747994526579480328046319449873277432773680110009262950119922402155230152823640644410780651672404558962736852935849979262870105652626701401074962325030764546710124956202708766463297207947159246550012637628567164243056681510037499001672087152004159649191169763251139507732293475318380909606891060172133328964292018585910083802128006098122039929318052785490921130800478876966360423784617836430526859775598290249991724267168444070722637336665976436382773811156339081236534757385573550627217730262139806727500945037288971769476163360305533035581181616041013236983772090793609722712283994391272)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451292826074698448143909166736092944733433387550893536281977250295452,6277865072216803399602478399672816929137898243380908830370,146889511369394916912506330647872024233,20771713129248412454085742837116592,167500658317455234326323110778263842518,2525686645587860659281306332892,2525686645587860679074663116509,15543241074600196576578637064106377628080560559177987296755061700226065324335543267064,27585225980556744479288766868107105,27666078287756978340774833254182755,35569538438201992589159,170161873835960750757325718839895240557,3333000207026237295,127330230883124810244904241756555230382111125306274120482252837566534788695447512935739272,20771713126831593724246888691052427,3763492480381300689676313407391,231612340727451391652560644966396225214736779557404525116227690916057297891269,4594197233455869894,1043089252487361576782997629863877365509347260355964014521511446838236286277524311452636590057,309522645665377289029562346,309522645683371894986715117,6253255348171199155426061618891072164127484717834789597173,5709671412660369955034311818230809626464104444,309522645575278903904972798,28272990831203929687194903891092179508241427963357772832605139918934945791]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 34688420437989108734176425288562015990843856102753568245998272228049795004881285986942691338503527483487779492501511958414730781998748859226888100173147403363759984597311849346581234786886209077556635087708505466172658702801387283423839469849248885047717809379373370144079263716022320596620144718578277313068607276150396067117223806749374633722891679736908666413187765351502604039706727303356030423728737234100867735806328392419964583903579710228601815812215687514195235831402060853178711133628844281110585152864071061747817819052111253120319742674691918458158932846069976548750273335952570975501003007521107748614083614704041630699502699101645873015719938142620143817502513588844446926675555067959296689096177538234982319076969222172177020725673152494076219114618252380967659603248521596175171657130591308737110846477116027275666418746589002307704101672487339445983305628293985244590008956333190310760651840787118184529678495434380671652658345535269075275136232165399934093508920605741398196919717541226882647408967100307672381074564791919788850155490229173007496106864926093834723039824870579621549173182677012562550750631171338785733022560641411438780075813383871629514357439087880681980275980801146057241904415424760962566718469649138639015965647044272821457677756652587268017906741708051231269092191399727108147175200128831804305349567879843519454197552231010987508317002180666641694914878854863057308347112075973128495044975971386566965479579490521895552036412447680173520109080455187402586974642273056021526131490964423109787408641482579184128975203955532515822406146023575169400146125356834203551581143542251346636012140603480577268811078315746103761099574758036758990253092446262331697648903263707969779587824830713823214555948288971940412228646939127942716229134123380795795405706685938399662730046008507911188152112857546613045703602230395513239681908370141781812775318973249534545303850589931685702458617928325262603596214014724240470100061614519536749511322623291591717289880595710667168894385757347342229298613218927631289927531427607469069763964146966563645227002335621049426447382649536764550842819644501423436736792613188823620491181068671194834377388190757474654252986031156242458686691295660789100317290213765811715180049410095715439584652950534109108692998141177900133083436346553146222129730453195898477191717058159537556981781187379388122641196743683268825260463936036960744127286296921987448123894349960845554341330736905156588121851788984358965712325574870855087512254611675806800554814557038559728046826059064994803155229535680048094478873185095330017686874028994025589119103620834391138091050720208477237944024805190851680456991356291404266267751457561051498600701872368655933990639010102809147947348634903498343522026811843483796274210628117284411914955395579133053161332200008204122299212637565667239228004503351606105818677028)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3451292826074698448143909166365858418444798512281985736999038785859584,295011108016880720856887301,295010370147117771401080860,2535609512847940792173610348575,250569863037253999955964889059222499381,3773381483992360453135567302781,3451292826074698448143909166714314873250493325889237561406344084762758,309520136601859309996355774,3451292826074698448146467865080747697276080753045936068438993750372725,170161873717110042143558576968635265402,3451292826074698448143909166752426498345638433797135517438702124446135,127330230994302405126230594873023949925566385457121086638479055445962194401132685247820243,3333061792829813204,6277865079894995139247287602764854073019141612483558126049,1043089252123111159490673496492678623645393253768514643772178230996858720848741092650601853439]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 636157240973962615592675958161443755476582213003405570417868079729511465170329006205165697884777529926573810130741198723893795861342779488300999903626370307548006117116458185073276017474709376503540433560080754340451250275280027803086794681598545434994316002249707743056090462307882848674762772834948626196551737329605949597035654421976212296764670529849331354522470269911829663007348855161872126453184908121034686792574104214809523896873504820653248402783933246170256339913909731781491150837408823095789376052518871421644619410675466230065757956261634143453081300962474542378492796313089786935601434361870512754523068563369373868033283416927652213280297872174134190169242658395145661364678258300606059793057317466052750206270459368504163270795401744142746585078436547896563407400965078090612563115641305142012888409647127676180445469357217796500312464449595115520519388288346191680351647795382101623089340301609591410938871162205738969700788130909111461094591206609029929681922281201839450119448689554212894003375722501060792102471057370795232557369341533250181683538261768793317464795889138536714380967318407787355978749644940653073199909903157863046898054134328860169059496112744433456165180022378554197200905206656041823090682470045204065150763838432471918494418310200027493783846863667399206606788124679689124997420390136417894301284388172556425306058228259887829338446170955862183198125455379091418143714878121185212314164486435566468046188991673827358999418859628389355334612688495501165751365371712933149773406528122730271487466442164433022952284371881435620910225640457974060898602893354751060658971524701038356193287534883819194877526520192038745485197402229824546024364886682353651463968815842938419797702448730479038229868616734280831010291345063848327451456293588031799669357975376617988230023259086962191774624458369099432471578698254672327020101178119944845804696289024021091775256070851586668178138572571701918875568566771639053383543902486217943669853405093834551793984976743990380576498815519246851508630558085518481512768573018913280695968159182807849660529023995967640308043537810990507817844767558014625379368789367127929467150410022528729552286494334598015242716011179574883454294687992630207067596279850684522568925319854415967748919505761141970223073519641509673441840689897415787631163387490206900016372069514963547650072768426710260601212471213118126377382682642053038796805527379848120452144392001999152920161635899181601830346176981077280651249851108451841470367503972890899736727345369082756490387913707355987724366149138534212249734811054603453960026494777878855738147898275531224202647091517660452431031137569957306635431575756431839918569033568626614636666628783075636839342679004599454989575263762210327889248763656183847587016214889420689911028218814083269705721)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [421300393807946587908192036909894826470291764883850097671289614877,37635699906023689302560,421300393513686488685019420627099215277416423353027575193761395606,419652880283809958904484479436089459262858752655485071665742132124,22717160465124173262914251029001122,5709671412660369945128371881421107092804744099,1140867476978321321246596804018083844413038228153584903746921996018517750178298304905360094124,252563705030931375094062653500244276144,275160580959274942571667651546674279346,186110175173188093503629054150590837685,13884958822738403023145215421973232010625664695893645949558332404020249500735366753461081546863593,10152016792685450549080419155935330692615769586769776522221,851190500601544076866301202194020219040845079760551977666729564617345661268007471004176411959983291675643,1227306235634371771114016329592242008958762892674085887]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3722050735378801027871938815730251234922404700331323283269098501577107475337170538196614005675236930945804817636213157127500091335349235597664167050351511279385711091677240967381924128868399636016908796458178345690446288128905180067121167200716751957209055084841590680465980093653416780818608511500179111587833496789213457332692531638443270819198189887765543146901386533687572353607095125459319559164459350561896316767830758133404793660880867093168833477532027930398969556752460401852687201671003323377792531402282789812145529391694600017471049868275369854361680766200757350574004737081970786032628257419568533925498369569493771136407132534974455244527457934607675044747527140576309458132343498150652651931806019862949681957400977583036954925797725679142348785804111999322337627258046400730559936630937063837056395387898266585483870042891298730716410193462858235864514806420552630621497789352388401127991844834524042756260581222779688461095618394349421119729910774934564899936728672189356449658366546739508375904415117511614104264499793981012925966721715621113401363889254710980370656432523962575676399405727023491712592888318358543762939868657409383433657791011225501798478500582203876680207738951741342136872113503839447212697793008031819497797788925683174090420733254962929192094947620685473374828931175871457605280620025407200197726867799642322555391331718443765024873723201024574782092201746609066791600820947888221026101098839559415030540543591132057648573311554668797176409270914948288118392695417903056450806223020153411573202722212966856577507357730216149727735590703275892197863108124023160696364177484266559384539612794631401888727193435997279392358827098491206915516655554388854902870297824682602111173694873308905746195233804981926083547546432311085971390964848308561047401492125771159284025846208427860227996861875029304722197344407435812304574480089955340348205769942668492123995110441663123519611496098656010240585382111274423909988725233446418253836779725218794706533387990298498727974397319824694671237696204435648234779930050875095024711319709672750445548966111525698082234104384072392330857616767773582890046596915104119064642998453945844728976140794665226774032661594125958068169697290693095458063445610986746560739086891789279982955779531093458278636468062065121176537578285554993018736737128069490268857986868534522500664393565763221915743812469623752061513517075746695146656624438492479000685471214227384632254114880416638806759824005687935552842408700833193491761294911363650532438297225445193298370237754366110928344383412038890750008334461293650778221433640893258957363492261394550037189288262803296821205038914971609900253408818545146423294440368584710145418717442259531021990059648312717701500540737019490215259970385626583749217640114151450868135500452060030883251448666281425734065044038443007844603531262)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3367337155829680722567013479466,5709671412660369945128371881421107092804711471,3763488852275532122107911189698,309521759915355386745238773,51428270692588682700807991543716618491114873925961007464101212,25622315795341022411697368293662309947820699230413048441776998488360793444,2525669720331399946787579737448,5689296986579250910480633499975455176762006281039150232938,2069042417610927092901412592180407198725485,3621195402294605166,327668424521072,14273865442630990773737380889439085324204422518,261151591571659518334743927,6253276300993883465204588799415210404378124911636734457212,20690543876752105810274801710052734,3050424501049752422387882276223,2047343430893508856515712272018072604030339,204710523310068134973398582521862108548,332092512810373,419650268837833571693102456225213383341433729138707641061807142283,37192869922289237243277,37192617700917553018255,272040188702045547884983696,85080409565402373451433240510618973586,28162252819001812084642194850459797869535890550076168158170723124844606893,25477232093217512236695173716686258,51226839457741894283587289783095575583211428915215355674539446,33208084960996975359429,28162374150281149779914407719836602997814770400157182692022234451693450724,35569466310229545760229,20771713130459698934467073844196840,38332802494664554385807172724043690415061600951007299533995409777333298008221136862176769226901252490144610956799]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 30061867013308477813487937871684630757159363153485792331337325870599192412468701429502922298566635752322558408035632293020327730045248787174364188037516736512085038977286096249667841680106342325432967766824247565454322304438216669297009136711293677768921927358799579880470734503444817870929736679447303816866228541512711799875234714765655693661464766608085860068432249978911137603805101161920155477639844379793473296243523555131417942152954860088453892174969852898691844191263908427337446767448504877199156981541697444781197489225993825246451867411761397719836836991093881863594547782648212675567022479862470589114457474865469014558012306835623121340039061408089576966079894174534195065100219714445054445756589245093627298009538221314775457859154626693138793642263636624818459112158558659070057970326525015994353282273261859494965775985909399412555474679387637300074494421785292777706281439998479316180631523384143202071721137099028542626176507911529925431494055052984491258733430298280506416175390864900486086039267637686043096596323321809430208308206850227602496314230246782324853588987870940175039650667950778130056741739343955019799743698819050371203068628137405163825982510949138690193357163321777206694585578666395422037182971731570975887324966658475272413535305828926737549328522629682276713783552278667804764513969377626578330098633099268362977041382806819610795195102035492511686466943557370275684473126386028226696032299122822361570568171975236142644673268758780383732066071636726050019366389723085465960874128006520185909741240498875987230517495917853371778109761496415922552727531569031258842258505896149158743548430017361918406851911293696335966038998056721446604263705276040048698765782188743792808568474728468864898355539067277148282029084474597472342010275300182745150792966456039337408071102322126804171449414435442276185933369324993256951878882978669093675736681603850888025307412978437989598668639991295769701307733905719192320729132302449277361563850585578399189711564648794403530802847982555995140619732504782480489452093727788308971259803214810346225924885541800261139493196082737214619056315903791471380022140145288816122775801464360495481712402851067261760696763952074733558693466090478885052669937841095859600395510273078074029199711099363941562956353361001163830470958033342814775087674831432856411245574744339304685108845595444960834596250914054165141519359353798936330330405360532100284554476868360914672500214956093258201191771085080686616971893096073021264489446063598862443718421123827300995610668452396167330074525418467569163694830495972335026033261193077178000807114031006078389734407961357796662736356859492703879043167496739047847744168522991519881825300172539922546541719202858290173933716115339594558058599069878874554698867663865664247252603201423817729644043815500180797104930497518055059571180923513326278852)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [696981373615767782922593417164850371114598,51226839457741894283614519683528072855617078659226862285666187,1388480343036021192785715721248767862257553,236971303337042981392005010,249912469606897051128716719543522441107,30506893262560675186564740404754325,79292173496617468699774097498256941187231217268630,35434117015,464029343233944,464016995137433,36011575443127452579740,295006827147071980487456670,3909313615108519841,3909335605877946276,3909313611885721511,295010368921859365391841194,3909388382436472749,3909388382434506672,3909388385120892851,481642735679412,3909335605878339511,4017487970317318073,4017421996933461948,2720464469087762367,543190959208385,3909313615106947011,3909335605876373446,3549128999011891144,84772269309819937616909447369644994423288389613514,327677014587340,694460642058641769034017364925243765816927968798619599,538792912631761,464029343168466,538793987553235,3332927621004277716,3333035391398328278,3909388381899208663,3909388382436079577,3909388378676410331,295010370038993982719670236,295010370147111172987041757,261158675986180504375539678,309521317409705596817258463,253900693057180352771143648,3404994012745971683,551988125054949,309521021829217316309448680,309521021829358071515527145,393660598138858,2792522055609628652,2792522055609694191,3404848875600492530,3404994012746758132,26861179837974454253559,26861179837989486639099,26861179837989486835710,340889142704127]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 836664733946382496958834628706695454739923201159372311416690619789280341326692999645429570414600168056636656695021700085063819245717786256235092491454199271767540459626760790764370708986717674876524402882212713323499109996484582497101010873753913134486669535738970883530295617611906678994248045812877617177254729953803561717505803514164522374571767218899036767222225330377084469991482454454737980049554579829425864094196592077778346889196839678390105568623409258267792780484818740431648821448974728144396229269783175979861106474699207458617888912622128750923943226490718959772070340269897356454074682931983805740601050082267851987676226433792752323625065977637336293235983071431513742092847806817626536374325794882915663949690842981896825945902544211695240622659504043549062631185035165375019991875314121440033784993142969069419102574891447125651548156236929585695833805933199423865653395211089274131724738896858159516436954022470208166089084045166602149005431899870346448403854106494468555050642201193317123570666783271596016030660522343327470884161935325180947927407544756346314418769414882385406283453404568745592856672475670079553585483295235594594593554378511747205976995738969875792551519585337956354117884843343445417926496189893880808115551446668904053248210641199837502526134852598262179401244036338258365840522026712806887658648626046618462434076853943730182168826505538338453825595166113459794109801494704329057477246513098969195154931435211125062080894422514977538493994010140038785872353560568145657713248852017385019506297281027808871333475325688012692956552408970004410674804022858014345428002979056501457885170655207346960633179093456367366374047763237599338790550888899832639226624555078758710016384014613825363438004290863869698792472145290530109130068068960934924271145157992693661637996096030138484077894545941995136095880740440099397825314874535339174065668037082014158038902489570073843435843895933761050452903396096398254335879980989976652369387888191815948710686426600764177210879583003702280316165090046617172667932313274041045547275006658961330044083926957163693660710878913730993604753588208446229804385896724042641972398151013595454565974702163813239990062804931677007759425295630926177024084664197707161453579146696003457537689730046052733800273866043389807269717135598921818465162319984184463106235512603353833996013037151957759524746531996930759405426283417108975595214720590000233097991880558417226221872624396307718409545627786679955472104258767654294298509932496118291165888975210251576737886758942123011362646726180244670300752354568972381715988771259711718543260132956523383118134599044408032505602505468830940415059364672561425099209869039889294536859857017263602607194843673928468544307885154376827733420275833423803897152664564061981703530578052598736889882758530296905443495260148670660856245751528411005754582344049007835080279120137679464471179433970966636005940346025547149856513626145826661188427863894130517090045)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [2792563859868563456,2720464469087959042,2720363298985621509,297428516934245598341314566,1822441184408178196353467168777,3404994014356584460,4629973125887440911,3404994014357370898,4629964329794418709,4629973128034924567,2900529283439933466,2900529283439540253,2900529283439999008,4630107279459366945,2900458905568950308,2900458905568557094,2900458905031948329,3332927624225503275,3332804475701966892,3404862069740025903,3333066162691520561,2416674169685748197033971169332,3333066177724299318,3333066162690603064,3332927624226420795,3289495288217085509382203220787257466539702010491567509063241715595329,3441027209422125122,4629977526081435717,20284846014734398791044142944172104,3404862071350638667,3404994014357567566,3404862071351425105,2900529274313128020,2900384138241259607,2900458905568819289,2900529274312996956,4017487970315483231,2792522048093436002,3441091004450420835,4017551756753844324,2720464454055376999,2792359320372525162,3441027207811512427,3440890868369668206,4629977527156750449,4629977527157012595,4629977526083008630,4629977526082484345,4629977527155177596,4629977527156226175,4629977523933952129,4629977523935000707,4017487967631128709,543192569821318,543192570935431,551988661926025,543220756854922,3441027209423042701,222465965343991384744147086,261155133346521670568654991,261155133526670053709985936,295005647204097173703243921,27747218096864454391954,295005056800169633320155283,37783111678449780799636,309521317409705588227324053,229723652944902799149250710,20771604159083880686265386021042329,309517479982482315373721754,309521907705524752689805467,309521907705524744099870876,309517775202462693835421853,309517775202445088764475550,309517775130387494726547615,37783219778036588034208,309521317301597208548685985,309521907741557939702282402,20771663611648759644268030440978596,309521907741557948292216997,309513052187373504032684198,309513052259448690256656551,309513052259448694551623848,309513052259431098070612137,309512757039468324679858346,170160007715534826142497662999657232556,4269898481625086125,3405062204747036846,4630186451814725807,3404994011135359153,228505281113020829686184115,228505281113020829686184116,3405128185109559477,228505427822304283288058042,3405128180814592187,265987294922175630145370300,265991427100947726281357501,212794558642941571084335294,265991427100947728428841151,251482546378114711788468416,268409573888082164520532161,268409573888073368427509954,262354761052225871796811975,30108635455098540701897,267204780931709796950390988,267204780931648221076175055,30108635455098540308689,552017923553490,552013628586195,552013628651732,552017923619029,552017921390806,4269929250501966039,4305958048057800921,4630221644776749274,4269863279804299484,286545526587043738820196576,286549955228785299640727779,286549955228785302861953254,286549955228758911361661161,4305962459794520298,2540322667446679787,3693261792425294060,3188794843963341038,2179001769039697793960267757809,2468265085219911923,3765255598414248182,3765220414042159352,2900529273775864058,2900529274312734973,3765255604856699136,2139341748600321390945778546948,3693261764239571206,2900384138240997641,2900458905031686412,24794892168196845517071,24794892297952102758673,24794892297952102496531,24795396701117885102357,24795396632935279278360,223678138114639618760292635,214005550966207424289487134,223678138114762767283829025,223678138114762767284746532,280502669871779273676962085,309520136601859309996357926,251482546053851139497539879,251482546378114710714726696,280502669871783671723473193,3693261792425687338,30107626648766975490348,3981522957050460461,30107626648766975097135,223678138114762764062603570,27303361114260523235638,280502669871783687829600567,280502669691635288582142264,280501489100014571170838841,268413411711666180753930554,297427631382417280946878779,297428516934219210062248252,297428516826132819005356349,481642737187134,3981663682461055296,3981663689977641282,3981663682459220292,3981663689977248070,3981663679237994824,3981663689975413066,3945494130235160908,3945494157615642958,3945494157615577424,481642735614289,3945494137751353683,3945494157616560469,4017692487531313495,4017692479480084825,4017692487533476187,4017692479478249821,4017692487533148511,4017692476793895265,268409573888082166668015970,268409573779986977370618211,302259497161586142177212772,4143764709392562533,4215875087505733990,4143764709393021287,214005550966207418919860586,33945342142012089973100,3134881389465745774,230931693140413786476231025,230931693140550125918075252,230931693140550127529605495,3711348761387055480,288967807336567059718846841,3711403721937435003,269622632606906276981487998,269622632606972250363509121,269622632606972247679154564,269622632606972250365344135,309520136673969689182353800,309520136673916904034285961,302267762383909433500449162,3711348761386596747,2576369085911153036,4017551754606360973,3441091002302937486,3152834207538493840,3729294959841917329,2416695927988831702742238640530,32173914188796843178389,32173914026069122267544,267204780931709796948556187,228505427822304281140050336,228496573277049315358849445,228505427714204695943625130,32173914188804359371182,22286062947366245022130,32025439445927175403956,262354761052225875018037689,262351219097215336421571006,538793986374079,3981454772028717505,3981632903649835459,4629973128036497862,3981454775249942983,3981454775251777994,538793985325515,32174922995128408390094,262354761052221473750301139,262354760872077488655481304,538792911583706,538783247907291,4414013671847115228,327677015374302,327677014456800,327661982071266,340888605833699,3981632903651670501,3981393199377562087,267204779508510738827098603,3981632892912417261,3981646117386992110,3981659301863242223,3981632903652063729,3981632896133642739,4017696910007613940,4017696907860130293,3981632896135477751,3981659311526525432,3981659315284621817,3909309213839211004,3909335605341075967]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 4466589075931805965096862119746961669537264238418295285107620663650090398117813487892149303232070774782741220025489126300361865391712972724880311030048074004114038732454928338217271732998465010592813995294618741200564976448625567303541924658211909693370473166659279355448499169184891217266980300443970679772176863274059010552618518903800416440311617443772329510619353118072568283027772528000113520165336413205095549770798034442662207238809252060030805260615981924273737428910887206305264272110721163616701963281859690798869614927243683930924242248810510450336857443218029645590676012310176981355339418734681936802422835042745172480877648317198154685870364247656701512254472708125756310181895817546065097199695779648348844698055774319993043742009036308583422408497445874686967720422364393321890364336139092734737398272409535889270476518270611751712967289531549576857796526445436310097676432353373831635168242830578306931112334770908091660620701515533454115528115625013549769736715634017343345592156589584035831583609742778235306583878035068263547138174097317846489128556046438282628647096403765619893404303512276392325504795978312530027240558037872173080771274760086004257578643293731093872552881652417318664369889391611841773108538325487113427191591449107394528341589494398347848165585189540327021412082919267536767763987323493714504179127344105929152750583382472797136086954123482466791504489924014776690827447085614019768512692679464305651348027538580292559483115762897877704915855955918433228160505931625467634147949062948211899004974360250286800766097018669554610568719097391686157607173766679854905632063571585288727180174949722857215257464317773931387828871979265576242438610677237984232772228284870716239412546888781280331151844523151494589333175778366869906894650515208857487966732944895262333816012476822735236197113804167830290904030077612179262756355897816974757578608351888369946563055077904815383315269235556423594643600467942068511563178713210505095058578931846678022679512022280736966070573872678481264008348512099536941822798132437384436284939439036079490356512990596705045217637267901853173200046597513556416351472695410399007263528986593101501885258820483742548675049852156537354184238360314975782889754462435099556014998463426614629529875938353551711976781350493840168813879991833849715468821727747198005744152220719605253305027987206562137804880782467398470848761874368179945973544490291133167808333880608589786839168289030124870895720321331044823876198409098968835420625867304465825090413882387172368818476377445730658724242956122063298506540821837568447398073729606534159019871666125674798086018823874508974414231249893263620052532560822397809918823269688228977036248789336422776123057506101492119270055905070736642554488101190438868655279855285596424826791647785778038273646883306124567210953834951430451775232421119229517068606260924344671531620073348782645085093669428633112279993121042611154906080770079592855953289917545494120675543250755913550137627432461859211937691235850263252058851784872704725340536197310310754679497729509174545068337895305198333518164911680217995013787934052604862829622655310171840883620773124353150693818426925426185163955790769185100737845121357717793300042130579029973301626992395582226690466336014082941552716828425565332119537764853365979903306178221770918451037860486279532013334877601764793681024616378156483527075473649394375177386911728794671716321187464626711193795687987637786316610347594638884118954071947785036849588607619501183378737392476850692741036656953276144937615729402030733041596683382721056403582720890293513891839634071286411590721871241629024486752792114837379557209298129364027664700312545512050776654308357929732138969795863519619140871943497547371230973797786408771269912182526)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3909562118963476992,3909388385120827907,3909388385120434694,3909388381897636361,464035518757386,3981659314748144139,4629946733313407502,4629973121592474128,4629977519638985235,4629964329795467798,4629964325499451929,4629973125888490012,4629973128035973661,3909335605339503135,3909335602118277665,3909388385118861860,3765255604858534439,3765464512067811881,3765460114021300779,4017688098882206252,3765460118317054510,3765460114019465776,32173914188804359436851,26861684241140236859958,543207871756855,543207871953464,4450033669553011257,543220755544634,543220756658747,310712384565024142766684736,194651372189866627919559237,194651372802360576362461770,194651372802360576362199631,3981536154948090448,310712679784986916157438549,28188912916191249414747,3909531332636326492,3332995813542214237,249909873458461736281574923807824296543,3333017807532866144,3441165780369029729,3333035391397411427,3333066177723906661,3333035376365025895,3333035391398722153,3333035376365943403,3405128181887941228,4630107283754334829,4630120480041351790,265991427100934532141824623,265991426992848141084932720,2476107382894164710101504375412,3333017803774769781,2900529273776126582,2900529283439802999,3333052994590620280,2900379739120745083,2900529272702122622,2900384137167256193,2900458903957944964,3441156977833556613,3441139385647512198,3296967015181073032,3296967002833042058,2468265085220174475,2468130931916421774,3333066177722989200,3909456565845637777,3693384924576103059,393660597942932,402469307431573,3405128185646037654,402469307628183,309520136673969680592419480,287759176700890805498821273,309519841453954130643532442,3765460118314433180,302267467199971058545212061,37783183744840985623198,3044796222643255967,4215745300034665121,4215751927169202850,288967807336567059718388387,3333066159469378213,3333035373143800486,252695900208876776013216425,252695900208876782455667372,3044734633616620206,3188920201175382704,3044734620731456178,3188920201173809844,3765464516362779318,3765442532841110199,3765464516363565753,3765464512065977019,3765398552374164156,3765464516360944318,4269872090124401343,4630226039601642176,4017688111767108289,4305962468384455362,4017666091199183556,4017666091201018566,4017630921591044807,4017648513778924232,4017666099254082250,4017666099254409932,4017666088514829006,4017666099252247248,4017630922664786641,4450082058265377490,3585298547746290387,144901349133823219849134191889670355671,2179005396702870815664835017433,3188933395314916059,3441156982128523996,3188933382428441310,3441165778221546207,3441152570391608033,3441152570391804643,3441152553748609765,3441152570390690535,3441152552137079529,3729418120178449131,4161763684406016749,35274102256442300447470,3441134978205760240,3441134978204646130,3441134961561647860,4305931677227498229,3441134978205563639,3441134959951035129,4305949251964779259,4305958076243983100,4305958061211138813,4305826106662468350,4305896475406646016,12982267467400806311717228552010498,215211524550189711525493510,2079920626715704056644019043080,1584734937823747352389596232460,2436561009454662725315939285775,33945288105411482237713,34979170574622059412243,288960574339203587943447319,261158970269240612908383002,1916636463795692325614072309806430837291803,309521021829217317921045278,280502669871779273676962591,309519841453954130643532576,227302258882196275537263395,279293744088092273029692197,19797097653767791632988659221412647,222468621639056402794036010,227299897410698060177750830,227304324917506126621850417,1881862307326966142293371599674,30993413601521029019040277572729660,253896560878381844193491775,253896560878381844193557314,280502669259131390384945989,309521022045625436327394118,295012141304771417665715015,297429992673582371053255498,178940503226575527728790350,215210638998255837792582482,222468621639056406016047957,2139341748600753815682359769945,2139339328978659500904604515165,261148049256180663871880033,27303343091059478248291,143569605772624238988365413941470870375,280502668286327467560156011,23761730499256014093164,166828499292906827820227497280958905197,12982267469818657986979681966963567,280502668286292283188067187,2139339328387931393361793923960,24352170440183073258362,309521022045592425207643004,2060181287704068120257170520958,1676988604602991792820275881153107396803457,17526062023222714032383129681836931,261158970233207414619782022,2139414284445511014554293713802,2139414284445529079530338073483,227305210361248067991780238,2179035627817570763241108290449,34241048387993196051348,1393962747637560196879402538445858148465559,6008076974624470369701654734789848639806485476292373691290,733407833816463668176471525242900264571147311567518620,295009779653006064391699358,5689270015293315031454847280473996126991633224060497214369,2188940354106518711008780499877,47611228846152925886540046729632325709843331001272178907200423,267204928253599367701543850,51427118040398589715041561140555049897755846350331437547928501,571738715348881167390413556215884902469227364806474678,32470161141624292916152,295010370038774063212280763,19797810808792143845019493331155902,28041321078955369511874,287757109908769475543448517,20771623968550035493797628031810503,2535598631334360073257549315017,2535603468218824695829374122954,20771663611648611601989458031819724,46605813580880615814270691072378542663585888399221029102599123,2179990737464245204,193440528647535644902177753,295010368723722972020095964,1393954106114065040293544507804626042174432,15165900695090573311270251937550531590848396258,170161143768267149170761739716974885862,2367204931050850553443844570087,35273904049691459271656,2416681420877915364313713785833,7181498817692232650936336697422451404679592939,6277478918638514307228669498059312609442105959815893138413,2297827084307610769367469407218,295010370146974803480034292,170160494612241409838314973355096161272,3723985993964836054261940632570,249912469606897051128716719543522442235,2139382852079269301783479729151]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 182898943377353542921484447957300687243542249132371667112464633697097589089519800392141212820301723613078459456582492896302551189949566963116048097433296234017563631244010931479029032857144679512263843549082458691595914762312919283343793876061942752851641744286760802368198396043835635855070256057276603494317508306756717152593074293899348097147638990888653329373147576777116609681393585661657255486998744010309706765070666503252013214991583747224709242317294143334619137057410511373759516369085692186247313531146652964065245151867548995297345713293817721549769773799001122219421838834708291498823985621108172341980144156901097454791038957703539938613967696712063034995889814809534137488760870392620171790883954341305063257284608997072243305313138992901337888221271033681828953682543777020292752153981307147078601836688927825283146309329920414224339726177856137918212859507981811362633267825693378698481829274291714992924804303901819596496929095210246997776110587830901175242169327973394889795331571935043224370112674127443367998203356625780771256698225466924470264079965998745747744079416893523589159630486217857884578422527074095877224502844864712906708342012540815778489811615650888614557544334765785672105563938359714686150137465888444644229956663654674797420808570171446644096884987803714337975087573393159978588233148520451392030455044610314981727325595811475875905931759423163683073471103598449437718978653195350554624111617323558321827552037131812720001770350630881348991702407037002218664293424729868727403520065473839336234672327922529116651547386340197088259576650126473270568558077542138778183193282113885754159007337540796962424099517366536327955397283004347697963908595754970609016490583313747772394921591915224838030712101090548340746087715595686987480342817802250420318041798620022046223155299705908831412036274057976743622596551738392903479563308438338946367246688088362230745367381933121926249373662484086117495851949647619476525376559573471221716336534154321519939045035178469587941518882808777350366431392249911061979713917205085231503617676774194009115887730571237365502251163034370754250886340170488176945271667352584693053654758846455794622281472762722806312777958880630740957092478945431657983453601494358517231955519304342312754800072544325941210514291234792312638107050182086427901839316782856005941119268977238139973547707687377421757953567933600041167955836866374193251167681925912474564497563450434768226362980848813965470161253223264363463361107112522522175619883153021622353151839758965675972193110032556678483709001552434838083182347207813360397248438436268361769660304999651153116091936785056488456657238086782041051809023434483578972262043162981437438174232553554986277030903979257713645378698429582654203065091537999306394876975232778777689415112798788785576862539620949121395859916316159092305372835543367049323613612744542944815781892407873433789436390393865076871025308422014323658097405104056150164149458891351981945385990153311225373922130766477127682154983070802529763224699871299267634529431429445525711053485274560695055602180150176848498871977396188942564760800121639963030934746576789550036516550035262192612610440367087583529201465595290365130908869778825318244955997878071276114971739166076563620197315441745243448557817664038192332406369373701700547754389771658314499075717974765302985237409969888587906294676890478645143756776561140816208850321248167589771353275506471166458454735064699642357568019855236314538026294841901073645900706580579882262927140045163323087347573471448362823320583037834584050608930831119825524262315491751589121763708099209105284566892778115708523708698654558666413048830)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1263255097751092375137695365809708809010179,2476109802223452991498623007750,309517774391616823043767305,2079954477524385385892320918540,28272923431337261712431869412495569757596434693744825481730969713110334478,309521022045592426819370000,6277850110828690433699075037393116337434977442547296254997,34536322565486465268759,34536232504485276040217,297429992673586770173770780,18733469952116583471795121380267018381922286621,2178967919116730649118830902305,4522067079435598882,34684058707055683255334,2535552680641041085551484877866,2179035627816958242905461046318,2535552680641041085551486450738,2535588959042431487296558087219,1393950783449644545547652123200559959686199,1214212565989171578701220236793348524653625,227316080436573298571631918611824426043,265991427100947724402310204,12982049528298380028404998834240580,19960030464274294592935722260118602,186104982232517322365671068917446622284,208701371739604289151116393565360372814,1916577303738237712725997696316850756926543,23761694406671751461969,1465838286044301806773513763932,2535567196014765604528758209632,3127617119229897176736908025058679824204766007465671548175452641606756,1393962748205616195613820747478534190677096,4449939106989620329,9367570668029499538950757240371538040500687608172016974954,20771663582629964478425108410547308,309521021757291681923480685,2535603467923100116571523136624,2535603467923172352289665989746,35124870803259837332598,2198842661361722366229431204986,20771604173593942523101506435038333,17850580576883501996406935320902783,309517479477901026290973828,2535523666421370264075031690376,295012729672812405223931023,309517479982480116350467216,694454430186044918322924641201268588055650339371007121,4269801719767415954,30993413601521029019040276230552723,35273453658931121896597,2535588959633159482671196552345,309519250869827618843933851,51427706686302981775502426270267704778596084540873125411601566,5689270011638713428136294854797976210012152973142050389153,14273816436651943170311017570728058301887462562,34683860315545277480101,32617572777710674951336,261155133094205713235590315,5689270015292958159639315350501497885588739823754681957550,25476598186909184560250469437324464,32322586938345965370547,33945288105411483810997,1039986664816476081606465686439533661011127,5689270015292958159639315350659957837394727342829293976768,694489141340569721640922336779481733335811259483208897,332092513107138,340888605998275,85080734083956028188793194526219582661,2535598631332954807236491754696,16877005108871725987103547402501321,28558890615315806407566541313326282,2297877871589615669211180842187,28558900509164714133691718383451361,209897569081416833078893840142750368284177697498355958243563200016992168230221,3367337155829680722555200912719,17850550866327872476104103329414484,2060145021258005555851467177384,11419244808050034452761930995171793665320828359,3733781919438451547683960569296,1897347487522882493933907029499270590558441811252240757015110925801882820509351393,5689237086929827637555353562186064777588286155497629203940,2535528505667036074293286878693,27747831922914379166236754385321448,555400644403646428804307893589302266052077,28558900489821163078004112544546287,28558900489821163078019504096722416,28558900489821163078004110933933553,8631781203356565153937626084782490309680453157890682306041,309517479045548845933936123,3723878398829110705291095981564,30992789678531565876372490521918973,92082781695]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 9272828253584891051858666975463570563313915732326381599579821214277907560469447464932009728225577656275873924932533592110091233735446673343018323515098401579562140614084352383604819418583192614657647863576929584473948516198205717881209626137148866800896506338523676904790624153282438963512494820592394843038381157535279184664654683571848733937155422592178327155475294112205598603929029184309258633793754845019660945917898088722430244537541522601349498087016929297995837830169371566546634780802508810877592306211425045150642106184984139908572779698228190508582735799407469587858659661658069648803937864797815806208007145701727981527292798161685685447964128005750334747844480517782108958608570012354375825235502906442529025771703547462815857027972213311934995386596445331301832928425991417877257638595185337894463465748965028562915302640891000546448358997974492081711166611864198409323051261370815861299991733745383623386317973102656163208512718676148628969866937992690838086842823766357093334370244943330178635267384908478844482255894313066800559709794021788654969714484122968843391298187351218338997044123800337203876470445053217117162216487790735464246884960906079742877295918020860235829078470119262401979754452281278744310859415358100941554986923235253012398936508608699068181750580386694530376219654898117169192139837866813797249381452023930221171707420089300727057954772523761523870678046648955409109027728806380078828594625152469294937172919829795184564123402375663601865338894991517415934745525913757460247721481677477637505681120404135362462703929378833303686281068500779049034820959777446595584661981809195905565879142731150372360980572530398778220866061924561426310491888819356381858277577756351624974566616211636190619050136946016095564301707877915640992809501625815702335843041802905196988795277197034688239397974880866765136937619925102073099798862455823339775043430234030837772715475942033566469134414084860294794231390161895396323742703596073703044321191987918487873664375778161176926270385607684848074080663458939321928342270166145855393477009027454015515246602044036317355475062404070436529379479781940957555599687821034550121684273580228242490864194518853393195069491903184650679417436088070368395381098192870263119414280166205795410235903016980718980126589124743807825945032259111808318209912186970046345986213887405752404014220650875402236873708225716159600788393364224166428743102441245405047208205488184224059241904119256459237732339764175884727881641242512940069476553354364681021107921438659104269511461805429848893695126610322734021245121463590984555713268148531842294343386518374741467327643269317361664792877927312372299097849949866021477127936203328102075947393948428162363653997012847285963752366891400151538289128667898968835301770395754085322330830590229435822395597129933368604312108871630024650535286445682114176446966165743757752662633186775656969053447811616442907410289641241434862056355795756323801605241131933294237055461427226828557750725712349968523647307830744194526978213412839895634978673003062617943133404484175288077124817445534654941599961224888472024281697842405758221938657777422706240817076222)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3397021115976288838954561256960,10304702164991478653268008168603137,1393962748367885433997987246779476648934915,3783299521305050677263134080518,68696821881968800056806002926839884346415706324496,25621816977081880702311228816760188607686073555542138709912065899774787091,295012730825764712262680085,20771663611646397596335467165924890,3451284598953646251393624547540289483111710804961209529958930076712489,233957190387823319561273713459530186285,215211524946524076824804911,2535528504485831964019036929585,128623563362610562443501597661588184028190412946996,1465880603761299216141966261814,2179001770810855669714056527415,2179001769039679858728206483000,267203747914057069894876730,85080734153315737502369270107578580546,178940502614072778361290308,227304325025605710206942790,41524033586755115930738204266361588848882674140238445282593066383315484234,215211524946524076824608332,3763492480381300654491941322318,381798037847992985697264662998512050801177856631462133054233296468,3783414369405650210799482781269,23192329380927145071080204594241595232490810983219239376926655462100941219173180554839,85080896402660028639841881043818790490,1366659066207492733503746379583384257019484,113022582365,2436519902286258062873483034207,297427631382437072156180065,30505962323187913631267886192148068,1214212565989171578701367990889923564486246,143571390723706983691033610798794292841,2476107376105762890976389381738,166173459780890634394043350048433978989,303463109778391991545773679,288967364398536516628856432,48258592220999225589362,20365975771641299059039754670259829,2535596212595763690273428487799,2535598632220308038007747526264,3397062224620361103849827090046,822207279377142393703076369439114132209284,79292173507505839827166996827268746155130293599878,2281419161134938358446809888973286359973512,2297877859192034612386282323593,261155131941134673973362316,696982703249649489134168797501668012834446,696982703249649489134168797521465664585359,250273620558495683493510801,20771524928510009045533165497106066,381786788693171960363948757073984131271414573246903404212720680596,288967364488604090190806677,227297536119247087384542871,282921259344760264836660888,3127617120836957853565338137521405944631835049311124169167983002173087,1465880602580131108274844876450,128619281042344424000567982643467833382310622543523,84416120135610191061536125089752268452,696981374021653698172928871821921461386918,209886966866596858317598881378997716814108912832587040806035561125851846590157,84772269309819937616909447369644994423288389615310,5688970692084080123366509450256118426676733504960166543055,46604293153742134244287100272702295009100859906341307721105104,2188925842863928054217504734930,1862077030608663110708699840212,295009779274655323624324821,280502669439279773527850710,1137483809538727404829559868058370530181578961950883544,696982703574168036743981425088598362341083,46604366728495334565496254020910173233526268242772814704590559,170158709047117440191325819968521387746,3783299521305122719465619832547,28558900489821163060016111441395430,28558900489821163078034907997388519,696981373615817339210677008224256149929706,233955243335930953367348563525986172655,277818063068333778743005314008912379633,696981373615767816776353793599939138961145,233957190397734095791747765663678086906,28558900526089675608296515554819835,17850540996659252407963183596748541,146231631844632595875175642670782005005,25622100008792411322385366683886425578683879961129532052662242792503164730,1393962747637243261255917841398660347641660,1214273716805753064185319942016451041312583,282921554708838226303336264,19229903306032594525466783772098429,85080409565396324542168056528774938494,135591316833769383654717208512143343519,3127557879257758582338385476631900873781528136883833040716647417429983,11419272027979309335485849679804865292444516324,93546676540340724245679851678708480390840759205865,309521907597407550073159658,19392330962053210693746513795268588,3387273556539072474077889085423,1023675710514405512932405553099498145333238,36453720791757076971513,27748544975168081707646068865155067,67600160408861939957363358758071749350655874711549,766336932604638102103219595538806293322936100658266111]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 430807378739915674297894376439171313203614346766539874962855750045834200210593928707773424258347733000053505946142377383546335790647525729571221247807722783125732690368788916318678585331318169891316403375964743403634363494009704128807514848609379081139738506251511305219190769564712245386871735014038360423633827600762393442504261403301064285758849678662264956082388024005857175484112440688711162696039533497871013996592295218843500848648283040358421355161567072708112984279845108478507085702790160299354169626064077651563527151555526172010240537466579880264243588938055989668984564907468020478906974847025564742772694128304478377719573831256213270473852789121036465741911232597259701963144571878112384161851009573038428634665636867394456105363385771458439728901591340541605050366998048246150905789728369305703942398725533003770637046815485294858248147416266318574728626843889121889415697314241916687032426913865404610006775381673588845613191313129641087988755863450367991018382709737414910431533656137391902975187214429002930080429184659565468639065041988327710773469566733468005267328249830068742614121496964083528305270539377714301423201366250168165769568945095148227319087350018824041248838870102029590723187949005528117438743620327262445523285397301336886986595257125392867026873932881634752425402502635500495718585412374088035980702633384992335876848559501270730533573197515634797465851355614295671592869556307896970307189533270990147184266893530944046583438229777801890524428591377641921727256676164415488715981972775485150140940044404890865668202178226342911716640339117316886727773163589367560195759769447661437684617887814921805096908538048371823180951015383635630386665525844663447643285879569709297229481567906164854284620179297268182661812343480555192614017173125690619438037262809001617707662029025769426036953720110061378020558685864826201321213589021311579200662132991588749393041468449446326873679685258754535424809506824361875381521819477415409800210801816465192473868850799053712593550105340445082441854657607056631028021858408025555510779392186666936898775704175748026671928081000275037680178493302297786446864575679896559555448679930884079041095789339998752852520883524779812288424596639258524348546644083725780615351411314905782859200952225454976218721257298529732495091455485588081018148590714019617020847167410887867215681108003404732364625724362348370973871516010026213726133808453126681655655820851537664414368328181570070280048546203561195525909845982842327316368318166054306604314009010905668529557333241591144617664881947082697937021070005674504258260417755738059379527786738139081678426916953010446606763664433624800956734410689780456198283664780505147068024651868146597914342538265221270002968299409248524756560980018911671532568739120037395134883932491530697784595471668049676006195229708676399756625979800890499901952048934231039309347258759422878715092641209004630001919622303595608059797131671182768950350114805456633643400568556434666909817475819330844017072340798939246968925204857119611863898656835320844237427527760797183985715855614953311692539436580438638156772438825379445231445773821726549755561090265812048209)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [309519249140214446238351566,170156112898653109205799771462936969435,288959394504172196780884188,2367161405736433252528250470621,766334008129285576809480287614196562318130034286051559,170161143778169461150926210684360343785,93547078051767582522187787124387058048439151378670,3451261559077407988780248599119159721595047167755276273537063374962941,3127544713011662107152082610912538576138428170101722748378444145803587,25620994595029291456987314001491974302089880567802967748848009036576506252,309521317247553995839914384,1393963412008169172878099115097922611331476,25312241455693160506132925393428351628823741095945177708151220,658863765047480833564429114803056401858998,14511042601037010422699473194425507481696889406789839648024658671381054672635213300179,309521907597321788165472731,1897352916933808088007505974956098872431327052108733877036683185177426555929772519,28272923421464837239957521495582023364199763820999651061624591245223281151]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1023091389439317851960905516681312567205617558764128090107001508565645918991790393500568018796081368942906243476325467196987290603777755611115162242662905129381661487383222791017060433674110951452826584276265633337574623629195499284538958035092600232963427163981941425365374085857231161259533389909693582691172042157977262982185047018934612965036611105392404728099954287052847902175250701444451602100603867340159982620327852446754773662403310880575413623546465236426697832067748033414920696322121649323364690164515251880804665082044614982656844990489136159367364326939571548496295238272439070802634646147087765006752227519084201177814040788157174023458051169511989308772502990053736012092275208286008633692480287175102340033220846762233748257818555756322539863914252884500317255221221055809214974390769826473283998942750216023161478475570395858889174115910959038215778650650979164385066549988193950040873731871810015986990947443884393310696814029783986299545027341696566380244959234404677724494688876503448925141107479332373069656003899313407543496498038587006516734226362334177993394349121744587473267451252090206459435639372045180581994475220346053633266465042716119829820257129708283267188260372696037868754961080637486531469828623866708045003062770978976061035546919354879792303412112882317403559864994075164708302109263078364271621195508367493548442376080770269303924728253321720841234941383640388359263380199179192278660987267481834216816563549432967067536888830956766791077820450948566799714140087453132397052141145387065133494940340477964177101086848440371965066792753961104250092375432086795131286759071595820804555506411989389232480878670667699478270819950586810759588318914456560404893920862457117925010008798933596750425372022201319034560245136139454348912219844138490662122497217005123270208959014209442487674499764840871302025213004301373614377241091457705139292578367974303664947610555310384449676102131956167799912429557635837791354762036629587827810502075810971019999612568722868374439585891540824739890981702618810475802002768760979924770011381868768067083829284177635878176204075784897777738949506306590213631679995575043912710263624323357972115268440010620215048032454362985427745988646701080129240466793621004415540736881297971650822042244045243370811801045753005890478910689426528549050230511918424994562750857620548790203663483169953367245975057521801041125849448233488072259741405267628296729672582574835410754207883671500603294708039439466642835180964600523353849317571690258349281842534858954873510799269549453008832908670617781442032534253740272763485779158032644780149508689348389082254561073239659193141673707115275567761556714010092149996799948847567824681512561360655540433299696602299096007664434505723010597475515682284940332389186186920287991350154644247935670597534671084)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [386740175263652129644796036400809579813680897007852871099245019654,1677034467512700373543152785162905922912829,27586226269962689858565979925824103,67599937363292345676968962969742933156915273417325,67600115796479183678860818344530793164376437605048,381780360475056409564463209339909494157519342615059533870278296273,227305210901653616742777555,309521317193286483294438137,28558900489821163023976308568277754,302804980937319702625919282614603446889047388229870331880838808387,67600160397969580740017964897435512631586911470405,3451274723113081669282958362668386568623258030781314587161617204953930,3451284598551911731333332393701672800404807422804588692952676917756768,303474621195194764621792099,381781164213809728700287480812359313858030672719305306740317668234,1897358344356114058157471030046036475341116465788128099293926206206767792547873679,166172891338591739148200365719557686166,3127544713011662095176902811785332651427456927850134912014780060844994,2198774960039219646396269216708,85080896432399607344208680686349730758,3464734927089332270022814087951039305802049261534726519730496044712911,2535528504486606794270303863771,25621008083230147818913240083960423401546715429972753995198523716974068725,170161467454786049934808116672653575164,921985396058169248689135119637536840954666567116669951]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 2151462005571994171053198793975778669542167281092228526150744388732879566630482136227049530275997849642743605518573450946313311261227456639989235241930816954793155795303797520615462743273435333830402312831347611061925172748538892391390974019699302500915677809389758413868718124076121097501119092616691474962126882217697097210632708043618024057300372084932557255017861316095770828232811485020174221024763506258891283536600888727576094008262512131278016802471150585260831029882439051635786671020955294898384098768758761958055450409682433222080355759850684105049585636454280360953403705538755882085379958039298369806041699201481973429957246140626760265581087538014620875663796015759408210012003885458147028794081157376245537918714784306125888473423477748434628617897478305572314879553787842976898670798045352969131804204073174155246613194628866766135177697197057370426488818609821073472854711348602022546448486817925103126709201793935591168617102449650560113975181653890125611410502075640775338630153851481478261828472996998552617792918572151377985478447194862661287361252415693547432955448474507355673138058302904759167078164555399112437185625951834387899380498781911457559945564195861020740377631499905542653461087477165070955652224264887376282901359111607541672662237648160835669523049427755743706437593652609796854824616706031816064934238612183748654864934322586238350175078877169247740469736613804660295295571151334885431626403486483113882775430228904103040038361622762444713020109300447574176444740900118102241393739439016134646785151341198436631326355878250001686272162258560347901006542331755653241458396505824160529009135395694580904009316211775463407025504654106715315525961039687369699607106734373533302559340769613930528290051966687616475558030965902044147635301324447558341355181237500329599748007302453269192901955833573701546913624854274743224145833831904780718932307199886936142509393925369189268655276761993258152804955350896215268513518475118483345703491394938944106534598238152435210700730700633509596858690026864875252181489235214921916027499729283877984866339904637159185206541771354155173610312204757455854241315390575463592767744662401326816036674804533376714574607572100163469774330501637245766150650550394781951548412106574489856197731157223795206392950725930357682463288291896130389000195311710483356355321914569346452679305151404109006233975132852391906112516494915089136390409699240596804510723823927749263704546257261542804476540268930172653068426048250933080726963879442251830721626575562370890827784192406414392516041142762448347729923756613917676480850270350373981256686085355071013434467760760762930205667917452146695266620344772337208253409996864397264440359026776207393868498652468360262626138095363525052031544646760386038030845210138345076724488506313980088441482042253181562606436710610467871492559209160525284159479209836313408895305493628445135667487641756500)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771663597138697861373962836722741,34536322565486463108155,381780360475056408102649269016764239676203238262955908682127688862,20771663597139435731136911218787487,3367337155829698736960152650913,30830530401702795198805484865242275,106350248156693229353967225722731283624,1862147413749195516107245573081217633109164,11195671072365865904995880461569725013209105637,178940502614059584221758695,20771663611641675229852597520713033,381789198904031023651665190622821019671043283734274220704494175652,3127561171874081000199100748612719484472819914946770050540640571671995,26947545401075570799917707267239939308495414053172463402506910985603302852,28272680694711193970795180347347376234130980254556896723125897497030346195,231611788776474792004167423545070625557048016491747932871836867417756752463329,8544893431831489202565795292281743983934861589696016506969478444738442263193273905711651100706303]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1072029409398950759196237879915190596714207461244744845987721269542018655331818780202778343088578861391764594152835768588387700018034200833710072040160964793211929008215213039754257295428123218410689917409638041004943970929405104527173791840962382581295666375235330333583093960030164156907768472059105659668601917305230116646264330344422892935469193867863068108952465140490323271920587465186675977000547677199126789551226238224986094225024714175076942523372260918217828944468934175610723106501672878386831282102125045838421483722194440166183192596747751001171924127342140441106229419941623559168100854343266806121170367784691764834991713831542564301147005529104392045503526862028690689373520923599318359329364265217006955817024988837111856173432118756037186810660170123221217622142095512234662780942261786311104667321773246860123753662271879452853822628807738498880196651438953469976539800972459838278182693648694676287097142506438500090704960940671663078269319072197223472476999035685403591977313144860461752974245528967971552128746065723728491875170788627893693135853807074098432987001411239516081844864033537529794946379572799845982430837860688974633585820937117676460174389239740078606286137725517829548953382427807559930144038567697681844948118062384995886590722370628182061475945076883573780202667366196304908765511829872623194336108101633387731535401000551544998600609705802879186814203441191391153245369865161825330111969092159518234611081194002407267895257181657384255697064184612215188271002252095394495405252573126924937994841156912479488311800907916240473840286951173157589709747304469651359986467810396436512251665420222902791881045832681823133083500223601318549803877534268123407397395324166297619808453618202798887318647286048227972772104158285269856595851011794622108340241855980208656863116481105732964549619195608636700189161060007111832386459742318175884103553946686833116056366825817984931784919597915338868707164622678280130081686096320781768704375622853455200236323549482671955342302507396916157552319646970422257954542118909886982245202930226561200053341324406629248636487879749524468176382876447909668546656694812346126109668729542546833843938172541027460156037710545198427397390421847500539184969667296898824213281545506636158071392523606719339049739333627848693052209368730525322518923351460495985029499109635182117149417424175097602929341012959563368806066433934281955204427216036737550856528649584189441953259971522801044067309963178453138555735775545904055229036499977501745722733165021938649141233712392391587361168314715037698472680520457653688580753561478006766529753157596519372856187856696830804245622464721137486368645386380036283294403659261095002135037700321924219249677900438542025428529077070596272891618019164351001536628746623147136987238935190148870464427510547931300)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3127544713011662095176902811785332651102908663632536277579298106689093,3050424500902124420003460171343,2535598632220308038011507197611,25620994586799559032478736422058303727421659195964938787106888026551666467,3387157494051966757516339890022,4215745322583246698,25620994586799559032442812346258862172271013676630786141269489948866037662,93545918293216596827508197420268712624887538698144,5575817930838815084372297086249379895020505003,5575817930838571576614809494807786137689311149,265987294922151439010514903,30830520495764186554722439661012953,209897015890164209607792493134685227017883187887214890452379603392180492093424,36454765969963087644658,213517285525895119099108669713707467056813702391913033697570774498629070014463]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 36213132451131947442009753069928487643472399382464685451001280368808400035464906660283820086265132302446255585437021165021554605514682109672948511405594862740481021903658720867339344032411026215043426909282995796846123229896890592391501824019858399310577656586530026431139584550596916175661826599961207059293057487971046590017540908752903910365094782691141454991271083739005757961090089836090511959957604870533286863083786352737908780130514879620262466646886183701837867175261832453866877273686843146648339211138893450756179267257876216433887695964254693088834930869171915523484874557127418621214286921966086192677481566785044292137849999132053002158556667261574130934188538430809528317561398520384738464601287595847652232126601410048024197338517558984421420089618282621871449207664083171471586104063545740910442836925760446946397516581095509062792123178850400470897406854715091427569215978299029589239612912634503008970753835650117532458516541996876943334385464252525640245075325524658961777821591819231523466533756241117623210312847261466853856302935064229212043885298390460128099233118696596168673048541083249674042421131974914847966581566122329828650145724937082017112451353317118025106228372788805654456430877902660235287744460237917646438057733507185442247057370939111315557474449324529602338990243974865986510830747492845868366013183656063166441999376082361601643438711573418395319891614338661321560908055192546813739199659335260120504475748653695223956066414257306027619610659934306860032671030735989467138243703261735412162207189197135591480758462329671790018343859064552281192617063001503859001019716177074768029022923969582052877636122763107174654416342720999549729038565107057420398551900743303899914220669820161693619538197635611246931983740960128219137317451373223392920625977645631970451833056895059487048357835090165053005391886327198959911555792485840359710723299863085319581568709030618878937732491328580136981381559942739036523333185233160245268487438099078983998352819221465415269236379585806077579108060803590138614261914059909431261975084106925794156361281228896170321764320767698967682795373377444617939324294443337152323597258750665134518001559330918949595938880323910135983582461637065651333529523096561779810807533227433329085297599451588856404581217257649239808290223750065403987653002327747408669947132469015019797805683737897101738782287435622697489276458782239233749880044758133861210829983033803511139194045086199576850900226140364518179149374875432507942817461957767811464477629585088854854223785471510523300059519303148898986254768171984717827346028305210290080187048339788681222068016961920883009235494491395252439148073824754296772890998772920001752714460505787944918212951613215973581176244790076561914978238883903743414740803260586167984166570905800725379216134925999671032)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2476148492572930182280358283279,2179035620733156281831045220370,2178972751277585727135343855637,29074789135630457391179,2178967913803419855137935214683,3127562815771430545952491741486676181467618508609367581011103472601195,1393962748367875472442148667154574142261406,1002340077676443652118217679799298409031114902052229871896712815769334773774952952559966242998,3127557879257758582334365276579128509416103560401770680271513426774299,26174549810221367309092115292949087327874453644925602988405674624384682363,25621843943598112042661646816650097879434218547119098711970569510665505154,9679155044045136116434819746128889754409290124,26395405693318665350290027480541952142352889132035055358170875399546259897,25621816865172907126956549690219005379312362147935011054935111671835183571,51427412279550839823124470619702010288846155692985577305065949,231611346956875397579261484002782274244363613303678691256256424078198742501862,67265903934147140730729997406424167609723648915891048181009774772482274528371460915181273778038950399]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1219481499323088760705015835442158168477946875817283893873399973910169323268714246790740370279553106489397909139277516252033247047422944091107319516094324153267322024255842409265504881572427751735652716720978742262206355024620071079558904855552296752735391753749228850345412345095447548745521579913324067330801409747951957043701523213227668097471972552515952025234476769939742758180807129501853592982162656630273409926359652652162395570731575930678707413252408159098798630043049778484356761445145352567881218617395141810817218417691709669002326627138344477049381239524723266739784414429295340882211702860662989104560515455219138528541277949628234500680436013474065149616992803379718658373185940476994957613591697475274812076457934339767018728696502305049223653037435332852456070201397822572436243396978120754264120595734340150279330101661817693645164745283401412615954650430718415690635677062322789038419035662457951191916247926674130623235346481280951076126786512937864826307437822655948752630354904397951300169708574094480991570047202970210379565834431171040347417566422407705876391017367330975494992918044043404105728017362196714096081310488455019213972473681990232298131321985568056583821995367260873406436480592404857841258519017534135438514989510272496489973455152132119587484089165860421645435694001900736646400968823419478103954286125081154393103883454185429521254753478854960792056799815906958677797454808928626334538226476862440361061972710148044388737467694952734188733462910162992467190777412782453723425735359070861944257070892372436852347894038240176442118543399979903115036689356052555242443717713304699016683413509367330350390474060707547063568128992558517711289469995163041697634537444439651954421961249551890944636751452533680433084464673358527060718507709094710763861766566662116115872036710066647466933076120888424290883602101782018932255124223853564885625029045478857180698035345069596397915858395515368832211096388018036567350844087888654994203111291711010169301499791783354937659429931083915177703994827723847438171245033530594989530593359252250503582398087732422069598149888827591057670868388045376888359731375757854163483862537764250841654413408523591145036172136308505800845478847316935055016594217236795358597753931330181842525041908782588693465804430439988270766560620215031856962427664223457092932397845308113266906931119681841163775289537941911415532916591356276722586330197473450943450468550747423662037829393962509189359472052842093973058443298269339793066227149620358405638810401759488848802032886061378393933123667765016778342382110373242060269382523365007424275741419690618607979707404289192903006260934976358936306648861073865361277506762439678265987110865084863577696743018983959274007730356059995340146989668910998630972532174571290827582207299751102208611845504191039237972850)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2535588959633159608019816827419,5575817930838815084372297086249379895020669478,9946818448224076266951494919852163209087470244,83086567571731045599917705295989590756,309521317193497604560407271,28558900518836120690575755157490408,658573108171346342697327513922264478293611175006882542,3486193907448872413047189719791,261155132914114519732603633,19482031696802539784946,46605715297627417068131703128229815139774534540601394607868659,17526081796417994928203347501468406,2416724948111604731999782226680,1366659066207492733503746379576787187256057,381801252704830755327024556048229244964846872440614889098110749435,696981373615817339214071695524770775616252,208698694233674632574857093867522312958,46604047909552783121667815965432614028070641645596462958430976,1285044473919315515213890987942162798758661,10304702164991478365028828407679750,2535569614457565370476894112519,658570182937877378986816580942228696264553105737730835,1584742191379025358923307436941,3127559525766921912395936169765188761478562778502019193631054749944751,381781365081065261073938026526966765171238082635818246415485160368,2060145019929353439854069304254,20771485302335656290029994939796428,3127559524762487555019451830664527519474468893723284041517200472198121,3127559525766921912395936169765188761397433140087412511935265744800746,381781365081065261073938119086429672764506773685043639420117765099,918381202028243328609742977477718375030959959184578820198231067361218958194576228159552720014079318051839]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 90441498122441456880196320155086544478463362432521222087023725539934622719427927975045640289266216970363731408180099639082097789398042316569909899734369616719009461108587441894234685213844377859009394656154870787134888269762161558565128138775565228034217657299142502195814554934193933077112641173938178212106184336052221567576090169383048024140993992243197849846903271905108275696145204598136106999934348488374251540679052057899575684478579886213908975445027126331708088207597565011192069731203876813788470158653163812348962609256646700062395516159084951603795147500028981737780495185794138214102969546502469914212486830621494334151311807129611168928428948441079799211681735449212767996188180832702813604993522993709143874489282064667683788578204733423787789664980484465380164422726778083205230389558187876361324252794649525032971460707479482920610892763864574752987418604625367081973509560945917276848412278013412060095816095956643011024335408295824674116219279944650055732156187966347214506238378697347225606328949744761354673462938479237131086547016638097736745114022971101514555169695355280099096912849651771995762057379458115139210363425910467261823097434164534110047427725717105501430642611287370278437086259453481285216326656243564194258697229546455730916292359958727068097309942208188785120263539776971730576470904842988160043246002261754611235416823490695128007504219651995339895247152191626911466457621441930837284695141339873052734039642385792719757147482299071684185183870065971419124136236244971019913983216489761576837217140356458543211717315254501856989620609078223412724180790308835328155582137313041518972537025380356572666478468070900857851120616417981697265480150382747218595313325434739623575075893995920579292263541921891912147892177653372655311993508353727477498884389965495262889281815252832539109680628265690725118064701595399168143049751571541387268283518575514023198423174816703337134240183508018029680295977056917128163394839614261415940966396759964924482504562130913679824442907209657274983171912413219393149575345505458604684642489166214315864111802094746901493385775875572309033425006852777949787575466346194873822327350398602090222449199765919959195527129624121295143998365318406467088022777185276244792853586438800985018441890950815410708047791461449027637613233868553187604231406876397089505808571624105096986636112997338707430967135158028410891224371261960843832542200893922321871067655626834262109101876622787629760090852772474762498551811994576269696410056455996381645376684352856505158443018413322465635565381447396344064450713503512030491394039073978689341693517407892681942869573128804850751713884072458849734917166109006520200207685681594115765039624127626716226149004437699762947305303650796241881883440863586111079783496427557174309823956054983170452147788829965102801579356899682581876553599426111229610908328901280762127206822922399687430306121730271130940926785805385953519332)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [5688982668724801073975352664730385527040224459556640967771,3783443383182509027734415428719,3367337155829680722554127010995,30830520495764186554687263879351757,3783299521305050683860203851215,46604268621836839668962297903599326992213630005321567371185617,10660888785588778901054776067967741510870912472,680645826161727554317329862168857144085979,25621021561558981442920784345665102157279978206271787038920606638242450932,3127566108588742851919041057820447040683591089632786503774488114941430,170159196300359219305725800727160966650,9278231709530990934344965312457664289416171007]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 36216311264190483720025117228701581127112228722324475920156669388679352445677523425695918415388399881314578510397439324559902227494580410715765184970882919836970524754162141880851784169976902678520264009864413596204258288434361837268755548851563475847705944134796774541090601729368184057260376084217443977436285027935898743232473838487146872503239942318558704720474223009336273366520908139266737990065375366827303689717615400196650216638635110957092601938002470851525978691686970826370864846639420587124483453562642081187169907581527667478398226346613080134108872698228080019677537320852030748523988623493040985646295395285369769954678892345073078248428240430576517160665760355876716717970163933698857790822354928382008825316659990899542451084969437722168671485990540754109839598960057543494648618601321646431092096092258646146573389397359577233747450913353312621293979042532712563688478197852948172669044198806410124303315795492045457204971747903628137316498743426480250397019916490309766121245192254286105242474773061855002858944362890232478236473142622952974586933232923781302530747562404541706234141869021756623433381519557897165276548063598674262584711781757816152952078096763869871649319928758097571867570409094458513058369504825120179266327616515645184181195774679800398950281133676420054824820263601158407460640722413410366998666049417041578711520709803444890377708000104566764837442592175461674418137287102451640210676973734073542069910056890317376423808557839024008009527615248200419116755367308260004988038358933233871391027372389111144216180092957747538881480588271713110024733573895228831671401372394011735920160479511135507902830936762025438915417570983832820952472022853303492931613125656356580043761900754443027239967329908733982748915556515474449103200760448178949713893727040669113141095899778845831661864459990040565073987448742140216424226740089921131035204058650148462187728298734861887782895040254535912883627262499642047552205186650335326760465161401990606997659537099405431129921321456567587546201645426283547393263829682822923825294864830388451946824385147767565011769311108129320996766926166870736858629318795970025645857817635672171458784634387413805455082441243924406056370751631442813217847302338016805994639117757045691636345686506777614300032777348070482509756630119932210455101306628147993899298836654036184171563247877843168130174203429688561566194788999811796625491278329406632570913604828353045707026145970964003190983519762373288866727453013267479671510542275279947682101799335376810943382943667006802745581385045298775427703611009213201224139768941585324003092625130523721024171129036532372235880567416159043012999986253665415189819126925777063900662029879744172862451087267940869010298872542591608796889261273666198330338819575917549210528874880162347207945294932700268156697024337399139196768620380)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [37782931523471180516876,25476598186909184902532839894863414,1039986664816476110624374850135957003095621,381782972239836773915898566628472539145946177933689758760191839982,28188894899585663487741,5769810368938909636018750498304845341804782840223583080281846892121857,5709671415985387095433842538950714818587938569,28558900489821163078034898870521610,115390162127061298107414873579626612478042126963220620342258218277119404388088388413476664,3127658256843830206887960605687123248598313405500452023603069916204858,5122771648927294280946742136243596794991166451159679309329901703057214,231609800237592483576961996219813213450742122597585544302463009356952558292804,46773628239752291491442227735446616646686545334139,381800648558323622808929528211488291934573922166621369481380155273,18824235340775347997534425465769872,265995558306801545015480219,19797771170528532677318195191369654,2139398573428091102713608949709,2139382853850444941256790134738,17525824338735171113240961443450845,381782168672719960009269704422449129373995461556544201307464323067,5709671415985387095433838554381930699774808062,2812787166336308824630218084351]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2192198392717432688788990642269174117011013543794041273534134242459557928304173426209072758477039377235566418098295729915097372370411640081096089270811550807968352585004760494729058709094745348550754462316610620202448522651249065631119452805216075694361280263141877554923731078680227485647910209293580471916701459900010875570987850680815051262273488155057640706939791037442304695022371420866028908518733188501734661955181287472505512001295035723650072858827230148474722297406434678931727051766100498426660992638626609372006419537330501923674525092601159928084228364695979727966706800324850862080806486594248422442423988158810607204277972645602238869936488351178697322487859572927900118751726781269277405189956818505205455678769258546336089392565861237343589875296508193695628081721066369468126068033251552371338141738464826067435958149643552098763707472977103388127545691348421129782720986199926785187050573000720483251210748684593986516569001047934855319972240517288233827192188095151977410768973248791704053735928659183841826381509995271606678497019834899336063858890203548717134235409428605399656259271162379853925514608051522856998873686824641268304655519954143585891748364896162357301651417873039660891382349766781143837502325957377784439910692450696297667426957338253269923830155726720110718800504651942473462249566579177417828265313623690897497771919614660047051316217479638555795099489374109500812532701639300405945388903690646451703214653747920436784479982420656945769099219530426584569870106317449563735857566121368899643203240197938822130094127969713416567054130107491463014587790120046669991567551810869515876336946721774128764766181378482076164691139030227943457336402189980679193802061386346165737965684682818768850634543363174761804269070055134910614252269036442944530848278101960414204865438545234423282680802148579890960606225152738575203677234707011866865993744882434130109475725145376846042193363286431950891063543942944516860623188092489190369749954886363856652864784509382697453754931751234162709920503026870683584883078028158183632391531654730294389816939680599052186190219322947507014323358804783169701665062890888207429008794419738807973266588104222366207846235444449652588950808525453021516938011954257512834923265681731395842681278744761334849343724439246078796298230258276009051212146036506712368182611443962718148599669030348110320758641875743805374124995955759684298042779958879871271120239085049035926732928544798990975104642040196689637634844536870669286381660981150252805363184051330533029516978640864014479695316553770840698484909809088818688238913940014128573196360969332260625732396301681251750311992517508929447061612360168289324304248030668278606422616842003443806369035545755048889408267587142856368453671769610997867166977426256780720761351691205253699999216434816410922245289781060245627052994671045850539724029359246418646967886959844942559664369134173696374367906745)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [19797771156017880778713777266511890,696978715159776246944607985985818578571283,295005647204031174551425096,295005056259517751550955593,128983229165866174076626465393364325508516498067530,46604268636806635743319037106114458458930470244183921069052152,20771485195937491236582512885813506,46604268621836839669098413509472800383016704213664959635575064,309521021180690184077529375,1951196625802976387225718542665,680645826161658229671144861691998114566486,46604268621836839669114747063085005429262946194821684509725056,680641838234242345602581349947332250063236,2104846901054807626320533313158243114355993565307657726083669834298067576513024404,3127559524762315903540042056138978341280476248943884042873981733622233,625338336124266861237607288366805888241263012015201031257745445340,2139382853850444818098602660319,579260996016369425285699933433432943034944494550574482225529377252,8631661474948665881919332854713695024904146763861271007725,6815602757668516753067259726320111,63437480724646483254575591524308740638037632511149701938308449480105019691292463951756545716430230015]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1466199695656568905015843981025928878702376639991850662456680460260237020710388625116602380822967151007120033699428158988681066327843346715896643879405562502730834945124212849144955243625913337090637798648063665316666077520936131267997921674384490980850907981252639438224627405647063232386524077292653413121611889957301022388689989280060221334812278282727586612669630514438860029146686400233876143387024288227451326942534536860620078595954211823137858507252451397786996120704490550852417416733576948752527191997049524206772193171349478537399152474050804395882110639395934367579754427596277257150126681370091445187051165955546607588707244198056813741488552481356331061539626602339701182533477816671578718036193559825372114898883874618259958156611274963609158643701630428847218994552633471754126917243641272851705030965480738728278074732878918292741121411516252824939899594186957256307384449909631545095850890051837481773013224301069372922730356803004994398883916528327210579081489373609257818849680065379184777391983289057177090690004865483881206090640495386560805355169287887629525956984645523871580369160399376941486946781705921855411768814006181897719318472203838101497483473216857558136321933649633818444789850121134915888657645060774297663350851741420709152747516291673730958476289738222661879003761187837678475689467775745155975839693856557152075895103502691916115183033422753182216102816828987175683150305824351536496175960336107550438626440926773619247681413895812118351937374319284840848904921020946215344491556077192559308938417128655262575563460957014833938663928888616454305340022870516780092204692547690573997208058045243029452358034567526628421454377100391880865763658069720166472994406522098418778770140101413405392585227098340800199953566144452181195040800647863880415178013339142923700909215723162347344094720687911191099006039105863964214161212583003246619048272376917110283808559406729796438699256615087870475781270463573031816854395355938125312848647053934766661447259073504777691340105052645854569954306173706624639413804878383462980833705396950300147379830251737877802763656160881966052616195612745500517260688954324365284189112327282042073532196472909427346956295449407093280161968094381796503058524848664056912495771294461279315852113669947247948559298785186128309173703897724102827232429126775092510930475587380106857560346631639384092357469035438051553166558966732215394958192843225640842622639322750388987969130214058958672152820861340708821751761793974892717406542860261091563008910711986933979808338456471474462847826769910123334465575826269744114114315329521526503271091686449905227026804998178796711756012557803981474185855496617981004652725788591992737820844921024796554476419223973474812254474588126518800364861005137640579848779345565484935890478159140546487275568412433142169981485958960284)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [691536855745082323798657701790473079771674,3763491271455481050865130689179,30830500677841897104213320446431929,5688997634501567342402624255810464720729202881506564297562,2535567191292615268062612575071,23192329380917426320276969858596528692267095217976642625818640344279728774073207411559,49017397430244399235354938027077657030338755144840450998424437,18596551996449538069370,2535528505667036179848013304699,18699907540512841338358739286265359400244110959629730936451571778661013650070001079169,5174322843515676861561301519368793992280560515,2535603466890064579184571405191,8519570752193504854072879817168342402715800471,1546368697395332417187813665117891214332825,14085742845523589821192475654414463009716654129279189572304565916213164448480236065698,5174322840856977451365665010666965907125457828,288967807336604443114197925,17038967250566775238913589023623702496122786731,25622207896298109411933137491524821180170005094830790858459453476793930748,766316469217270197378928993802054166135405790134031359]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 42191339612807919644651992805852919513334446368386491157763824240887287112671794721030704012610329686604019866432531072089875743359459371335447857575137557884944147157344322224563304841202556588270415730498648275526084414002521137532207893755554851950050542986559861316121063609317471667629273726676365491954414446409220563511126908118833510332007229726945454415763831868777873773134490259252929577952790342615354161169427449057991220535339378402462741795962327403806391494786291140576916130257285046719429293496784490952193532444901672789520850163112966886354567202912900479289149769837948494742925993327714952169896857004730124754220097203595049998734647015893097880905726731639922596206353951442942161845160848223645043536454497722345264073296669226909904416491649866069774135244990390451561209243998404197927213746292552177096046020188643975364711705214697724252688885206782994450406738350191239183237286677313010294174606763222214256276829858891178796781186018206723487750870941905612221674332951532800738071514316956515453314428765812015655295854273000607135179302405107455096565716962094857253086641972197241324840697536337408923146178265708928043535456040143391425948348875339453590233023870350968045403632349549583528091452311036374030619172947939611699641163188601143281992964600750264058587164662506809671500853546837729685943190188294842506916652423944890809147347591260509451992553628704430746555621721795595224270826725976923529931487696346875109936791878911626687485931625264293488607943985981427791036658934957004783585030621436730364451043456921151779220817300578525415813944000394811629097063816980765349617862209750576543985359668405841523509200703454824960175141181659689570433597956668668300519701205766772356993727639056887797280180888826619912042340548885159434664933411200533019910295345066628970554554396628233151028071678322732389939324292910926273356114641851144448423482387875174890585201299035594872294089782931377950367497120946973062380028851534468486752872367236421552732229174674154959301226129438577952689780638645515788504062441509283627961588219356727494398906394008667298410573351890291344063202203328624087917401452438906764370328088918606036997873094195519219466326454917004313849458247900443243345518613845574152401871470657046147555731774377480345098776252747817971858811642444775638963122889925463769616778864082229691381339129441843024604604663943454223191756719570668183260706123000952637351010468538539656883468057111541256545241404496715888018293245361065107448427209019761614991698387159361328866080665802330038948209589782476627169561434091073090556812786112868236937836601281574865468266834663332855405531045015222388001447065583942385038618868979021066711767885841733423660482230773542109186603642202024275883202794633757728202852591565990145714685960171757248529382722134819130429286061569608620)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3127715849704203704631809814051258017489782575653184943811574802863176,6277850110828645832167466715366538239840935815704979756148,6277850114117916709369285306512331933640334888129493652599,377182886458134060153290605522074959534712563228497041,1719479978969500899325878460648743530427027290489150531667521908162565707005351113,1719480887240142527232534520091967738237883395718349299648624964272009248718116046,3451274723111512369899849558359620889957991470837584444428662373536981,170156112542091316681658199807118726461,1862084285050087471287615640950,15497504150216197642629692290258295,381800650004999413386328610501767885564465791502711100822700610941,34536232504480978458006,2535567194687464722361937253795,362043144485952643598492501924589817415065565176049336049535342024,138256263751080854946814046342690133453,25622207792629313235778074016100340073089097293485804408827303933895955953,32468539656637070857716,1393942805241736250372565635508344234366459,20771663601974991489778396503758332,51428148018100816314535804702326432572421291793240672609261055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 46735368119448234296701192725184624336292864308097684203193193965111797974299828421867269596818222428622047793976338059014367672316631993264282055186298091914183180662209016748297427448635204368097406472446250067272363604276813653064178738155277945320377061014632191923142511273158794733596270674594293648846544068050591645053576670985999377115108607022141902229318692758323377169914866468803177559150981704850630362753907153300730564827592103285746137297487142041833345285723850707063658835999229055388502571808787116736881627230809708344777962052663680986205876891623897855198057427372005535762000696944430130006278488601054013484997247546934750118692530455520406704081811214424035327452186069518837912636217837042507070511318198458693722609547575345455674172570087495013471918516907288437059773121305174485204464726559810884804121020614141356923921552323156205921400810583978497625703102927180516896471043954501211160955126085755498885174658830632312001916850157259762543691869873469439803343483665509525655921768189806564664373492105729664001329708072405560782758798444574858830655055964125837401042131833342586392232670396701696238838286167513488314589886616970790596640502829012233204954714765655693539915526893916428386645970334315299920919859186893525437784276069457227091770723670880456252583653254449398348937687914207237260383741351483103812298303924431461608833620179606475111958680264130223527805203966532838051793482369622803974295641151975345671466093200700330478360068380995531002924049155537793891656218540671088343618767760784228702829051874312847580131741243972963743840555818711898614613251388754064232605351151810299322759652783288119109619818810721113319926901483519748865964330904769936297887123465279808808256561950019892673561096606713989233983833263638439650446037011735025517001323953580376631712337717881048930833680913465978305777990519547126133807024309098596327497791999344820692804244498358135725075417641868776112861364531424107573121176016160105031412421928130405325115296742487643082520050582620720313858882776976889780557766524327084308980862248162958647088196195183401950544137591672644598977356738697357849624072161977154165565979900687105152628280971598360451926357805821330329731377337770360271678026108438974713890021378566279051435756134332461157534018153270766243150056554518661545677533615960023792247411945439281038206693288907489646917490183247986663994062511637096971551604472740107915077109707895700756015566690659038343082288164851472494637767814038917102908393022126408503776365478865236341433297531784283802013986417171299265246232718065655188978761669026790395804636427078905291087224938086340423540244358789717601109103561273971572592274492308504168811158032105582832555595093186209723214588257284592108460570510642994945672547402835242418311099653153846712179816596856421423243488547284859519869837597909467704)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309520136421534974927132161,9813003087997151067978597464266529463962457793,15254035992299359008612283017778882,25621547265707641789474936199308267212887160855123515437438606047665641162,1393921536620168840063261458843944339658443,19481311094466365249229,381800648460228938397438284537351567095201605442755224763537741524,58588696765509108258546,691534197289090749130765407477906252158791,381800648460228938397438284537351567065487417574783205506955007863,2831094884972137650352948306634992703246329888578302693711374527183336222430254979,170160332214349146885807890975955638181,381800648582843551462783749945221844368978869104521195436317792205,381800648460228938397438436986511052743924466890972703425070290925,127329563090685860484388297654556991430035155121708840975286172900884083568296731466979327]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1348917950051509766563280035473912988072535873265541545408007412234498028911853737326318689488045536663745592038910646360431894111402577716141390664832278935268791579264304397211562309692668435779569786151141365713604359542403001023917227079511220814396903029949791069661895826129000343706410710941660570232600768111377374603174094211215286644947409114369955761370488464487249061139477486586805441013641963864087664818301711533796056386017006360954680795536432549032794132471797588970343921145868465228412612896130352076634592262750230066267760843491043152136123238129979380965914915028832451342789917977773175977040309773412810193680393201762664243447498223706285273552706581254002882304220538859089608689657069384147571484554900333648690402035001157160136489670120410849599786614780221188221418847264883805278714969647340369179762009644791717289826555778008775847834729911322928151043395924308986711872187148034075452250907547789416963842952682526757129020972807382169599708902746093770616071527556726403966533544250394288112686932705017549680957805938148157738090585743613575163087126845625629511724348214808601338327922618752187805051449830321286225531932059357710827718077492165491869990876900495712330711985255234671417151248885932135198182845419484626849893155859155755296557783807622884436470802605433989184278705454245735124975457765604127166954395256285831380678432014931898709059371445977883534067472429409828446083445456342745456982252252261029652098175352792941694758113933415096669070319068208736899671588578390872930508928227011420052232789604108108232530549757261436818570485032460164075195519965336247820561573667834433606998756452638146387525289398060218920200661424777007734461796976072869683762155672335238951983930643247922677838274976567726692985167277107167998401696584496900332724197298464637066024396105880006697128096431555447877838683938433666605998483996710483963622471435309266883472333136690722023659590068410305274845370149142722576736350389379298108054623324403945206170771173674018926228349274988965569851669984782962249348370267707683724822359522271177680928955937756987553441615259359319205738499913435284040949955983151521954294745954343849366737911212218530568520761996611508681279204669604315095129096382877171472299519226960819841837584565246575557764907040637975448368112793631534927858086141432941463083451606127368977970204286284612339138479824593703673002285488957091137385091520495060783738207504507433362929979893928100851672035314412769727039044515909933214656219946024343997274578871906064522683875148807584594393070926004283639348666092501436250115169511052960836160940411301985537185087649886811625861758084985833386146957184415538571993915591987514998747795144760900965308552919279896881565778203934123072607374471840794484763576250226252018391206649416485)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2476162995254988474420257282113,46606524470242790331718540592938423714048757028171775331457133,2416720115655601801582084773998,261155132878006552507340917,2535528505666423584736447846686,381782369539975492383053994718551186370597915383700945495036188996,17850659761526015082399942721690026,143571552982981391068117025963872377262,1862084279737208899713297308079,20771534832029731627527569276623281,170161468306633891232992272972762733019,209897015876690819297052466917049077567981296664370484548954731252959079225855]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 24520844462826747396436251710376211572260538626873464810032792361044035419908536419361974551993832899652090966624497886258027306378666580959497999890011236717076529851607490193240625871863426361217901502117839251172921550047515364918235049373028588170052821238519320548757311008887021887357640610083224524549206672854342469607216570056262577639649878867280732333163756934837285317653595691455337755928291106063252295999191048042649052491237602924068456085657374874737750910778552390824844332542146172264554832707101077552267030247967463340756248647838519543687465862832597213814393032412838089446136014008410088681696292531907213069023017666254337765948443887609235485781512483805567734904235646205799260083737766260512415242358199509592215794720587171202095113752505946697675173452322729984707509865440164232512744842776688683671369330039290142140176712103168954803208457179893384848189346757975108041542309306592847123563082290883319019748994079241450583176758129987403915750291376962647041319646125452750042768694843415343470677714385833559855803610442288199940979626582929169745134618856147594683330886432226147911603175719571150897917074861426100497618619249723069940820007731968796094702104180513586478348903625079554612674150223740450880036297758394335891414463851666152735781212332973300833483026279475628700562602265893276186409915345190400794685575080706094838381164352757691516749969863608192389778537300619255971210216742706160390677269771772923578919323101283651458100191232033186446060975220717900946676259015656171232066699964526486664868239251136521255026875590215333887341903428852921136426804051921685645155038955751035697499084912475168004154207926224807736719578797555630710291824178033242263907647399508926233451272421377409333623514286261849409098678243163134202089629947887085084791815263891902272530729111506336095532246414182586057749867656266140116453334965102799873478908732719513902704118919587208848036327509406272375563810492052744956462357245599753379708042859690403974080067182726120701590922386356780634368414352350305581704377913684262303314525186856582174672482123778974756440152959549904305360656153587745721095419175420379179297773778571031086656864077867124174740596837492355976309885223826445208574176250730117482327209435655448430704557906221813361321170642485340395582140136012788953813371432278945257824588098665661225542097215778092682507062869467507542199571240715306939689973485695662369641871937312193529440241990311467848650188250499342684387871579706839083409898847021601745416617517378724935537599764128948312764930709820200110310993914843473326976067870677328979251067962564596417481897395817684027014188547946951804741284172540592768234735172847757599782317887775747590144018198070456133906782271284250572895509574132115052916905900)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2139382853850444941243904973420,2030448966096610019133438319214,46604293156735289597540770839666892863877408144009876006689463,309521021829408666232445666,2783042754880701183365567273726,209897458370300402749741023028411075491580479552610350307898169446781092813570,3127552942744086618716969562490246288823690454610531939069344533109603,20771534851374907582130056791612282,11419310148911515955226479741719239709822770059,3127552942744086618720257941174240820389648745484143575863570381331423,251482546378110280455740384,25620913706959557580520435189860336532508314157059452998150766944229710829,3105457920850919298338467342149229865143098545704378860160441047078551957497601023]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 122280670405361721049028845608455369597520582626033456897615096519123346943417673974023649115156048749488801461708685299495334866754200967254443968068381160249858303189035354902404582974060713311909007049009095573078479120891784872865089544298840210378700228121884487384603868982030024028187699166415192035458203773947670915400985317429558807286607839207560706890573348189153759963862980923017954868550448376338532369934401009470230755535504781227014111209009000216798210964050413663313018385625794516912155091075191833047968475439435416356595066174109345452594561937524713619656518889462504101132031028462795365430591994282088020089894779191070651526821990748158677878711553721581196154450282216707787100816621910139473202612333547372236672273242707550170737363441410909143306837189370799301217276864764330387985478657736005338403803244860510636162276362499640306669720786883918208682233136838109486566188155102644043658500383114578801065684937105544973113988652011504845096176126426186591016750285164266655064108687410957471872484870048433127870790727413036409161280634236597159508260534002128164021494826415416622063834083852521356611985521933168440008569986226549201681800516915119652008683513497700126591812765224261736924929290645176194551405567852303685500966253769448664422613761134831134134727713701956266507757627131594366513261980884790116528658375789425206927868175190872802394159414320918299624942756630456762164969047948124275002788091134874772291596801319112561452017692749137077805884542211692155901733373684357484678883779327173077787392319750539438509822680606678706026948243110329231341941916090322425923167726903291208503746384361367791702141583610536165598210468233249222288237413070059088504435126068358800872168660921364019225963549500644885494891484617866230447239089654002378712428203318600696471916500445742138063247210885660578061012159569387570794708458278282169830025206290099983155623529903257592719096619309309939535367502676887446249933533403211843930045960765217873492528697524566495012679460284504959545363928163652319983840015096219779585794137598410316116945355652055476913823120600242819404734799797514197279074835193636070893048516773149295354267569414782384925684707680854657120663201049970569254326431233221545212456201553647714263399096189822371507812004307120727687541039422624783896321420690846515569326741042373830582362390996811097251348415532070634112658566941470677119931554699476684630101116829007206185921673475816172422383383163326141732587371097054001664389600398700040162029282647746093567347838294217018776502310322793048026139955800585210848191233973525951897731427295547587923055611612990641683007168651334701902981991695980377503316157360315783338591903453918930010726175330227251732928531871927091646671650448397629571684216818636851800002809389492)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [17525824338742845138919611322621036,5689270014562207340973862917843983612584951669690913447177,5688985661880154327645918331224315108938705860107172240717,309521022099644417903713615,170160981271278016495393566037111692629,17850659747015215159496151759510870,381780360475056409564106304857270096593987291508318813703635393888,46604047909552783835313445707375444653399495459036633074425193,5174252061457934270164362645931676437769248114,262354613243949748633329023,79292128867899163831238087406336515562725955984856,5665004575420869400143909119278494734394973657,2297882695190533084258471271919,3127715847695261418114046778211321289335030981836692451211074095996406,5174301065441840874765391054206717459083943422,5174322846839071112071213313998792569219833343]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 3141881371473131609265777284606087065460351521544427175327591565836702303901602009974768592918347964398618834873522126096296424056228780858931034063656621482166447300561555070904175194247476125421436401418753204039251523541262280833537343070265888961710258633406289824606940302854698392066352272506132167323735528935722092130821659853707307656472802639609308353811374105451204661525322416329469378641248685602566577298639564783236237781918982037156981738703995382867248014741131653459931555220266979611664731947905887928367781952747706962256427504508974805729284406071620246378639855390861755177310339698589743717362049574071460015155915980629097118096856806454947766790280120227309713263321055273495819085935605136567163003983498433677227393283388802864998170844400352111818169499299104981309099004000949399480299466189922959338804656149337552504566656051269246494473062298897465124526027544006217910518895372411318748529806183542018481550947628138619204018064620595202810736942632538847249742281409687242254087314697049601465030586757316895864530264101405827109943433037102047101436947889997268523157002133291362029925308501056538815794630785850584431940871232373268951008537893591152057978562643029964280040564872571602124859227983666228906930888342920062071342616495298475720865530600021802746513249669509243288143714815214521944791200979706523342848895408853270256031673413906681683360190173109066274982866881410295120629413400422877107156116325831710126496849870844017585361844931061543593076113690616084832236289745137312363547413753018581242514424978610092690075170584829672809260692242607256439001706616275930254495782876956528490483658132601988900141793699802720506287094042708595384433773721297622575879496922408105720086774691701662331002500999248220642806539935129366005313895970366911978354634077425226585839683867242214317462582210287906884339658023203968939617513091692509930511912551140322569000348599254076834706563810902551005453662599252912191596872744860223671816303177259335924304278130389190358075291958891475016211157801484443503530518981654637187900102666635135751728550297830471859247091600809238718020448897997802389586355863444246173587964570425305631594558298184547036083718963432307612550235747115759945238241099441871966804410447880756198778933074667471934068263987430923086722689865678729681893093172833165374909824887475276009983917246733914999713710378193852199271675371882770935999068435408385869361536064167709640455364344903375046732579267224862909926792916618076178153838808874728055261249724194612873419236312683664556488232382680172204175412507168725828924378787152351093657339192974412063319160054798328338415543336760341171216551974457272782382656764001444708112956127380852559064133796743652074664009416576867498330260725878009693397744172975921688859039038761995645)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5688970692084080058021660852951100456446731870971116314219,34536322565478410051402,46604047909552783121667815965432614028070641663624056144322520,231611126020033454364901142918762707551645267729013822054672133450216635817983]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1489469971460475691530436874389464514154392698283816559194582047165796335494071782153599869222881779224270533086482289362655354745110138959993924915394661217309341224245239899184870341828537009847967979649739216194537127940757297633952846497102753038152784104791507871690304840735588016129908921536924898071017644182954977620694445505341356487969345318612006632103455530362367878283404346974072757547248442350985743778533266421672074294511244953485220796738825292599923095248564359621567858947713176096071647531094005434734327904492343854822295442903950883868408068503574086488704575976824189920673791031586080416215579003089411196026448843984965159210709003198742529334499058827718183319800466228135296551080236676329785060871540859046255966588428287804243386732919904706486291822646471882130276746753674462962156036582241685414580576379953558380168076662618064369962704400360652597745456891795405760600500885375142638377644299745382375744424033416292538448473288576296339191714532454929763884763428091490872082992106251265293956451293425896776489188349838236037396269170930346367667094659644299258247925026136171633616917032591823953384556374691804618807572254914182720798470163783195688869821466209068313917984178780150445924878034814467873973121096769146118957930508956082179682520113305659723115156835174720857451734215823712377903242112903068313754793273913322325611216704681266173004695866615261324363342700710110122270732488940915710429677075395986494417946479902709056169266828690008397683233763209364022945369463825583172471231518926974697379138248272719290426195238125574467531453085379691232731310531063550720422594347862454007930293739641425625457617562301748117643501642107099743975765704572630970794973825931708493004719536959287003566618233114277850435138625823163369260501643954981966711925909690840485108585017026839513415268629898110170315543842552181924390820016906384890783613745458683425133044659678222568858378090348860928009735161221775549527413832148297965982214926921759379138376505872615331718474270333908158101444583898389948718020922938703744943620028473835679503199744007540612938547549547926938466820001837311451399257565469099692532249208266473507250684258990829890366576748736607261863388597530498935195310890973789170985895390955015822140294045288874337457149671582392097883775169637788180670323269112749855348540214479387153799748191673871337436544781232031578023849722659184124625996210915026852225903847025129109218131370609958054861789379510056060146269475299140919103337740402557003755428119134434619524779656287863767606229285625665152953692231533768258358859249228862773825881471926657896342473201208662618824250055133401427609793130500619637898726208016554279939811607252274747090532069030349519402394296230763021782323909315277531616273190100848775896794835547521)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [694454430186044918323573708019146532238582394770612269,1747775317240073450997332621598355612426304,309521022117447692461957186,957874756465781101858724820616612526772784206997020742,85080896155065975563353879781588361288,3783299521305050712449117708361,231611126074025769183079166396450279760191777646824146424717020316932925481043,5709649634589292663162301654604304740514422868,25621008081584643261592032214928407550043237210445932854712581253306441820,85080896363042316620249683705732292702,694454430542878641504133067350150010215431462678093931,28041825482103433355374,2535603468218554270909085999215,2535603468216824822681478062192,209897126291145811589662452300496513231705368378058554557051475136168694571141,16815458861066192632015828911533701126926524555,3763491271455481086040912355468,309521021829217316310245517,6866346351972768839476850896023021729844276401777173749996,46606524718679435468852625153432009745047475727880358395175184,3127559525766921912395937463230188347413096783806301518659343431950706,93546720629981966760006938847089824081539987693947,3127552942744258270195283210744238488407158642610336968075837360759278,390832426537440217868839064233242205247321066881145814759163042909089696244223]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 59288324591358030525957399862093598009071546870204761229634965370320727828775563444228098657336825304260586606177797668789544897674540108088641469691886484839198266963327896877095416887993396031242803748751484896928910009811345738423875022598327045408168288073475893362716874521549727317607245372887100702834137346671644890237751539280711000974031292008196510527955407745872117044133318047243045627123200742917813891544318253877173511639437700528521236112137840601209328730525793441186872970247347296259944300986253141730191178795669602346659043181915025311259785037863083739581352563042056096662727021469157721084456655476499781713799975479835234852933910791531133104270813114995651897687201748002431052767787834936916171846372680079020611521076421745263770429466334503960685235314634272815832183603716376568468894228483944946474977274818043763133024837329724524432067707362914097802399610522872263552859409311357783464320004542281580880471448295170089550971296505030383533173393609592205674709053407249778792687656164135480439189381564153695633299655005963348534967164589638845351487791913960374624789720503532741323554739150149045099161855657147343036302583186274199664276602072973911753236011155734942797751032089279628597161163745120024502975015355158146747055171877015652738205005709621936298936010855595381585320850850408021636074234345796701512319879094217556350927499320664069790018560312540713334403457000959777234208352292528178242727490403417871105881697792207390755241376818953409155518121757042092410725048613037494402403834117561152454932779450940446655067671488917127404139062805976889993038653569423090929681128454043646306109195600495028040028956581480458645288646715599329436117250253569007551396803452784281321284240126722987493480383506004749748683954500724794196304506301258062686447231759778371184949807135709517014582089037352371266575621380997851105402318549796515979392723572386452672466372128419554250100209581353579484241519242508099498797447144858786894278386873893849951462973620376061448816122924891882941023752582917836193546338860686052883099905518375586510423046835249017795764160763398855465716794360803745321922248729970114436780835323606757100601473416546640860385145887240144417655887775521429250589009260268166644794063676749479027779925927163006557311798966121506917430705035542975905573601029013854362480444147020944665124325461657023031337740924657548882424465320826643508205315966863817717664300913361212671067557494800121241125819900166625259356419087864316959248412407412340358788345940870593342406469128967187739466990840389394938470334516615928938531920080167630845611329183964182388201464055929304725794229222324684220578059338313045841090832770847395851652857315120197104427416002804807627304411273264108845253232779289594011190673775733411179941031015092201092992105242383288786574750310448)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [46604170542122224252075357651909669052089533282249827653444204,3127562817579505576937515617452756850867213983573195982788952513241739,27586226269962689858550582198559509,3387157494051966750932156605261,46604047909552784370531325154630450015732520906807933644759887,11419342834629717435670828586998769538481218417,625338336050680132858557251664379311300111506225641901719875412949,3127561170267044876225494833083805692228174689463673228853911388349412,3127561172074948276685023908789468677465397646742364483124600114701299,280489386702669588814521332,159158978855165522663126992707038254163747074043990019133286894032741314544016831514436606,2040318633536248532582902817791]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 25232890956660257759891152082722933448992662250424526873021215957509079460486653919383026286487096303209108617119685159372584804747805100336579214600228427208789990488099641408649117526608381371149999824412547983009509629246662347122636561806243767213979841783421764873391977855787575641849230104929974017920155986044141795076018986282597327310702644993505008973699010009198352778016137836609034871805171953341460270707143269578003286302256739906983746586826600498086614952555685796618131218380258715953481868916045443122917547624756468396278692426689117765999381181519530844081827667395334207179930680437174085336952180480756768364279939701068587778497221785791703984403517813592910757528376622084986284370812325985443056426693606991101391590133846409390220519477418620398641366469910252330175732382795276357355230919231884381255661825258807227209505202368858073758547904614184894154494921784603623738110028261064269477933271344814432916619467252888921222817171146579544377680776044860819610105738977109497846124211893932045456197703376564152300041454864812088465835913220772313567787597603930672440285816893189411741175905146514221449938674307814655059095622971624727487164906265364857026092868159165932690680491215857873783287081113943367851310519458831969328242421035565372111778886934726527171587519744292423535517282118435781385916342992844880683951655615824888459466595097698801179753841840169735129097368118087034131437075364634729776628252448643400699837083291104683020671460578135039903764316944180449976990819638936630693314155564690457334992777401236457333026015606153996030864241934517705219562838354425773852012528545230911677689495015034434053080053051324388124549666800920604645617442844435184332630735235691796483997068003302116774476779449715289656828739630514623076539049087524334081852123674142079166824958299422136926546378571309614474566307344285127817175394227513964442621824086565107835927950566879494835692501399698787154061683991773487819978178648511830032073397135766493597522960265284092944806742029993505573551059117114179523755727283504124664869108863402249567752590820000350753121814565309479289554124027175611923402472802043293742781402099334356625281076846637688524497934630127540598559561112899796606719431820808242808917619466126966730346858701012387904148136380863543370829058187729720046203435874633588569659258358994741801721980955144357318308759629173430684596891957924938290728487731957232437367183726942545116092348001600642011795764520882623715058214498095076229713404171712672794984639653321268393038844922070859514547988849987885115010021810910522958652736655530277444806563894095347464769200558707590772900828305482628474573299916339419504569593353282867276462191573212961863085799914655159747292881588272159609663462152678819533550056624211090872028)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5688970692084079970904721974099171018289111289362077115402,5688970692084079970904722217557414531234260564782447256587,5688997634501567342402624012421549476909157794139548869644,5688970692084079970904721974138788726471366350817852843021,694454430186044918322924601583560553680806038605325326,694454430542878641504133067350150010215431462678094863,84772269309819936318716386865389231924993304486928,5689009610411849679348233489542225569670955941150364984337,2972677039846908946,46604366728495699940905586746639635014588695307022947070698515,31879288692395890238485,46606598296419578333962097111232421365572958429221779841410070,28927161102461859161111,27156814112127991047192,34241048394583016268826,34241048387993196061723,381795024275153746546890774601639512784153796115899813356856861724,381795024054441462490343452900435386894222586591057429810928608285,46606598077919237546442787228108724135157781858581240936326174,381792615069719510198368440468445828653992653125060777819911939103,36012007788691680158752,37783183533699854132257,37782895303323702420514,295006827147074182463677475,625338336124266861237607288382756948709235660916773499137130161190,625338336124266861237696513147604080122895586873906099987581166631,302267466641313578116736040,2436561009452933325462547227689,265991426614281858456249386,261150114426746624975332395,261158970269229623964296236,253896560373899528607065133,227304325025471571130573870,413471373767621662277952559,625338336099746932584109900356252895166189068555278054370715296816,309521315283707463119889457,222465965307826231103480882,694454430542878641504133067350150010215431462678094899,694454430542878641504133067350150010215431462678094900,5122771649529994145221430333911308197319204184328169505115874164925493,694454430186044918322924601583560553680806038605325366,2436527156283483226676721902647,3109852877228238113106425734200,3127715856533690392732519734071570549090459999570037258988901175321662,10385831797357913579243797868078143,3367459261470054914369285416000,9817835173803248191738478056170562,28558890586300848794992708804338755,27748544975167638985794910595900484,17525824365341722594201208133280840,20771386279225018552927245278471243,209886966799192055136050318276396145078194689914899027819752784382700602975308,213351235726747031175855210111131640909,85080409565396324542186070927821399118,84415389731118311823644582324145382479,148219307371725046228104183661603021904,696981373615767781712782153834683137942609,209897458801796132730479888879213996969701876990931485428994633891009729586258,166828499292906827820281540474875929683,85080734083962077540762162490191438932,10348721910943886005003358411576822454379111517,1719465498884795982818265339634717844559894963079605764317705560093555472776750174,381782369417342922943172548690034036343694679701048027819134084193,3289495288215884047847960438191928780029819017531488892601106558280814,5122771648927171672324006805346638008513009375553683650535325019071600,34536322565486464951410,111947932787,5689234093774474383866177081039527374640661908943874221173,303472260372298475667940471,222456519457936985014428793,222464193483615634893595771,286547592640418585009415293,30831134517649564064289799118152833,3127717511078966147842548220242843370798586064683366957967184224511107,5122771648927171672324006805346638008513009375553683650535325019071621,10142353727461674522191672728609927,85080409565408418080531313656492647561,23070912542586572272509570570463523930310760428786977541702594589197085791358227506314,209887298204351272835943787618406063688169206982670894890440356237251608765579,25620846288991535785609478334162694765308057282631977181221818798191338636,1203382021391119100291639982768276772775058,1393950781988994043498104909364571794859156,34805872744225563285568462200431787,10304424831359697510227923646309591,295005056259649692946293977,27666464563740175296339029747754202,1053679842546887887496870159776635170196754702405657825,28558900509164714133658722028545353,1339513579948089040129841248959328083928399,2416681417779997295628741403991,5688970692084079970901398336172528055753343229833507169624,155538499742175933069696183466681722202,223678138060719571755394395,9946829341247988720058309941968798556655379807,35130401237668093864627041675011424,84416120086069619604328332739973506403,277154422952952317414041030264829404517,4129922732009881355041239885158,84416120086069619604310258960319702375,696982702843496172789981111226475985134954,85080896402647935396644543494500574572,525619979150702,20771663611648759716404789316117871,34536322565475725698417,84416120135610190175966308761322055026,234619127048220928224491502469831615862,302259497341694917129954679,295010369642523277441131897,2535569610030743232707168855418,15255103678543313638742456420062008920461075835,1916614522122050365728239021614737618953596,421295772487630038086291160083141905193770999052145276152151729536,93547256457698592356981539955834224057236826645892,83086567571731045304679659947925955973,2198811229291168968606778942854,295005056475738919154771336,84416120135610191504258042232677885321,36012007784290412422539,295010368435477202705606046,3127656610535803863552424561897589095899316618965652185461330201208251,46606524455272994257448916334811044063810286496428273879672252,19797771156016109693227671639188926,209886966866596858317598881379728601437239573706018167363420851477803505739203,209893482640882001374511498037429895318172194749902765706162102041535981217250,2297877871588480788506247718372,730410663794313753393846797327318275078567845434254821,261158969836807070031832551,2297877869817215028660267410920,1208826540965893476169986700489417403688426,5983509189833776339870965571338703409066137053616717719039]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 50680866807219127621963072130062533907344612802814140608104304399109282630142754812668410405191618702947232946724466654772710283750954131217987373004150091328143105503644569914117590789107027197883551772910105330261715840431392971215181402903404631643058655728791326372179786719045469565997723673821023046723035257294976877918740346545225915641906285329973242773308125213964430861163907101421921064073772426537081674350623408157985800841023419836930177234031441044029253538911437295614654320121645647596473050561646756098088245189877275308498591537818076334153641857920074358648498678729573547575096530126746846659437521214433194429876508046512807133749400974801487323665967887686822527687556410946314451008111536028202826225304841062199593630405904335883523582258425980626836318615431423659036317428884174094644072814027882948539215985788133006568311744919285091362251845401470892289783223931235208178874334179058539551115289501772784095947581709170014743562725217009939093744539787690274842862009044820769161026986981889693076544411032166382967217326187144699958308322106334797226907727751975447345775650516805068921705433283763313056199650161992100178254618164806637471519644629937992584876525827799482591930178282624348994743486604171934887626710267648109923087373859633032896944217053051795892919556160616729855709738640095494665563296255472419102553935039590426995073540429544405897018886713342300176323032424616734795518969833534297657188754646062454278532052316284250698470012115894675560169088546140649129143314712681887749794635626146188749150420600292457147777199469043527611228799622272084649384522228632947430308224162270500398971652826993267170554862954997184445083346491262321680910323895438032535152815316810002274283189439190216705427861892682143154170174736187082670642027361483273911127605653494707631985747697433645923006798974548552700930035284742281678073807535772953697240332041213222952911653529496659047828375301560375667919424470236404435702671872350736767194838780098249829183221897364414338737429284721429763242394252147258676812889005043047372663945959238975642982369481061718213064777085802759726526376331436867360429830439880928285343292867483491964496409028370818795298168817516532331794420787627223609201966619015821773662783237212073351574081061598710484085213999229142792006618564177610631280133812994579384822606153803666331591824105356701266485384230746570309520413438719405898339212284450628381084886487651887336731190137087876143405241455609478154975728739408092485106879979846309447837646659526600008208426563266283486040996404115846117304240605260641572603405048051065703378970460087060905225575841168561314618870606954513348112374106963718826413884039535531658286381849844074344120596131602803640757530081634609833479650678261334570201553447306293621604455141956529626883830664697753870531952312076698953961803989011927818492615992078238614649650720396464415629247398599378159883400317297332055006621163414864920803925603641600993733969068309070029458768751265594440389310776780919765717602658999651838304305214615971755033553380970889903747026923812473521304460522695295118497665533231378807024829070338825839642602577123092495280441866351964255304291272058711242486578067736282912788004253535464478854453473241309485874705584248721036268873574030220292627675094211082414909736)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2436534405707068896059181262424,295012731402225464567686746,19797771156017879625717491373467239,2416724952244666249195367851632,2198845085706867772596064839301,253896265442083553451730607,5345955096275116910142360772721727248643017370496037578431,148219307381624932238080345750983698193,2198847497065253061516075755354,381800648460228938397438436986510403637488880912414949059674433374,25475914766627096899830317935683423,22728766788543378646944,46605715312597213142401327385058981915213827776160896993650637,51628573666461408815874264273750972075824200133980376495744974,12008543421196725100011542805440470,178940502578043981342205911,2198811232538048215144958814168,1802643815333760995982570383322,2416686261009979848927722760155,3127559524762315903543330613250712532574359733764897835739528888248287,18823541949264540235793133170354149,1719396746890032147098717932862057761415913268741641105442206505973928035839567870,294996200885657632695412735]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 59929022574793638321013950768553057787180474929227054861186523034905756570854613769724141839136240092523356167920036456426739745280753762383540376968117554274999961355320193528655916416181839410131922057307167194949979012519664241749252273245291603480904098670665722221892544174585338763837960790304513577259884020909431871719007590911086671359523637712608078611723558427354119552976760723057961401544749128667146156026177657244656639604597732582663387634768247379515964147309893993839891174201173953572248443991745291353576824644592213628632359318579173480009319431552499895021379676213332490305177310711903871594247883957729263265431967464783750558944873608430131243520624072248888451372315332045887140138872501616965201151850863508419084539955525486191095141941194987959786852257356975672035909518884276211574279814115822155123723700473813110480145481436770466053314305553858487189543012130383196757457105603507250972782349398356887590802572577584097743210989897079927394410871117538168519834484163940696055673905303087517071505906598444606796960558944442272961284936556743434554656259220626216436196218261948900906018296392372713926814242615153976235479784311442374851867294442156734108903077666765734452569496040508515828898781634327307519614481583485959453340251509683999056732169923903642588532154023976988581318240276517115513431134917863950398881430514729412085003103120952185438184996651475960925310714395511230209034900592127908204357102414895404279391778922813451169730502082561314958311620781564940555011785202403476021418004919236836341887861061586672043609935945177223664413320463177522177121876093777008951139566326408513435669354266681818722302138515965198365764332866539849176461906366005108097354901997824919277410436835354996867959610688507606830748628235169006593972850135422103116677245644332061362712280651375941286430619878768045676389833025441371006348084206761064672396191671165493783663303241446148683224574203528237256235298467843803317645611202383365912146238016047643226651206845337590678551962505877354073286293207693168352156989419035263940142659587555786203048505747365740593060978212870276002631171780346959198483378863073524681798982476647798023621521368217438547144237716844631593547547378336344237832130752126252413110556787605414127777374533187363953097373092978422199337090485121414279198894640765385083038161950838758043524952781809734611030038065204152745098111243887866053744380229689685772725805950306482098125890517477489860902455805805831850770375311369306164360198991381290904616578440766676212839051417900124774926971190934234183959940028684148374045807666773856899684635993230277085747606446358782771123945992278665610037074954643755270814051153640702216527041831963890788748055612976996939026970369452113636021938168800147771954054664789364403685887830098723757576281790106310861783457628893013148733946806777680048898510388948284967090589803007762188)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [17039175239502735727575826860632112,3289495273752853111359305723765779241500024707185967922423518902806640,1214254436833060366877486708486755272648896,4463129911874487832894739084621588969969063030464640477382,209887298231316156016766391031199543682736509707822987520577829457945264842951,230931693194456982004689210,46604170542122224252075357652153087679103960064008549501954403,381782369539975492383054147167710022912885190853360669791172880741,1719481791755034257017171622620577737228733482587236920207998470819900606938278253,381782168672719960009269704422448480267559875577986446942068468175,25620967635082624306347519699629196598419567284842009278581137241205565904,381782168672719960009269579198537453362205321056130912051366652399,1808419152607278166034785422655594794580106416017365547045874364412017195625146874,46606500174813212653495491520892533142542424740001226613877247]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 863738304952984699422993402735809956753661304285907229144144963927272074456283951902627417100562208020802482071051245903151289125141236439400148809580315649656746304228360299507095231927544052129895239539059307092024090620587045195504823892321521852850795337846565156161968006074574779383908985841335777665602796431046238739595301849043159469529491142850213890551355932590572473471332995631145849909353202079590970306355941681531085982846327002928824861019976387554642606581611089412747473241506762343306870196330741363196943551565208381727054888298565432778321163264722998309659625418391551337946615472375223727324301814221041989516860111130859195699542982957750647377690328171665585050024777111768579150233390871246716634223812349944691128583882510677806010279084328837661141693935198515535300987171011341449225951959394020351589867938986363715096490825309745280929230770769373212431609584447937539578227537921768517430780579095121159423592453723398222669943963653013645487722263142348479187301225002437332228047467131993362294533371004734069930984239175732948759205378042987091252963418269078083526245732942931779586108239270734783652049631676750324412681670716145279922759670490947749211237056107628801776096737337337926326240041130057141431534066681454692692202957477878137984414657596352949746301428287021014383152528724282720094065310471026439661451814728140772132209873468958253286002053158633386235071598182283583139886521659150745026646368070160299901809691495884630397845575033888331213883262391100922632102100992800617288780697481663479407500722483446400753636031074671301757898693343245856350064779043989498433703767931061806879677728830611239388941293870244407739256240755792001022337460183184994407227535332303365392267064194206670226667233108664110452688438360992062132274563478472596003122420172746828511025575150061020296408381298859655906752106192730118331901217001289630843987013148314089039913101111306737421047244387070050321509562344647268680652970314926194336564728233851167692018752436490577120914153836885648072142353250352722563939214974310242014861180564224454990741085783287867409850569611604858943542643423641492991475787563582953211295605883159982067044682962366290374139456447261835514020607562876025422504271251346586559503999243218322239984722541617734097387028027541871750388925571219023680152927504323482800454847815313579270056177303925212634848122000970179634687508637583705028482283521207260517292368515645556928030159124377064536633415215922814024875273806623043862675681000402625056262631908304549770476011841254520770154235073681449233946332645750205937708583969343334827112938672183543630607128935182627136034132949633114117790719846356284239885900328930587276475741361526678951708517959143510441764115879813420183796431919429067045411595124654743855344474843250)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2198842661361938574202359802511,5688985661880154327645917682117879522960148105741776382680,3387273555357868333020803197668,5709682301695705549059457107399422056659053380,5122771648927318800875395990399996313445674235535670726774591748238243,220754291103235608835868462307326611541999553174121373006716196795122591394756,46604047909552784370558555719920036982977681806786714652830681,1897358344355736605736880218604870400670853693300180125741633746002200580717997055]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 67331779613804159193098451978915576869870968830904914794646553456219333304831706493078788789822251723475800915554053555634096735587361959955387708693157503691127038144822092967573498003506316095107154203720733045451676928457528079453054323298676963214900738597798226249162014394258231969689221550210092247573140912435942243007886479923786492083439197895885754617192322006866310227399648160745797952288835070027140233810470657774982765401002243586429457067349735145167858768917456508589974690943672465139098965996342164850135030380179218502052832105953051241572153502279232581847807108582496123820112318625112331939983017552761380741484301162497196871320656390448153093558929678210075475668785864425743783666731569035270181074027257272340850037576172175949123099740115228564632674329922684594283129448712891569527806501152230718744042052729327461807365894186217173360651792623559547440928342620197153936220717540631468600285984372145749579280428893626476694642253893919145401219970062396303039698604877200427515760638623984259300192718331622479918770235005180222962623228761233227374937496957408352690327686861656483529550747928448341664530771650219169636323822766392717629766016547931308059966106128636627199017150914490578992139134603840040341527012887200656992457118007649660912497919226790151734637652788730168345935301886354935611583249801759482821457210654477638164909765571858965404503871082081212295768328063573490291703724389789174605208627781670926120687823210252538286572924072601007076664816489616375808982516877426269122409417270922989213629230219444569811734115958757617113605614705477106937331842474470287012084822982432434067580281167057683277311005289014586416408141514196332147965536081667642424390075743519173322741688078455023886216885442437580977765689194336451254029626882312985858203322349005029757125157063141600021772549184997968508862673075800466461356095676056691588416432536583373765770224416026223998405975936744973237527347263718448373369300334976155318129374329065298302597658030605684110192708929362043207328517023375478091946813605815939588940648778143727329908444109987352506332300879642654056586375540650532142483277998337757975941729492234815754093512972081419370116616277350232473500807445582586882888890038070163908209910728027240424154030803377014907680696770136345126581027062095681068416406108834978300375900131993621563453927216150099181028250408137937217387380953054106024441030052522980790760149866423912510414879422700507307420889164275262759082599593621731703918340444763234086094592633547460878102993432480883146974878586173204137002302121253969918786402483992069935771721321047165324118888698020754646542922397980182032089545423926236207542546828623680811144779550936188924221790921885969305325102924863338368585747346294994027010158477961468634287454675342826075106078774620309708454554156)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5688970692084080123355874652664849855436098743505217055961,3127658256843830206887961497831274040801167653806540947277714163166477,37548627671253678665728276172810231680909876067411014406955201535555333403,3127717513690240469761945425723006495542477852999712362846182693072191,19797771187438735099141446534196545,3451274723111316177544447712736968300828003741725999888228540312120677,261155133310233358740516207,19481275078863485693296,25620994601611309686272136708431818628863211762512037746228048937540316544,28383108539173065167156463652154148497667079573695248792150921888898936199,546561153503883127828298719780576252055934526531424828535837349024935599204786115746686400485820035689869,3289495273752853111355651077620857995560737881845699420703240718052812,3289495287412341450962707663420788060544605027791528558165655374196176,26947545394479892223999984512368701738195497812310963818926741701167345131,70273573929523321108990006701643268208062742758897564065417274677408770044175116264021101098113101311]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2782562128933731377620966568682443328258395021264185722450584611114552682975967312553002094954546993608825325380894409268632173045780849851013741159712767553685950780516695702042287500070395049614467085271179932932226988853119154843799490049659307321377570700164990086465815194961869643055922601220452348372252818603533590736707711414202879800002418731809306087452432257710814957889722029041978439155540374489439921109253635927772436296503362330924170505323866033545671566578776184718411699647329360324749701761023455639003222146351476708737670412837739222468446095978871272607941894403005558952883573579223853570917970153311272893865264728738843550572413801601557203187020074840464685867227516992355643068616068825787372323523128119514148813158462972854225981321808918668207122908603188946236604476098593289091522971824374209291838174942374732712282626733456817927157221146904113363952583666998918546373534590444251379149696085426063187698566019827736554639667446611896699239991017945861968254047812121624160258796613549872644601748685684354466329582962481992710824674202563953306988168419083153135340309944099007177226417194529467967351549616529897162127738217710392162543965190320991126121912531013776285520580649549622164742489845188258924980843776185783967749138582276917018788559287577030519487331929255003389434636936609137291415163933736161672860772276525677957517955483211895280886427467868788462654033476177505497977187061130216546829276331058068005277528803449584593195977720325834613445564096016959218011640923733456686729244942988089345750995002080807192432835921587395918029456590194382562924245459321053865079973595134200393558808604876408417882177697520462891013561073092724349560943877635175259886438944873156126004256954235368297222994273443388420690785271585322124728037254245892796340756515900979125096118488166355711261890690754712361352881754897093772918649488858954996839686006507878346691177670871141487387685459713787261579162586357587608274066093881456492921799161945539502513753836199795168137174339327623746444161894167929348801876715293673878753407868400164057039295618295253916866748751335604336985413855186984431640364517202122915499545031733123049354917458409542203919181389768835136518170768884970572173572417217868213483487502841317721271787872499545969796514072640248303409576542099165926738570798992528626773610019810058484409040838885973894742933608223106881950410388204537497274635430184641277356686438266717695545167618642687599753789828593894332898521955292735523465043322318541995186353612866385757282367789618826735894453789135929546654791029848586027990029525888668215970453438079706844846488148109916976212059075368830887750112710977674397924978518443674501776050720773858580644085617326984177175189115686012064231118652989729376830122783217131717707693320190600493948334004375268660026434116690990577031419894001431272808816)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [46604047909552783969117911581079233468089592017160621139619425,84772269309819937616909447369644994423288389627490,280502668394431463689973348,114741616453826454426903715431179524102084602818151,295012140457883555179294325,209887298204341397598961942871567165437073876178297867229445432362182111587972,25620967626852891881838935543527410019466892190115423786416891824710283011,19797810741079603956452205192441752,14814569699968295040311119721928074728919429643485136291304499647946391325121440051132,696975389574500567317724646947443633352639,573443013793861705289553679435080749007560687324630052783649041793491774243408548486113994837616239243238,121360954982133940148488474548510158180272751242474537857708379199975595216200345607139327]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 65640245740146252632665780598717937074058579217577973835668716251218142715560861059580081495360401323216776245727877365668460928779267067550646011082655414833156816543997767025033581551426765147533518619053476638378575481889088984296758040911148002034402727331089682249846739511746808336288491635499974265910311478674828698177507880281843070724019040577607617955550429497409074374069000973202414459119818147508531607626597721262951506628112516512150403090377698564071172189385677216344601876729558116605212746968138780676592181983203775704227453836570043978108665332864261835594924086882700538947339817527348480684704550350280894689260342460084399304952798876363360075097554958377065355630053425111518680433803087809943500909564457666169291128806235472968420461420797170988777644287649258268856305605390902535039653572452224252308567993164316997052336189623744335932197822004273969175879309643227836385780771871207983206922553627283463680684194109014745163010796345751953501361405371840252346908911864778604868033589153277488163153273173455900952124521537491440443321100831075461877560795709441519899207824811816910158717371768745759426747111701750426626555412598246744632791543181942898427311983515383685403393039187897707226606136461875255632881387061106077969337811952324193053626240431690992933486450792128453213576545960950720812049856832746389366022017890229830282685132863732345949295445485388889626619616076667670830835834827051936098589273154628263636455271037599669770502516229700273298584046830106087354023232785975566718023376717021186762578341593374468705744067747000733136717090893792611332517943406658851990640718542586976065056212203260052315126528042596297635046130781711573610941460810249348247453971561560226248182604574428538297212204928040885356638255928659585376536131246818785287593391613222506637271051161142824703127910667177976013400587993896400869406717125962252096030227494344104973595078891165651202361370528764877305747359278739210904276882921326803948577723269585096433975050530335767409083957529188010312567966626611161246745926629485104401249156770207882341444152920350141824156338134464239259883871107748689888434193977235690658120759602288136597433588297317482199406015082732675454044728710227585122052400066365834125645855547213454544142664125224519652875529531875355069349266937063820300495258272009637374644410859776469206447374548882798511209558830005722795174771840735151420927726431377254523296583156137921452240589045095156901962930422083217709833465061463812733961872563479540829548865599625973630173429141689329751817922418025870775001892621308183626986143487144111028759399627838272856424665752743715274262125475949257318980944352743870948023280934550842397705941115171033052035492699582788659287911452058869974637883834580125060046215215667012726843123491238608279129625129117609937)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [61872803674663209688336441953795480990589602067302077310627851,3127544713011662110136468062247090209415272645554814281340949115629751,34875197184984177292717237911355473057671044813437453247359268502300556102483709903275695697161163392456111616220,1719394937638651300590725882075685238545665790816214874029981052315676214806638898,1393960087801413921185279660305341567791426,1709663027287422631483229213035055180018004,153686966045465748169138714293595869534289887385196905384178484047931831123642300953457021,3127559524762315903534195915741622742673239838045176196336278544249307,2535567187750840335532506903009,692151125500530426006144771326443939204333060238761755812715461935308304134834888041215792033747257717247]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 25790155745144841079939707218924323351653296092452094315688924171052109578948051680626556968755711914948192313883268558628926941282996165842048057566946196233835347264586423125094683765549857305057564926511201751116581795354464274703214851363002209142066384513099482849803401839224483935392993905225097041455994775109127432129173187785450115966202552890902163292155365038514879306518719275481461098571460890206970164675071573931181074460649819827043945331466629117927342555426515143150019616630267569715514013659892233173009395728101189910907454258928398685273316738203638049504159792739622324950450199517405583762528511907519510818780100185895103232551200436592513927811014849903450203790349173240086370747749340678573107877864316611506782862004873430723612707312087114755998811737933188396855356570828930646701581762701757487704670026674659506735412199512208416251485058897536427204869426668909443163615805055469898777104700137751346089913942233322507817753237309309371753196030519601810852605095384156745174028091953098263667588188009499282644802472219104329284217246117058065599079585565974131434105026768132356269558650221131404174898694544603559977561705824729493646971514432725977176828962337072029591370365409119150493464770629800641198775439954088793409740154219326333637904648528582097700685183745724766226359758164539037277124174190779835568789123601745230521142675750935021850488436547260330398428702463472400836718063443630666590870989496763786893957562600612036477662352655490011469261942720982043985611439610994691622914403009056698156815233443844570257655319341874140864277406375823603761120819663667174202487564793436220272732984776238272714646353717582868783233714880511891435294712513266823710905199665695954753841745010625622804875597444906053988402904855756539562619166891316750038585966670113815670049255728797596538253284357772405066879458647166264207990223561077660546891271401516143156444522298491997777548179969875532916892304160932018139084506128988789209393797209999219252285116817474323900907956171256465373985376281916585289951290633717790974444729171781337188379880978924309439183746381629849759934297411997877822453932127523882355658163067988801953508676266249876795770451474382881008727040467054280029961853999388245909729759217177353657738014037490711092349252457155420269639680301853466935211420140610890807729021370213584612345291288261457304560953202631247378214712958577187908008653437625631768011296894784552997422574393160518541812362429751791218062917888931751945075472841485452228294523404213628033687303661421166130787124569106002757195922187034900912011004393230048698111072988711668976787257474048290803925644639239196997607057596622530356662259242642312001505091002785340036732053786406974135106965943007402945940324904142774032757739803273352541508627419099381979180984880756042217865)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [3050424501787622185336264356365,17850105166806708746323925549347363,3050435389646270299072333771336,46604047909552783121624255169925349832731535366805071476486729,3127715862157973547638984449457903437301960473764564696364471420383821,279811905220483191107787495941193790239,381781365081065261073938026521649285250918957725559543914427773801,921976621071446086292511889524681882461506160090870635,46604268621836839668962292586119406671877284899574642983236563,25621183313010456954144666973617938150201385239083423300005841817508967385,166173297293792934250501606971559343068,3127585853638971796160237043257104076947374105478962667317228185514978,945261288508465205385832733681524047353517887141953155640670581439338609278618326525654004735]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 63309723840387857544008321441640739516384884242335734154078420835191584691658176597600162132281848515386538116292820019344378598687633934650572127791052731034531885530949336776818219828626191139202974093685918490763777505263246171466570047720050807447080729656939983111223350399429808214467387114112476981902560032357085983102733814433217737071156180163561678549175561781200317257649926692042052824469007208839077315655555625316441898944705202940809860002021644398805869445739298007696025823742275690712289006933301811030537874864337130580590446394173869763198853556025030479881680871835680192135237845595898493518192162007482415936755218101258630641827547170510345800626383604368332311959078862773282598934995099056115211393856287261291438049653123848718426739547218907293003983109995700855864633934803603538543205319456270233281050918346031275019822271816012520082641132605028695344143911414475575672033171835977145755175595700422260743077228813666985374883669576047974756151378312521774337678948000961936589219309177746258887137431938330528907855306667367528071323937940897200456834695214089522690384185519797059717872576205870459660427465172447489603699023117073693864870054164869512162027405239782302417149655022940869707642791806999224623906814421657330642582058431474621420184082814957584379348685466004962192828527172779726819380402971990002617237971413606790403799545590311225723463282568910751292834401527658088883703108021235159200102574012034300088498833688515873420494231637515393033192350337852650238554045903200691765315020132483694223159943880802917197751387609621140358675025204231913319089622109840307387765689240081121294402476445756050446307263058144926849960325711344905749339341358994239392057652666565577256681087919302343868442800790484567659080875296760001374261216827562087922309747571100102762977407610080916846052850303448663948383836518577266443127682051233779578135057794960860188206619263925877035726043182344499577694224037284843769385213980242377273149702899331859733402948311957952623746752843835660895159296979609729549180468892249107367671214729043140104256174865384214856479558944201396572929980645845030713840840403738954492421454569270760339048784901218903188534817855721130387920987725600083363165153767311437956895074988139960477133588469235425864349580658772547042093003763234077385944680043983643386348155235873020434779495030971882892502726683552266478124774964759958673780026760943320506737062032218412008865751928075881906114247166140894824621477384233885346493112937938450040041216636322271125717726634196003453567172604232435129924645256560979916266954443550184105414924169202698084203517899767378984792944126371086868949157841595249013941762618102580120858259460057593257177157455026883631565658933927176707150310768667915897467587340053006784003076220712714293746867913)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [461828406732355221535454436,34678525859845103951199047488111212259559164312780951114772397685761045802,1862084283279506311371218122181,5688970692084079970901398336172528055753361250829086422504,857885671865606854169164509060680807108777974130319875421748725763009934863133244324503549028185426818559]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 3079556895368324952487343464998942973302788988168068594683282175449913846933459797525351202580379703053885324465274819457519944392311244377156159026185069689423167704916022889779576235038588209497108577417832258198208620419803611386790330863442947764526770240412957488958221116871780387294298063859691171692611469055417302185544774408293219718165483596243737510864128435801273712623874189874334163402069777841497835121590444585418271549598017869915638036711863289419116425779063199730349326185270039772523225994253132971342221177029458353368206783976066113839371170673847307075226528309128950296842314973309982118646893348832950578793387703937019914948916532975612461013085997058712751538598965977537439160659943487317358180693291211058911831434162011873900562476361410400693033128461036052567437637542374877401089785898212918755311544253055826554202270269147058684252740451159413662671650883928247158201728212723678879152262742244303454206804325209195061686057582866196667605043568490997997862107877852413379483166845354814415535831682541056807104806148311025532596938404484017244641015732687224519461385224647759592059471936185055228359743789757189614115823758412820800726654423627372222820011908905268794657130003736233837355011586627551948598685380771864419432698835651679243429315475518760040044184168223308541602762636307363724539238346616129033437390763070104509253834636631536623341829149618938333691837531277850179914625353243321317580808647982211128207274521462659713876958719483812616385435174931018068351125045793650775147985299242091252426282321629870910960528750805376749507893357539671630634127072407822258161595553056698524697195777541972949604627608791399441142231628813508891934577430456583572388681263114517678610267243148471171853591113727044789686646252800792131737196442747232124939304573260352580179738530880413369694585872437876782739880017279923157655307868052381267079822183414143055843081154406976806711996346003629133851720462974665470952819336952994053364489339421958799760968535186861034352959587219884908570609685276225816167436412940132298057086285996770813036254947021591897560873355323830048857373833609703085833529445285030978591518837501294640293687275033714556457803467374767054275745992432065284051674143787131007449504909947159945000673560686972492194710496038575016726669340719383324535659087208303544253152948505479050470185534444314818098809153652727476738818413157003046038638009503514805513485276784445658547996299671674872267333674061646832204155423196766095880974714611298154923752370323746821547174815094635970119061713771106601200281540790884968049256247055099005671692627379615208704295086645636125068251456872733351923997831547688014729853985152360039217924639679952118709339265024230190133810723428328511790969948290032382787756555054517409840883140076411012333718365702553781)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [209887298231316156016766391029372666636068892808143846059210309770109237261858,295005056259504555800032803,25621763017690411203849078658876943451579800102788548769133094477184300752,3496082919915360271156522415881,46604047909552783969117911581079233468089591981120829004379980,381782771372566271746039767138691001448833809472934889039889627097,381782771151853987690741336171259512492177664708960143326130403299,27168401178847720564678856594152730890960562436110957148507654673458984940,3127564462079726620481688850208213100179944074303651263803253162702846,2416637896007697238219268323327]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 37778614035130528474986005358283366555630230723018582068704607784103682000275278825236707991663001841947716037917175582006709917346785757467798338916037525857080296237299065896803510417297508248984401660007913932417547352624838514388211646383843650903373272903399779898024364257036248717738934561598856210413969618818390165606196942865507840861103941706350295198091396022986621429403815194231252728070861555026822552052538579395302657314488890833408179408588398196105083479577978222274029904661618390140777285546343896842828445007647146573516049042876133489550347839568355994170923783491391208572801304819535517810172174943991924544164874246571986688763337855422330141831329935317469262715224704626092351537641560548613094276789747851389607570060793561806953182005631759584145487102547923332317900148677469696320737051766619410852386651683061859503589218102304170222808113479419529122850264508861762813884500989407027665910422064976775019028117308116788735720006005258148528279865515578493905821110454856003694286157239674769810628808814903136707935448119111038579123700164401202703330826805873727155814350263765087159038795208379846748977051693164328124728590100635930249833106448342367586141386845579741467407388186300994154410735627128362328945376146177692203568372831672007968023669646824263334889075432317141633558813449949615236366270053733411451412620227832605068761564220098038895918294841154204515537549026980368012228346258507813265450092091389155894569648913150421757461508491614528314481226180003303698867901540950031664952779084757219348525163945764605782566850753421003416280172862741925132420206717064393769570314984909216922071346463988185568001900989571540199820039006630916509724279034543217931815611032315317300595193962612598438770793469351231992766485540911174896970215445775305899265904563115621230642412096801789805504873339416832144228535793476908271760019352276021323404009905148257883928996183716458781234594314964044886472210562417879161422790192644782794946592656780721440368516501571235981499799836389385654343839832444765935564010938147331040812597689762265281934246553241107966902224866221725958308352977431243203027994565594898529657282967911717760782361439695568729332183882831230902542272676649888487477584797912956869156815897292009213378881752030660793050742561386728343177372380664719096145026323586963055723743821423846346979857532732051630719988943059951656644958964348602455967240697610166523354096763365460401662842853928519308486895065132591623457400143475059455042145895077941750223962800313840605850841653375808072627128835607828697187567449184543892448850569175195004094737775303788885203040927447148010499749527103716233300731787154859568187037353941658559027839644144304661106974575038359169873825732132287406749684255661321068097710475908257193322547908417771766002577015009568265017364620588415885)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [2159119771468162565584593778769,5688970692084079970901398336172528055753325213235974436986,17606716251562299090001936396482731,36011359208764097853612,209887298231316156016766391031199543682732521455898452100105663544679152941229,166171350073457306536847184107223808420,4288379048182891887777912224238,5689006613967627103470153050143641343593517890991689234928,1897347487521817444398180830517130640536904174496571931681613966306864812087769599]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 65853058561375532548421894423743568981614778831469932175492076204280202647208555322544006250530927291466851177567944632286702047063369446611535495351427421440814708541986175501086399082922020534283381705211230627804937549231949481384327154746406383303177510205982776262414488975134466386602900493727613552620763362340596523449295035533906488044875707378475733395803832400943915488078863172729593846839253054134154400432776212560157145912875050579505111832485199099276920011686677868656691613146801574175586114470985289697156784953303174158810696842667357215185475063023043420437394551646270011844701845232751736371504748628097382407602072058667975170173309930124014829128983790026001646732729006758060538584900939942867365098977383724194474795400748686915940892853231053765601337167075666503895348614962739583665931372617041823890191323798173628563538094256886335480190712104992756164616977173203891234822652643116379278707585560036115256831105692044157548496138893139893658539351063453552698947160758899893581309436759861111114484820992186640436486329832243228217254738239531308854489773408044570853448737385790999815604851864663016509611469319953366856156232116899047512305116067290935218180129519891092628416031079076833266137815873499473784644092051859069674772103287444679357863123611597176334872592754107279419513114752194027944968368936148358982851628123570414583226859835891428473794315704074285505605132363240821132325579694890524244729624069248296352006464959445435211923880136712871230569481040145583689405342247097994506010846308194980127576794862846036986548409475128697463845212848965103758848385103814577169094628549610987535393129773088982448102736375657646706244075733643750777257710173420672679557526845705978615027484791301952717333864925614237740505435202899388255229676385101837187608758300928049662617865191261888926959834783731349566443583236954423960321951961991201258102650229141663003547116490991806485945856181327934204676833020193122221982657392518762155646444963730708978677788592241976123356204825884505682259619772555041664009758665880330157805594124493149643547304877693619728997123987150535713810075670061342633837444099547235762272534075045356365600044887531738952927951950116415663413755116361093033162046135859637381991716088050303896497970517936576094705968107515457304923649241500833530464537206705937609261318857109216337315284976010521035725010431248489279098461344461734047889158740446234690428591224142301113835552603722178854973616559817392693647690633741407084715220057747270411434805379284154346952538552894993526477154380900583259848997652822106889965207840343407751770852740466874636683505736655072131257894665972865536795477410863385882165514748532168395773840576329320649745344228721108347572727037491387010477039748669153244666524780604632362555871861546812982151450668)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [694454430186044918322924601583560553680825830351502141,694454430186044918322924601583560553680819233281735486,694456257553729776323964560805405215205096201629662015,694454430186044936933090167561627179618664394716019520,694454430186044918323330319103902712193495027755187009,694454430186044918322924601583560553680836825467779908,5688997634501567342413923018293190164075612024674967813024,5689003624101143171969880527160010618023700925669051923390,46604268621836839669065746401599283854938241693586149375147007]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 62740221559022710798309057578883519940034193078454715757911574618956923109647422918299105084151740446430459811904288996381197021902705705320478113319453266314146713107517215623381896172781886134940304711618911015111213381234330803461733459385669125467921345932946939158489674224085094103547650064741803374010022801750519386808437421390688932935247128005065005020466282161335894672497716397172271975987472941371014512845423578765233465242406223453791400624293259840299774378043609328895833317166060484903918133522110757639648814965279062493885227166904260023599181535624030792759228695321644714753069125031230858242227146518920697404179864884221270829698834214433436656790224157356491798857842361687223435374401841674963184102616212696183853323435114671416672781573070024749224106325165471746046928494716876095269908578423014947034515232949011797877145294373433322552772938658963841283549735128568534338455552490082909562273715961838057689869302639900421918537416466843249894205358506575985543379706124281918069919953516527883589807936747529122277177071724946127575012984531580952842750260964506300382003781698121083899412012318425037440836455743064929068227955721535516461020484673064792985783718995479633767262773546275302143334535126763137613819654272806924049635067485212466909901036546380898657800144588166637709898209720118706937819172668097142798381864329840323671966571138716844784369011856905923485460661010493942016261952351009353488718748161409764517295582670106845761542117624888207903736957966623634494472701405983259619718644957112515760999921278392517319184409498297903621726166692568819615215103694706438339116121566196867229568604421971512070066483778900631705910333238061011969795689938116335683169086017453390704688159519397212333583729483498334416876344843939605108911907265644733369619357045935060007349212416413354439883200429279875484904101001977725548008615861932233297232617517867842060878682763269296839195770923336512693295458242763819844475866850502863014666586157136524543025141389628050465671690679941289643964406095985862639307393046981645849663355302278151176258277844141357150997580587069193022559094587981461233505841278036341814921951819775817692837128903248343017991057172329350833836909993137000333291975878577676600805762175511862901406394805589542850149632971172805848375366658898047104092729131105254199794079174789777518443642521421079174702211154553685620618908475491651358994238460641793103929358015659221991598348104722830999171845707252712815696594480851098025980154092092776482732642953641974807424478123597753882542069288427831858227663359598640759842943759470884679279184039420640571409462606574138242625395797598394946539670532942764044582174510710580880355536081204783586081164922949902298252830147157778023040512895543120362669259627756245231393928307057761708)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [84772269309819936318716382029243231650489018285217]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 162 s54 31744 (Replay.Compact.unpack 162 31744 613198401594680065612441417129966397254647766417575562032104735748881813228816987403898159118760983279547986366375705011105853931238125578418540217109411265236085393794688367692620270537016435661464663121148052646502776129312614719709617245574310946927212392107930582544158613016241591697620851609115490669543947267686052378178667481995507025927972427774255581100522804937600136984053719549704010511485486225202604326024645356116839675918188013493162377309087876767469089053049977965230557488953693957020987857121185854288915682664089394075084776829028018353835461338843899997287022246730572114477019910979609161010696188346220232913240549390581462009536551133502673635107412202178688664308519910065843040177753018784266366647149151062613086848153696441168637177211960808698507501571710759570610266164174341209395355730068992820828674970133218489016875662582720510923941682425689017376907247793682897562872)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 6901746346790563787434755862277025535570958829135683631933729372905472 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31905
  rw [show get s55 31905 = 6901746346790563787434755862277025535570958829135683631933729372905472 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have bit5 : assign z 6 = true := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 50 = true := by
    have eq : assign z 50 = true ↔ Seen z 49 0 := cell (x:=49) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 34 = false := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 58 = false := by
    have eq : assign z 58 = true ↔ Seen z 57 0 := cell (x:=57) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 22 = true := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 52 = true := by
    have eq : assign z 52 = true ↔ Seen z 51 0 := cell (x:=51) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 116 = false := by
    have eq : assign z 116 = true ↔ Seen z 51 1 := cell (x:=51) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (6901746346790563787434755862277025535570958829135683631933729372905472 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=45 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=105 ∨ i=116 ∨ i=232 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (6901746346790563787434755862277025535570958829135683631933729372905472 : Nat) < 2^k := lt_of_lt_of_le (show (6901746346790563787434755862277025535570958829135683631933729372905472 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (6901746346790563787434755862277025535570958829135683631933729372905472 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=45 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=105 ∨ i.val=116 ∨ i.val=232 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
