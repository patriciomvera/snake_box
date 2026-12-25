import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,310099059052546,327691245096963,362875617185796,433244361363461,327692318838790,362876690927623,433245435105288,362878838411273,433247582588938,433251877556235,59379802542092,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,389272487235612,406864673280029,371679226531870,512417789546527,406866820894752,512419937161249,406864672362530,512422084644899,512417788629028,244104736247845,244108494344230,389274098044967,420060960624680,389274097127465,525614076891178,420060423622699,384874976874540,525613539889197,420060422705198,525617834987567,525613538971696,406868431835185,420063108370482,406868430917683,543208410681396,420062571368501,420062570450998,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,459650896138303,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,459651433074761,490438295785546,525622667874379,459651431239756,490437758652493,525622130741326,525626425970767,490437756817488,525622128906321,490441517404242,486042933760083,552014168559700,486042931925077,512434434576470,525629111111767,543221297156184,512434433658969,525628573192282,525630184984667,521231601340508,521231599505501,525629647851614,525629646016607,33021464672,31947067489,31946543202,31945494627,33020809316,33020285029,33019236454,26577834087,26576785512,22281818217,66311589994,67385331819,65774129260,65773604973,65772556398,67385397359,66311000176,66310475889,66309427314,67384742003,67384217716,67383169141,60941766774,60940718199,56645750904,302267762492004626020765817,556419732115578,547622564827259,547622564302972,547622563254397,556418657325182,556418656276607,538822176313472,538822175264897,538817880297602,279308438048899,266113760596100,279307900129413,560817778692230,547623101763719,547623101239432,547623100190857,560817241297034,560817240772747,560817239724172,543220759761037,279309511921806,274910926442639,279308972953744,560818852565137,556420268658834,556420268134547,556420267085972,560818315169941,560818314645654,560818313597079,30506011840789780536712618436202648,295011697808224143180173473,398064284766375,398065358508205,468440545136819,30506893365331175986269552153202871,468433028944061,8729741200162735329395623529646638432086991422245149216970,3763492480381300689685440237771,36011917996005155180751,28883389355891336869634975299932368,345287726633174,111413072087,102286266584,3773396000105323967916475683033,25475914766627096899847914417197274,36750057930947762262238,102285611232,86176993506,468434102685928,102285480170,111412809963,28883389355891336815585175990833388,32470161148251430588654,295005647095979992025796847,696981373615926283982748220930853237166321,3525793483219698919142050631922,1938453072505124126963317885607733932200179,250568889313218673551303019961871634679,3723878398533872666546276143352,3723878398533872686337485443321,101210689786,33207976841616005435645,30506011840789485334737851785154814,33588938105380242427544557527142656,5296942202943338274132780965470133190909999126477654102289,112486027538,101211738387,3733781915305948501027127824660,11151728447728343269381988608708802159084146977,3486193907448872443835126157604,3477198968457204005,20284875877634163164006128634532139,3763492480381300689685441286444,2069153403848387370242970064074012760346925,110875087150,94768959791,85080165988320244103218655056420966707,30506893365331175986258556233093433,27747505070471363116819264557584699,27747901236672704834013159349850428,3763492480381300689674971222333,3763562598521722343127789736272,30831174205481346995383677681537362,138852468925220766119874317671600153695302872109400,77833928154670248612746540841987052575380420858362,32470107067667943395836,30506863551999732337501918795698687]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 18349079687517239727898148932871388855194424497414506807395875321410166798327263415107953097111455342967106632331460437710319819043593553529980428494844704622587235292468213446072874070230720848432408093053725408145041003393104855056577637153367689948697170158284689343007841112668259768625527207363884496763883571047491707332168720201248228222083986486430788200817159583972493760196913150531205956488438126261464317814928918555328148345544521229214328835975049737546502907255202601633866351012347528478551927215208204801644177880395156837892346838917543372129861480663992152287307149543376023709927027209651280599229935048919191820520959294006971434692878166205714293214118375377291562993373925360774387350387752591051492467631828615719204932960487925455068113557899128771599923825101224105501277455590255345866964147316745056008189110357812401832793117788243098370125650686615334964367823418649325640016831405939245929879284129498598718552240317507063954577694270554852543013693778173408870093786759898391045004542592333969588118633122393099393440590288826785890572112901065623511697491881065084162833224254411123113296409082323686630825877719916780673111080604518244543586183468877332837402189229639397822959367657411618937239336567977933486368683126610499545489162978981229806713816381476898860899022796383606298921527976876323509376058082697184124507141417523732008796161399298623639968427771394989041136793860458455664837590781124356926366300291155831410035349142885855663186524381815433586375327834476620901154552061138582142148737327090201639982031234712846664493241099468250641301885480876503587014535158969067564059163346925052333189975549468954327797859975801806546529258437846314569705090828004253108448877645697769371579790259584697195152877975521726553365590355183081225472632268154415075243600347940261341771174930070187762366673044570743093240705889926765525690919172893784135875892208636536399370837893722741130690863487247379244427007632277914837594802359233389870754695901265222699354831651939882523191618953954920836562156884366225105060893059320287322641307467473571565447197392889289509433234776377361694003670904151439903992242997278909028806251060710677576079998887079801589504064749979110555034555763210753986179815159703794049548340265939540895550398204911436553981294355855112296929034486134008509117927920502216778259282772016968668507127569417730727292908483009479806823893392974901004301983419173338676403168371443398751429034019510957363182414724494558631581608866387732931968062502379749040470532091284130748312998073939675753950874528563287819107331622528380389700126889213896006353039349545603072358438113244873662301844672287270694209002938021129292103247707187662799383436873885806018015350368511011099629936797393215907277272952104449001265061781907559993763956762342030292164654697217771059643002409573767412242851166375145364770955117186027878256866028998510672027761978030637741629297018146398890022819366649657631937284668400300107250301937107363245513643164482778865873396369513161246987411493228403640253449713053613120093594981737099917829237027611483359087266887241827564610260194682401051137757074739063051828607384378616811847221595770611715783792852567066072324961263945977448119410170200452231824452604121279885496721862738469323290361076001257843350064565008657496037417380001294792502891438840784948031810569231025285480272202309345598829808751125593083919341670013467069671359390142194661920127040946601108605784269023252806340889222392858228938031115992895453825487302089475225330853918004818117699270021746690)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [30506972598331164416485742591906307,3909597323735077380,30506893262560675186628512347591174,3909592900726428168,111412285961,3773395996563080669823899800074,696982703574168056091517481936670884893200,1911606726309908463647973577238,128623295813567179870875692030694344934688121721370,3763492480381300689683561157325,2738401896146440937,36749247256602929566444,162183665868291610893845926274540933881,637613710915756868315705795497873887167763086276203348,10705577402895226992347561985749063910454367062,2416716486811801264502432109403,5223343505963566262091523196304404040468507053933433623436,2179001770811017834515887461261,2228558062140731386156382589838,82218968284568326028752919997367531795330297205666,309521907741522755330184099,3763492480381354750475570647974,912701541685162003822532053394060108692487949565923168475077278767930618395878065939017110492,3275995574654831182422229107524786749755825175192537524003926304134134,1260197699684442774747767058697150944083576544198956031]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 133821508407203346174350851974401225503382184410964728597293717895297723898357184434118458889658016206542693073816108385782146557381733264782529125101978300885853648071094367603040468669070028204725219770159059068580499704060341915847122222090036952823969557937225595165156609962372138299572464513041618128172392966698647573063394889198500293387622572740443409759794410354384216737975487477418161110536416567707268402061313381265243390374196122821489430990518796057907883215360145669978816060861822655150278863939267039369473509123853867797804004592882615418292939776003891852582502494692581575783393179904330685955102219206631906830168763212620553802825952504793090442247544699428596726479030974712185202891734186611484500586134952895196145359247085036701601681065067885654620548367622517008140929085112694474366898088103610406590751203010210070286942187416162380252034934974218564982951574790009100745694588424521602678933058270808715561552319668798924145102961244807892287231607158194368994673308478938188744484670759638211026045345023111630786811002023514318497861233879467317027983444240817020642408133379062081976342582379056619071067555154233515555674657924267642372043640924318128565743387934526320664372719768965864788873389936849633105270397261045039270164230885015823112842588376806316864638282248221067485767154933561634918705725057237810724990796161948718751706480115568386204154943549275278549566695189000124120950292244662753891690693539728903909305104995692021625850289816978667414454602497461089798512151515850336919513592154607199892489872321593132094025100792554873046558847064628169429836051508561907866124479033144798328436204279450025550342304411829767883350682719594119746545926408408414718763044202695654335143333571009596724622138544005351183432472732647901079436816925941506466010020927103680122227725889686619149474040849654107355970414510546245057169049906459781908033062335633999314635583713713679022574646223734566664921667342369622691392627533386409328993323533439473112837654424781878282921561700795059890766650473424924183493443512056972183026033028377257793494351849860564205640383456194277375621814592100128212140828957639119532211943531449120863077419568669568147289885440225441482224433751867933570532481798391828716575560329347060110842670279075111843876848859917395928073489595996386284916630195099982591553383458845921491352969346732903994627028293555496927396845482851241047578425859817181195305647362680437420534751341884485899584105884663220535792259094354370750893391002463381478790039720031899314198749968767073302899837831328284722389511378329108087492508180600601631023543405109208985350953530492046955297507723700762417941264804420380196391335731598815223599626057175016241148331776114289699321677783087343728916877608683456323089489510461944860360126394148719830586399654473376385398496301053)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [10385811967347694962967165753136156,2466237714718169757560147809309,257530126738967899341624383,2468265072335000647,3855294611787322481,28558900489820572764194748492452979,2828570663970149498,3369037809532736644,2179001770663443881926211048660,2179001770368223919152820294870,9501184684432953266585045705821021294614189377,3603145811899356482,236611995357473429665866564333782472003,25962752096817538851023880478266692,295005647204097169408267593,11285489340842026963568485189158603147954460097,33207976830610420045252,138853539469905245913234529062049234633521312437708,30506893365324092436534248543589843,30992789678531565498054730271528406,39195907546,24795162540335207421403,29517817253581004346844,29517817271173190391261,30108185147923100734942,3711348761659151840,3711348765417248226,26861305980577678693859,31584104822205959607780,31584104822205691008485,32173968282603196323302,32174472690159777060327,32174472690159508329960,33650104160455031428585,33649960036470056162794,4143711926126646764,3351060798986622446,4215751927441757680,4215778315720824306,4215778316257695220,129756600833525,116561923380726,402469848454647,411265941476856,398071264024057,411266478347770,411265403557371,27452034198080779261436,33650680691584670012925,33650536567599693698558,33650680691583862576639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 390353918881427218328931456980825124615509980165897763406928183884185964238129738106257347736807348875667975812330915174186799259188275348497015762086313901977384295417477434354919396053127474286990349715356004748983934115012339749966711141211153299493940309475533786806147976121730779538369869690538694511187512623537900575354120694253620007591922188705165149870122101568799831794779816361725400082472766621087553702562433263861749280657377306210835396273607574124719499977982375603312172935673033674481849618056863026471513348895305693837878884610209947543016316282952185813815857888828752507484053248196890301998369963906471637959017584305060873726923500589977230034180583356967448656759124954732787786353692422297133550762916090587494381053944880468070139976147645959518712933899392038151763583310080812549187383639107406084915148895658259350112076102440356001446118960358485992842501309887078029283843923538746459191258955779071779559158702475778261329186018047125631012435775038448551096820157604371416484334854812558768208921519605152587390663223284658469147714478475322194961658461321821198304211015980476044776296558788260360078325455789286247209861788400955255650040333700225102419588082432243963126442337919519061814736521807528711688644531414219581479849400122527793605877467928122877385136825362697754694635735186631113464341785883599760621066894785663142577185677636787542297146611136374425756979899932858828577901235653547996001435527105530064144607598049102243981930516149265743293186414881957364167198392333695491381116377295900083668336612196882406462454131964176342580032833550908506372855702849008526762179472741364957679818412309664722737082789306454640439803925421706931187073359238225241776688589099861095321556760645501920201552696569750212112346942105179953711255422086726662399504951822100262706750234670656068218945172379068228395396334475049336897918316469821407031776561441839349091301755506670757864051282275069127031093740655336278182837109556815028792894088230972475812872723602982387472319408074212881213499311026081051169495920494579610969919682540805142161670273380174232731920198475788396151703537635284650947576454817075484377622207939619454430548942467617132177649110772227080142534517957931325999382635764496848232391937049010550026987244630885651343827538370636787233901074381566702735573966213408422337005621422568381322365046549436920558060026858629333936872374228149790466211275534456572644121452973241791962465691884235786259392627911560859373465161704216448100117962373675328793227430597856653906124783028569137848001078531093266725982680358008145474894014847036239433510263711422015739777281525946101485371299577133728799329389813062863963930579626107882964121956325832514630759417436032515121759890405707484265593624437163163975859733187305136304246712869497268180313257370790886079504091595450361545884876167337666240503634714919403394304647708508312139833033630759344176100252301242399917423910972294391536829)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [48110946184425621394945,48110946202019418052099,3855534333513405957,4143764709665117703,4143782303461774857,48701314078768254817803,4215848693592888845,191337842972174,186939257493007,472847183615504,481643276637713,468448598136338,481643813508627,472846644647444,32174977212080062010901,508035851195926,516832481089047,4215875087778289177,20771713134087215073809799312283164,2047375332365407694500056957029581749098014,4486062474086585887,30992789678531565876379095108884000,745385576194804250515415836782727443881159556433319464,3763488852275532137509664200237,2069153403604909313644324564816465576990254,2476177509891185314930331719221,2535609505025602480425011156535,10883961595050997543516239848597647362413991480,101211412082,401547308104056527483254398257075869583623388062014794423483143815,1862132127383825342005737649078592110106253,111411238542,102284433039,146230333483212245243601832639456515729,5709469946223156043013043959928746906203985571,3289510104186712014246858671961696889671108948199391359305471790520103,2179000561737624267297036572457,212794558696984766614902583,5394962040932800067201897613979969801031544734059060434750,2149321438326321377866848048962,49017005371816762516177075896338820200700711649060169951123316,37635699906033354151798,92082575224,1897363773877926153129784774308131723180761551236193077132894044662643257835820942,49017520290318493097890880731445536143937886548459488425908189,50021930127766323582840587636749619078211624475760267933161471]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 26126012171956420269536134713408617871583733447840378146585754847252538190774248179358202718980362752697194147907891240974502018737340535485511763808537674721742309369518237232260212943860706435316212755042761942104146924183237624632444687687985085574751426024113378934855615573326395888746043198198989208308669458921972298373802804661665138377777316374315403639315302011948145600854380131958297833516752683814827088184212254890733192486339018341011589770077844589245793382242074231465126469677563285683411845869679267684810496959276251878794869690009550994738327205596345799269913965960775597466180404884042992328475392890271959440295186998834193916120954871283014963198949296509673823002705944250624162420901689807836276348085795524910809135021353596751522927072040333115788995633014733649830358275971338168939448078145167428271762609462905163324923266224632520015770960200028078680169435851920718298812433441083232834189370569458366458068075290602800244070688352234855282956937063108011885136403365969105147702335422540541374688466207557660056721474695162667854702641719101109221947387818638876960925088735266731721578389490662665961088301398847771162405971696606126046373540285147912788847645356418416750315344369483484062592711233044352689936493062718574615519889688421989846113813851119486383845113617398910819588982470560439106669332609387753355771986570674256049822743486499088219696591430126851866583363765866418878609796399962665766775236343277900673621602079240537376582540037765317391855387118794136431574074157040326002472568692567197832408405567567794363079465198474991929624675850863837937504605768329767197972222395804783212176390378690197125766687788097761947584309184620777704111161105795935859364314530335820896556322954844087610083257292941266253582155460637222336310913589449010961210149891583973177409945793400838626204284039451088449679098983350486174501730064935290813414616611284907389763663969067570312590265358367159960923998063207735357565769840364626645923988392312589008795945870964983704668331107666213370259129891412306892348212539062302093941735198858090611882859652255911578009689644235485420232370808416144064801259288522393762047501271823395533749327249907857732098368945721531353720744196870304973532415360688979535519275952405612289387980736338502854569910892959332851691870928481037193057454240709920436974944193964915920569037557292411664844389899410536143334275726723109216102460046636515791029674553140740416393748530707902462847510156603073676879806238427593399901006716398871860154996048467036326736261897512750139729411574306389930116378547760220519166240923726085317153724966921260884306373133271035702276757248212739612180151182503535766713654921542254016985246055598171899747093160836594572795040917312820207175594924300183296460447949762202515875280142677769263494768153403423318408102062618561091029707716369147846524005494143618558419218307880712297971742464630725594)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [5983500205251256597008871431936638150122439384791123400727,32027385062549857802267,2416692306082340262381890443292,5983521163551850849524565805978847985087256366299270781058,301058098604396090381244547,1393966071681323238699775541481266995042442,2466271564641497293737410828428,20771713129250330392972684065052816,4169522296563682141103287572626,3773381483992414502928971339924,3050424501049752422387882793109,2466271564641623431916009691286,419653684047074223209553838654693453721373265296306092198428022947,301058098604371898172446884,2535609513438380746304740890789,301058541002038669656856896,1938453072505124126963317885607733932497232,30830530399283615123786943664920937,3763492480381300654490598873450,27499846955718998240897835578393345585181502809773828849299252691700652510,1845483489372173750201472185357210633936195965380991584449111381178904463839500799]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 8379680073598463132748379285371903795147633498471840445736290534615437132206804558903440440068693439690164095085128679540314873747151937561748842876869339988807885167779817570779143171096048758754059956247042856925600607063322033858132562295923795434902562598913299915321498223899177485146485233291582968745526689241094136646746538965757728488847299399079214369276438820483609779999347467208494235691391307080000406067529029352088481334144025857703490084452930671121785590409974780263410047241945137130165414984619681914511391149089760530013410164499672143343882598454323605545172370292680680553135145277684560436459509803655824163212613846095917309635039825109770233649651818908628143715550177593222437415901172830683555940531593056280014094241118588187280606532177196555502121652540982203049683229016395191344373974042714840228597447958227639068919277598911519048189258318163566604259062750976862181636318691202387072969404443624749589106983827740524204769412519729023551252396676535021579178924115645146153942253111766479560095349598706375496498851924084114801105776872939128060204700218312659106218622834049771820496239223941876679822779727652837716237515489837366771327081397557896885246537553484210097757145413141580627981518551033273000326844753345251671733855967761866338063229378052462366616251608370811080047865904408871768497659176344757095947985818829474877579974625534693833913647716551541299361594552831580422282327211944300640094593946084155297537710948723484250667173722246406896823583458062681044315630883892554185391078690303854561674343862328851688228382847495529665230311630463649427436089407844275313697657387216935358220729499699926704535796383680985134927448867199865761486436514586783683486823280888810347165959968950486379685609889585515287859691440458901969279378593201407188821692973781819284663391883671074333042655627841064840639592676704254316013903897281337003549532291628708570713845404306971673535295492546857094929243072391994897005770813871869833297667423310018974702885536196993210583607825651700521920783776042147658965274052543111238404290873504186609541362893242856973257935041299747079023760843802593675438509813284887337814610872924597836975516324601232713682060494269989247078280356133174678114138287301688506266074334301502895391077437028499173263059862833015059155551693795140811564871430732810439205425372446950682574970967471933486426629157168694651872505379412103388422374927087602265408428459509638285861422963370003540133310663596774192439416800476862708604442693017225414392613660627333170031069318469860641424020359976505494282267927969216242378455397480376618794579395935708396859951496710004451182814436030722415947318739170558784264577153370220007885243079548939201509009638916689568243125472775584196190739111109253911438201565135574955228733677342711353)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [85080896432399607344496919866110646810,393640733710876,3224852227480263198,9679683183549491135212634941997213106482616869,30506893365320402961618717065878178,547623098325667,3981650504696470180,295005647258146966304594597,2476113429001218344078231378599,251482546378110312668207784,272039746142385536235870891,468448596138668,2416716486811801317281138252463,2846466286233033392,36750256177291491482289,309522645467146318597036725,22717170354137377332263135847422646,562770576952741699465128384028367423519485891932101313,696982703574227489305465317472948042209989,2069121502376488532262019579972065099389662,1181601951116881242091386101238852461435622,3050424501049698372590720621291,3723878398533872666537954482924,309522645683396082896182017,4630230433353636610,77833704934874753159745812283762362656327924620038,297428516934245611226209031,295010370129103360006691615,3733781915305984529824146791200,44196019524696080702415056691249320426348506076086786758974266,20771713134087215127826616226356027,166173703189637101787670385428721015615,309521907705489559727774528,110339332929,101210495810,110874172227,20690533973234595540424794495195972,4110115682525797128192438311749,2535609509748563508814213520199,696979375635865440794415236090391373355848,102284237641,80392091314101360415056021782787210102763183479637,309522350427347328759077718,112487013207,115168025432,101209381721,309517775202462680950512474,2535609512109710710468713061212,37783526058004213341022,28558900489821458225909292165798751,114095856480,696978715159865378626698897816232640387940,112486947685,3733781919438559667069225147239,3525797111177821447951516572520,16770857370669050256152377949178691675337005934,169494257635361510844028435956245076847,3249035627786813278119011429815556733250651020756587744593276723174279,170161711675713076072135289223885757326,2069153403604909313643881680776333404281743,275160337481218346878277995930808621969,277818063226805817298431785350772956057,3387146614605051960193750604698,20771415992205140432098727211342753,766325604004074834072324776237795647484057205796674482,396609387772655260710323488018697519741729869110586175924520524784,8729441846258129835461271396878619893537472716559763479545,85177770094210918553644959021042054429415406219061279238953983]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 120219253358709941814785368631854163193474420469272024363975448653853230138156909049736740609052358308048615842850784968959733863219435374885349668111190784749492886530938440280998785521330490597965934258262108589038466529779066101407991508123801504324473780225695379506196429553496911589214846068446226082081682102866835282679552228169244256122110774427396074369645586970892737362129363096540387818777542749295973417325268386232592738462428511779231423963258636618030544095474224499193643504537651881379056541809765308370138133631749426017104404748658665612281487671319558700713703924155098322537301399648704154070875710998755795389918079687393222655000755973144422176865020529873905913172792108393562788368164522266517104134046755011980437632702145721363541909736738566043674605615850489671403909593123468322552959378659354256305449599988027957137312557557383502631056841859747132797429380026199202133316374795867149136384298525687311899165754713408638584692180323524487108225314338812499199830022139118335257547562593999493145580189185326479246322357352992084471763975467304501468804161567844819162518318385921422589921333394005513383336399172985511816768431095457423262041834589352899877307706874505953749788824778925447033013961687831201490632642207674009612297914429620524937502242623481286480931746019636021082157776856191885611322886818850409369931856258963466528906127496058527881071325486078102812119909055352572315966371768944353115283549236918894309697535636615545105323702672499002707910662519346140107997726909868043427862006660587834337983827421575478489073880714262428912866339261547722400832634051679405991093143891488137594509988766298394023118821372960170991469101992029609311882677863578828012872577128817157964581892703621719784229863906790632222813059061519445652399935649996117507708089926830731057846683508242606445448315234443403559580770681919253316110120843894596864427262454700440415536955898286188560586529018283528069695233336505630853798306761671657617817993367669208003655394735737988217589021246218800199639552450661270048009884828229465901737258033538353290021868700544151763523171101454405959889757489764932246707450959553554294581860409601584924373306061481683493532689678501609274394425080816994256285707942245664248160193186584768664613547357391004457210326138881912531028921912808989572260571889369039590489671715000326839039504139550532878379163929889753451020284103548104151550248476315894548816608999859971437704996982258103379152551633114798930590481980378063847353101915931443441861356903156635650156429186820938506702167898128559732906361341931823675371690241289755235884986428532707383256113129437245504684486182220045800046548723546017725457199195557607087450163711467865268326405214059586679206044546432553453239827637631474942128157454938185351736399030731310189477896901995401575835154808882322548860902004733812819793438265348867712934897647846433887847906701176433747699590748141863625300987252688392185721)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3773381491076774974126438882342,51428221616809125222383443931511352924003714519959095403256894,26612432974071876165585884099517509,44195529033331898708514649192705760357640550102715283369237582,101211872335,3535711512562530955135843834960,721428273705269495093932322477179830172305472260316360,20771693319789193640304440762834123,3289510104186711990310385078834397619114951696355863298447442427944160,25962752021863400147132920974056685,35340298205538540959489578908131299614738994150033062047644653051750391035,2535592584787088904005767175420,2466267941849111412786860956931,261155133526665655663467781,6106183663082871263309983753533912110128685407575587855771,6106183666007301785664495549822340061530700942023835688367,95841590723,2535592583753909079911220321732,237277583079404843588110059891242180042,113021459915,102284041676,696981373615926288814909220071280999538130,309522350427347328489659859,3783299521305122741461758975444,3783298311640982981925326921173,6106183664180424739000866902067734020635347167453920009722,11419370061872261640893774140777735885240737279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 239690800066848476557718028543343689150262429885051006343825511587232206845538841477546229012036697471438703327828654279303314297896370749016568800836993078724186873189779275811805760787908982436084087508239305655015650536757859799679265834617588495699249473214154419138479535852128736513328069602981703269322186971755864622333866385050627161261871537950841099431517664880747596101681505758564881851433686803549216611974079164213155062500307665445160008757858641477964790614105457604812476422779353978423233279499102649924754280449902623866168751785009562223259020467001404221919222761494635639976431097829469699368342185975506089142171676179090626138050448396232684744438582925213299865210195418112124770710026656945612910757436071432423612737580375566601770847427852116479494023870977521816629619883799640570351665678690101532557523097449760570398320812494370396870208082142627291330720241870606952546676626149426786655725078723078896837370734326665775602069566412497658289972618339795774681729025353765456373650940813761931755229482558023182477620586103385947500708340246532143629294082170520787099861199994908486586717701399853598987834810415893532214045069425088666889117250985824956463773131632275299615221256972951390012429372449351073382821631711275317959383842493520895604392709905878304331925120393759197796653860465103258545257637812280530485864111874860470967927280854798496109687750827255573150956566962302542151584063982642441634646606387680537317196771409873343899673233328535853855989673975416789261506794580078204916892677768937843288165952912353272981744600526487929901344294324881174637744262417647544898728297288430364580242540360587865301658834058744682512423346005167645051780859708937922595182904705379541007259876833289366843522855338879115955081037982634440166599564778258269707396164712346996838491211274670954879905814623522315304343658883852500308445682861545136139719464854650049913495945956061708983334578647171861626668996445650425412672045846236645755740737303583639997280130382883646172817721757474667233050330728119552448636699833098235224760721947551566424068026232225225030628933955159486989768774484448197970980121265231932247894848934294258205919519310765810974670887679359914546626390434716169523107326458152796430835841482769733006119319418681166745301823120442913334022666614943405651781367590124436302819588751487605596234188841983876714246714124129565929527295257423919548950587944865019840578159625899481660999896116093935649943751032517433046644161524707580707885596871843692856682728886410645052864054200369444579861370367943450466527938418616800274695314768065024915637367752038803324590200505805309569085010473561732811794697435237361115789962400490121713949930815535866912854934865164485612941270467018928753211867883419844870933585536229469328876)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2047375331797450693488095628601432407678536,2416724951801295813707712208459,2047375332365407694500056957029581750148737,88064974621527823628358418327197613838210655755972,18466176837629571614000147156401085865495764683,658572009681228461781695346520128249203764852311891853,6106120806819382440166753163496491579277875655872904339401,4323598591942107124,754355541110955213056556716498498238440333178709647352,305886126668049698814074874,151283706706447106900574381069909002638749588037631]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 23403148175317216635554522765698589284886838448702279812946264262054088049136403255056746253541041366848937775615271091968178835418134809251117683620163251200517718308108479172130617563620697683921567936146354843479566344546642250197398928126961333142216757141244329308687658474322268098642540310798545971702617331992265987056406959717886007553538452279529522918719003903128004609104433706776448393089042238740503020150953052847838086110125144395433317753309057105498070691398601509140053656388762055266344599472433349225797020770946958910842387104483461879035729003899527037839727565683251549855925178421270965123832425207594716519168622793859507733425411629651632035661083160861500575216346989730694446317087305593573298435887001196924751868235692939291754656109204026050692040387690122692573926588859251501061320478710591725293603783931861933063690660970052321512442799279752972735052879982763837481732703122021467314835297547371414589287371578218640975846318710980445430681928961544129091667173492186441095644705077294366825151991663298248052072627783964892772538279186533534709474797293186057158523705189521021643705416938936924589791226377010735888645163411836018578210349624681736297817402941148226755599549374846446813006643177947117042848115822718492955992137557636423984032272731016292340993289072859632772500580217969762869870082754725451266740484956645403858652546766703145669589052815030067014610516755517046489117541039635426294751796293393137041654502911133271965744419423244473535586981174088474574139818515008539078165867947286467883230708688387027328964655125732014626958297963934692894805383389916595816827004690482335566370905539766699948773268687090881301777628166907646825345470383840485364702344588232560599628005528405851432129829022300801084972173303149823499248609164701155025586147293218778406172906534255012670523697863546727608930545989216288730621260349067293228816708973494217830335215475029729672204637257499389492075564981795766579325577807903621791659976009632925555734842621241111527094074427591176784642659646139855741095443375311795165166681417278895867014883781041887833000590148326420185864936754577899491145570597876275629205515297775090948932147446411574945168912231849771631079958832685323933819902553601277620647281973137352787939927916416739567222275693595835612928066222180547305108201733921368858828024559783032230866909358907167041354870709594009059256413201276847281985252880830747713882920751989999252928963852520375555244230616878921285812007426547633266961325684554466638425340282049834580963979684378895587323626720793805610661248304417854672471004905441804018966077891732656626397174085595204671816148928428542360116634932093737598158355504644449218196041565245547853160039429907686099250461556733)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [9500972340922806586407156041561903940720042069,302259202013680962824380502,308312096280054001072414809,3289488711220905627332144425474009942284396448598822194665939725099103,1159786660276265793240542032899635031744608,2139403405146746744934171713634,301051014243997462827769955,30993433484732839216586597277999209,31732021037371931009131,36750112053307322605677,2179001774795568617424694124654,4610306365441293436984866105548363874652504916821927174261,308312834257920928134242423,30506001942105612290022095569297528,30830500685095895032009041818558586,301051014243997454774673531,110876401788,82955903101,92084543615,91545837698,309522645737434884141359235,110338547844,3909566521305735301,3441099793833664646,3909566521306521735,94768898184,3333000191993847947,115169992845,91546624142,101211349136,309521021829358088429117585,2900667845796962450,111946932371,279293744178296237845061787,543216461881500,268413411711560621195206814,305890702523649436389351583,413470488450011326327759010,3783299521305050677269577539747,538817878433956,2139414284149948771611616125096,309522645665377284733542569,538809288499370,114634432683,102283255980,3367343204000553657863777165486,4053725690921361583,525612734587057,101210300594,4053699314453061811,2139419128709628192471013138614,3733769825604958437173826887863,2828601454055203000,2079929089491877701312470163643,3060342529211794655077980971196,393664624468157,3367337155829644656380692013246,3477168178373075135,4630195248981483712,272039746142106232361492681,3981650504697389258,3723869935314923325417062146251,84567302348,3060335275214119078536250466509,4053699299419365582,3733781915305984538622387298514,309521760131528172884664531,2386991418316611182935186612438,30505942512520507894589773817061595,547622561390812,305894982708713084797329632,696975390548343466654173791035206272688353,4053730104537194722,2525703575124884535462131933412,36601799413621196595430,295009779743183624014012647,696981374102783342631869197443093026709740,309521021829358072054554863,3377206820907361338047855206642,37340551996459176796404,30993433484724132335303426693505269,4269795122701574391,308309292032646041167405305,393664624664826,20771713123204816301605542233121020,696975387951878081210207442167602361278718,4110115690790947402684741460224,327668424646914,111409930499,658863764641812813898437478573513919570181,305885979526554850129715462,24989077507762982923831712154263815,2535602258555117275268959969544,30830500677841897176270915827015946,30505982130228542017157719531495693,301054408372735064688075023,5397411977226668260492606669339623680289415443,309522350427347330101256468,5397411966592032690811538443923233571445809440,116242686241,19797543371422103634332423969349938,212792345033652725940265267,301058836167914263832043828,3350812277410799925,301051014117890070554485046,301051013685478532941750584,2228553230422868340097043964230,2535602259293131225977212674375,2466273990020489103136084238664,308313423688925805147922763,11107099720120176975757126215014334220005679443,696978715159736631650144885105955707691349,295010370147111160102134102,2188929472002876404135522214232,5397411964598190984354390587927331351781056860,24989077518643758166336331831714141,28558900526089675608296515823444318,28558890615315806407566541582213471,4323598591941189984,18256347678913287934654244387070307,1125508632103991030462686182256869025419969172814438760,37783417958417406108010,301056917436033109177442667,301054408534926234663264622,20771544739177414800245473228104049,25962752096817538851017276697518451,2466248598445738116050577990005,3367337155091774904431989629302,15659842680596105442085650321678718,18256308055159443653868521228509569,18256377389476297719883186290270596,3723878398533872664338930377093,3723982367187467326339911819654,22717170371062338806881139238248839,4017683700299800968,2139420337929748923379275768203,3733767407458171298334319976846,2139420337929586730020476232079,309521760131561166825890193,1911591006289756746950906519954,2505891698054629703074910249367,115708174744,261158970269176840963727769,2060181287704392399250813886876,696975387951878081210207604305985844945309,25962752096817538833002884093714846,3763492480381354750471275684255,2535573240645719407059767665056,305894982168248144163709346,2505848169197843091267099697572,538817876074917,205375867702510263550828125266090533291,24989166711981803514082005567021484,3050432971794649077610860650925,15659604969511309263837104999997872,1677039787589145493184710281564888775664057,3387150241382492785279350120890,4486062470865822139,551988664082877,3387186512698874105117072892350,305886717450398385488667072,281805747016070815818368521879325123011,19960119603223666601579153784283588,4630248025539617221,3367340786149004507199608332742,2047364698541441415170712255066095569478087,205376111140952779020607747143664017869,2466237714718043650172706365903,35274390528624593084880,85080409565408419409273415886410097105,3723878398533872664343494795730,3723869935315049426208776004058,28558900489821458297999871284519387,82219102181609616216117009391727182674141669794287,3763604910925408868345191473648,3773395996563116707419159273969,276875892503038181134442994,261158970233148043407827443,3060299007143878265346250646004,464033369694709,32470161110855148249590,3367343204000643734258934489592,2466237714718043645774659854841,301058541290275644221694459,3525793482629348993020049105404,511845829367529386793741775046173029704189,2466237714718043650173511967231]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 665866950652360408185429689235368867256039436786774897808560651318749062462346294390789544244472838692926438032823701258765070551054461490413955833804174343979802020161514771658061263403195617719970187537461388226604646525704988642268256533069732846151221084508292404562636560989994089560186082571823776718059049573723444780098372690632350413102417791688802610311112771532611403581963536372969795100538833243907054217348620921625954222014027925905331114941985832114648314871041810730526005975923207296823114401737179998192604348037955104284551017201924646113594473291321969229176881577388869396394115741701320129178029907396430437758570847401851593966236034923063253656967180962093553619701406641209035554705569374255812236417796854874732268352742085020612554272578318495640742835925819225990377890063581770963213250771338428832737215894285680899014768261932846394430466348044367401950688717809488593334504145140168864038634084877731183668968976980757170557380819437869199173182862067404220195263382270307333614655070422531594773760165549372887191982996553353952812994687431145525442080034019145987437866098613257918124603539944006610398932997295877702402527668643178802793179272263250625912695413817769250243615368696547860202803660135746712109940603193289373643145068355466900710860581638266665917644768381791921060792624743071320538105539422034289206246741829224456236371462713580595187564690459629726619523966713071358056900466075217479062321129235253894778123336120100756859764209932541872359389038830549087688225409488844516660244007809684016014807616545244043635661173899347633951612693159173990280766855995541119146434276439162426944811261560125580239322706702865167219184531757655655674432000592027558413984768024493807149590592428453258331226058277605091239838537158107457813453815136741923575257544598301934200032570219681382958554349006784122804916834307875384209118905794382201738373920932408228697784183063419351379754184950812567119026946805216091875396041936661434038356095978319049016379505928406431596805189820944833908462162240589515246152525293920967536446673290389116559818163497844276762265978569473736851405452807322102263391762169117551169747820793127725993059778666684293488246744524596653467622001043798489625666986095979424194027592479946032231558157325750785810911913568490476666923673375558315655728951663108986525358914305510985420899732858269297034351540224892699160734987026276608410905355813029029795408169523813991056841854517968630288423015230270337196487108363034872716857292479965144576586442789999456499796338425090544480697858614643798482373157293085943010231461300119242981060229635927383714457568731496014826841279190260217661163980948753407573706941420318565065490348900453755617977888990482046232021223890031302360147542823578471412381286242346034530478511436477866549422123033779892906352548921095192468699921453995799585010676897482787622601869009822193058366191304590107806360158850975246751007240854117669825221357464312076207740712079481436771190324880111849882033801849961910390678186919470330784768787759677939339229695858813612533485210153684069062961348146520805188745093425384731232562517300445334817546652860503593163888322013713009420499466675638066566678887024127279331668338099622455883315038778539021436196976480394692796427851444282395400206583334951860625808566967885845442442801283103402867519389508772223551933637527468386889982533368683972916771078297431399773159314854892352135644671090994473344593347802482339116641423852)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [461828554846755164491031040,631625222361400860410559277021735380722177,3763492480381300654490599137795,464033369760260,227301668694507496554766853,2069121502376488532259658396724028643090950,3773395991840173693419876524551,168831915574386437210405419417130967562,25962752021863695313052498836103691,305890112173789270858408460,253902021276796855387791885,25962742186043669650287302456287758,2228553227175755047148752347664,2505885651211994240328923128342,261159413819881673613484568,92083495450,115706929691,3377240671420984715371491238429,4485992089236021790,301058098586432271553438240,165506411458017094789034281427580101155,15745023091536398202709564798879574753651925547,2525669720921750189614031708716,3733767407458171298338079646253,3981527350535791152,5709649634588562268607797672161985380414726709,4630261228268692022,168167706273830821572112055185643938365,4169536812676609600694601392703,277818063068330149456789276096889233986,3733767402735228284338795323972,4238846938763663436497638007365,2846404714655752774,2069121502376488532259658396730630276260425,189425375231147869802389764286326645327,2900654636356608593,23762162853617411596883,105505989204,308313424697861878548537941,2535607095586705494855033201259,169496123834922489874507126606072128193,309521317409670403855229634,275160580959274943605189786606227825349,78562805465716443806727898493126680074262558974671,27585275527173273435013798521610960,27586206572935639493398867787686613,85080734133502650473727616095751119576,226643759113131562415362009980934693599,14273865431993353348070682093730044500532699877,80427705783404245519751944290551079656,20528274693987530789730627412206316,295011108088938316237153006,309518217924320462598316784,208701534226686264848368706165713478388,3909592909584802549,696978715159895089185427939478009283617527,24989077512599129068293972283925240,32470161148255189771002,3783433712218764044866279121659,37783490024808610931453,4594166460012503806,33208156686498232378113,4053593714894316291,1742395269847870307938294691155754140345095,2535607091159018465829089354507,4486128434318418701,7003065623543152085442066297104858583912588048,295011108088938300935807768,25475914766627096899847910121710361,25477232093217512236695174521987871,85080734113695608073625505294596219684,3783299521305122787643125900070,2387020436816935488611519832872,4323721752278639401,3235563881372932279344513930252645936605004870556638247763436875719486,257530865419563517665387339,291385068013400438760285004,308309292032646041163244374,11374420037250576941037591464803903777348166507,763324407358723901857627744488205190020639163983242104,69792279033161854935397301015946773744145307968443,2535609509748473419240485954493,3367337155829698741366789120958,2535609509748473419229479871424,37635573774458804380610,419654487516093363934557049697246812272239894010827967168236790750,11419310163534727928392218196675337698314855396,162184477164676966329528653120705012710,114741616421123457884338242606159006992944555533288,15543189210601383259753904788606086576619152015874750541494462503333191482925728572415]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 371193340466112372485093601877229422686711495518224590984591818479079687559487639767261048204026916685960962653768879324240190439910317311915960908682256082229040703846740179238482862466551035397735693670034873257875219600846652243640493397775331574735661588915219656096893022168171839083874865390382736370798454407372089649871311850179760169477201743538132457750961097318780950439429188821924831431946573521833804898079076897349912464241726742266797542154375441093021429108082411788190421847510969508960567165362895913399389253667780782571568835779749809938608746905093037083247397155464424069358855311633327321953947206418312988838729890178602026432525803681485338486173413976124150286703440375434371666187877028968563051897581990459629164735918806736788143153863371916392643704321487325061698920443396696464890779747816154036850202575950557212654267714753470531222858337355399277687970460351946805904153408633463170232790311054350382931259935348619816550841464896187432146234664727674258788769404477397444739585039823777153899442812759086926616135193980207428220207502560664381281295098774287160864579586762077282824923803553054777658264187777090916624608136587663869325073375570362267948531511745102497666828028211576888608841415934416550445951957152376454507173573609850048087113908318134510233152375570294283974071007252233475240231814082529394884501593031850758688957069176156459456600077382420232638182229505690441951564301225911310356092424175552354865763453124670745251753185026657298563846230231021300696975479794749086684246397185342629890056287878890424894133711695828594276293644986178767475337480977249374286242962075558821921268271619340840894507722372074042980090200994180784989413594642363206775214678885503211155012564612046789938901122041895982293724259126283861086988805654325933063442152210641130813935454837690778211257163269906705395934932040270169005396072021510338122246318100670251252918744825607248877813152539489475626810701767720974037320305277160037067974028299208780908415541142721826326164306290810104872011021297435355291744868260502712782997855182379750837205449040719027071949055443951694925308143567063980718779581739254186785896303676131646765087676821586987894296329335573251410770348266743835891375899112516455121674488272146903354162690746395101506372474717663832430453378119429445516092819563502164969531446357676005263409895131837054571373003781231729084926288761120266381080828599813235554142704266605756492036102680308000070068308805911727783085703451462513491369326518197440077373593416331504469900403436445675810055386918111053599406550409552261506958616705031891614088375735420766699650992120507073384047855596348546890754289344718316793256152594716090280542908693140678273603715071641957254887793603367244695542478654917891551944898352393985218925897857870233777466798536982788751535649107633566749975490066838373524886654088678381457687205527115069067237223453085709617698601091978274085752376607881076158505293434038330207337273261176274279393573820049675452902890865655009740686585434877410432591916889403080082062)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [6253339162737869792708722122925412033779748941397107450896,169492229374503421885751605616643449885,20203587728492718965585551045698590,281708053610262798514529312,1393966072005891313583303992896390014182435,251480184870609704674927652,37635663831053085713445,20771713134087215055784415351219240,227318677565578017557153854616320648235,302259497341747723753038892,2476109802223597352983478248493,763347065630030307128725885862509960106813818266887330,2900667843649479843,93182014901868963050642865397661503347077543666986,1053683866360211352771967644257314650049991423959246130,1393966072005891313579614427823081800901944,3050424500902124420003460687161,301058541002001273374516538,35274444571820121531719,37340191303813672117579,631622563905409290578813469398817653269838,3367453216250228667713392878927,23041728506161468258095874416715088,18466394634293757363995945712143341366406686040,6253339161641119073017728334493129957874557505514087294407,37634798873796911343053,51227354418155473408611603226302679428609681155686671389074939,3367345621852282965716307158524,208698694095027766174269825506937120253,170161873984538946456008863840242542079]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 624357289356297997144908424459517644293809269536045541924041118455447884299849766968205817250869378176174720849562236064894473253378007703234686691529542570888471605026680937873859013506731971772980657399634603801051284747071083681508268016275282408156243906659455515589190494397151376614587480047325816328418534657370320462321298890659256996524290806438711052718466388158238845222621707818337492681408000688108725901084355827310829791869532124861301823839537975937122133196633257098604477055813978211828344611006014860516291766083665229585409859278638598059956321549727408015479330702686206825837543049900201148008519056623106852095336635076235887323365300604482648317733674195968307700901562147224236734791671313999486892467437019151219782772250504899778859772002248268993561965149056486836678323479483100288008940898225127002643649673666479185272853871723204074126120256359093229014040825042842848238191816752855638387161283784160311458142844385013752712255482150766819860859838165217373334553459996433484264036815871684847049314863808375414195044219764435160896027970364559163604265893976383221384328993387014421545954987364819257737778155609379901166009335967847589578139485172884051609270966580656637690060526418074420986568531691610430974959482255684272061229340617209977082389907425517748815451241116308075165614984807652577050335714290112805775412083600825255637651624363251867558075984418475592759479665173822491173776693400989398736370919432226922128184373267795638576209639062799775702323704370175073367391817006396247940178293068045402688844069350140266575693166282821600249662476039088201793721864635421328504649266517152068097950104404004361669224009379614074454685289256966458060331531683032390279596537196011255954799700580286554305533327561534532512779125621531038903458462968086019271198376633022017494161254045168512822612303876435749316692045790087225634738052959179052407747792796441156526265449035636442411374449464422981705332111429362110151597542603932330608267050640451543089565012222710725062885186061925691765212652291916010769761627746407482364973295284247168933727055417412809204712708899589094378042183966925361282127048116905169647016298551438913275023442014761422359365187029439231686472308973952539180772015586220755630925693253394646806168369662302972671307794173560107093215856840971203238322120032483549369538569767812193248850418044523523198937140485464990380701914403586369326159391783360670630226552182433696414175552066096305052676995042412156669799330162723278303524252981522065044013372889361798080395913853032120410839073323776546237773923199654616496550761671428745942781740662434418143439664834569541449940882495330728479178675867260086838481920544514625000981971119674018273438174538009304316228050450479149294160658469503021707276746906277690546201963011001241853901904112147946282020)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3060328026086924428789196400129,51428123614927877367555629664951562926574040071540902487270917,30505942510102213317329964324627976,763347065630008483195956275645625582116630450584069861,1050918904524400044521392013726347172652782,416362674760777337827536303682162599951699953483154576818039072519,102822356744,2810459481594177289,305890850043220131828049676,114096777157,5174360963117194696409208404110017364249683911,2436534410725430145578361464777,27586582918801562721498043783981004,50825227534324406220172175172565406244522232772362931725051858,3410843033448485659941914971606699428784886574081424343262524739069915,92449836530545354318542807707018041615426339514355,30993433484724132335303425351329780,3486192702064917774345849055222,9367570668029499538950757240371538040500687608172016969727]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 227834795197362993041530478604404427067504026302299278032216301459272617091576249144052410085331963793527466837847145100730253308104520572665961848495302629313393283298785611560013630883622380190870018790501825220353509814290399418070182037765752740724730149284779009143907179459709939697757680427865310529385143910616556102878749775665192506303541138842145578450369065948507414618007279816687505324221256541072622839085147364042865590472681664384537043694018818192834258595737983977225561991510202868286546319786259621997944748845298755104533395997201197713487649020141773506776589848954467170707484631389515123379669815868500659160105415836982467883824892683815317756777229766002080971019494960663316024618868149732538022586115855585767434779135053554455623600038229365882489893337726890771176687891864910712913432403687982433526861787916097037775344809171435956073539220528867687410560502420435056291576310482783792531606742672803787168999673880396403736070463509552785595639430332539368754341296994720953003886123166245379166810788545495225653967857377106206015377970606538144034175147892622328577430226252750105596244067799430701919851608989972003449189316411233032581456245515154046582096243259190707817247447478811849631439119774131396852391439985893929963792940804831291795557561713076364310858306421835789844748928711537484772230777154154632366865300324655759488763099513588700143389186630763184268340955116497222365460774570351762954668946719655934366438601719709846990181018975440996630780406902339644201253936666649028627585955013488265799831815765166551434664889053659877917737259908332421143910111016597314221735504773636271950456329356941103304719683715608657833491333154246884235125705874695121713369929710694022975332008235848427948151708711698903704043068997936173991894617888612252191162639648020845696831089120363341204864847212323667975887204527196785283603280219251981172121447993041875567355941306132873208167350138298747581926574546138659624272842627913247687062662250046445041341644109002774058213971670214784277670937409986523479872845807639445345908259402314560712111079762993653311749694186344938016681690141037414270855760514484171087528599486857974358476151943663100122005977075738841625600565868717434874883315735141479141091137062480570847659832941022932531540683223693306703621469232257919782460625539887809541345692365685915436327236614369648938696871900139642758086948231785407638249777413059145436773991127099235253767457201486183788348659839798689447265928741592339023759934846297608477599165749191938508460609252920170020615262735665759094790884044469047023955441366901206420533413680833033512419992445189476418437070641994280639727881206593083648180447225765282800392846005171820626216870822175289000443391696014114519427868753887166298258170844027616370310)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [50825227534338657466871476199092564380606426782576887969785955,11419342835955294181759889818527403534814980206,50825227534324406443261297586741443678272910118936829256706206,3729330174547208364,7577406312308981760639586004779985997364131169334289115408,50825227534339022842280808924822115301814605853331801952921946,472846642588040,1393962083591618358769424305634647139461515,57052504813622690027892353055289421003605956448061856120482198,1851340786573205404646491160354512563743128,4269801720039975322,1916598574063458259509621684160089956559264,4558164054496520609,20771653705711036570010122649643429,170161387157184811581522937942889998758,13738620298054461264367507024690274775796951465,4486062439458417066,15543204036512375887750600905066755380886211015029991792142203153898824622291833989567,15165900697084577683212991300057834766845225412,302259497341730127272028613,850147472785503137542518769440851415044671402792331725,13884946598035868088715271144282533861309948132355756638302531994648094338884065341622717388335615]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 88168968224350716301146711157811271659906881420359475877869007653456611241987858706051636699032544583844916442002367000406908993311679439637899126573435757312586190758669233024304510868091170083413432524472523899270256850402398874357830034800335410724975385396294547362829614874474661801275787942393238217293652005819067474733909298260953541597281244125151940590316195443466572377818522698095722102346964130526704256524066020909072734524770633370725878943892472189013584927014980103280142365457156936458096569176445323929301182553236194976605150468134339586799008828113854750396502543835345099977258463111467614230041314598125038896478431597873583329065073688143686235020566278545144326746308300451581998745295506992920612170942830279819635786954626231766496187137377003531830638448139019014416663047693809356713071373302210848460574776392727159299586289966952853994407235806702564642560942831890554242813304469636112450392210642909965375744109309145682857613067609190153926340257072296740059624505170903786686026251899069350841504871057196741874360792739306246067399973137465167072925108565600687048451706328446072103395891226452823527580519316363744875753986968516389403855157097553567617676046451776266763560384341754647847672234393211987127166617985018094468451298261575783578467685179231282360409002090473169746185611734816460170825712621832077524641755450142922091134309194598901572809958184174341084242750716299608988295105550207512494391416662280007295687909055064634097532705018497003829704578772220418580398318458641105945861854560818058045263966628370375677532402570339176219632855297935659078323972209160571123733761518398786598953630107035860341911846335966732125610424120746936577216919101619365300881953554650523673029199783327210703231446299483862946072836077466241349777909127245767982052521120836979817520518225351201521093003648566025994057095515840718980472349751131077332041421619398886892866047111689408240119404438113744778064537454401709864629765738346594647355505975036967199203734201303268317739289940360133341029410234526321037534968507660674888296272656564545975151092648112168797452249139121152760195089636761519570178049205219617260344089812000234075068238459718785371186849834551612289165276352963581459742026469147011212316410705391843553341114715695854819612361032208209541901738910203318097339359812370736575836500352912695925149535063327183609534325007533265267222757895771025785450033483671215252516979447645328256633404659794280342697008385925831408043636051374039334475182712930003009752388728058037108493254603335762522228579230748803472265160384110089240010870302595814149688550808412078725425181862728933936680508774484016462714390332625199274459025674215731215625251554623767605374647372674655596114730340367334710371909787850976439926785613784)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20528264790460131840080213330143888,305894982114204948635265681,2476109802223759482598521219730,302259497341730100159818414,1020757329883428998073206974900524180074499395591744180,22717170354137377278219939782109878,186110175648617515027247286822346828474,186110175490105579411574844420644285121,1393964741804221002479084519859043618007751,5709649635920062161694806778472223415649053386,115706866379,3050424506805154581182138690252,12489468230074614684549103394635011351605029581,3387157494051966750919270116046,302259497341747719458073364,757354908202952239217939315703299534981032677132905378,512428528085926,472846644161456,23041728512206245416510369722674099,2535609513438380744113234324405,35274372424054317788086,35274372443847674571703,50825521821383949026135959558699227687224918623937761773202370,5665048144189634991116334122082656076421508037,3410823283175242160297542875164593125093445394915765378070676458875865,272039155990375870916635611,3451291176753418045592346014913089493378550103442140862472814590340072,1889955793822852187035831823528334141522924970070924628924514693899275643216374783]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 4657347636808533609968741708277669128891968971367870964463795639121050142522056471232631835436132394082002038935538405310092854957258861014740274686750638692254498957590546954646764336834443325368453930481295156496359032637117641806141971508961726044009341664523284129745048940916932088812109983934134211505990937748194133965298964004608865613471640918403578574174235683547740172924396085387729889838586966766640236715624048685867115500924418348862851870901139857176749538697644472628892922857044119203257056078612989226842638203184138349007130882704466435698801003821091484249868862104072333138525191410052858255722864031305983771321396524548999926616630037201048499964975049950099546636804030683593991969934427483796801355486059008536098414378735858631230481024825493079353989335992961155090973216229091920058106134869385934074260843220494666128193469756394490602243145251444507003848564671256670791063803271314412983093499365769301320278951655150223567390937679447738813593054668701182292909154926671237753508329898826859282712052923807706216501480299481807698977213020019702805050759279170249525815617927809923990347623226698607609977906000771910376093824711606970676939083228612407421414302198613635953080179750152988370397685863387464337280651350871259033649352506897868024442390524594902745948707792708454321780453852183394067086979972316875806717213383513819116824898881957512518994790044677873299777024392457821519367182585874028019296081393034079321086652954072567357549267376066054237895382720106143804641278154923377901101106234816123459057244465637187453975013648685154156856761717163796475708131813862212818242179507340929847429786213019834456487045445075109390839586693321411237530614555231944651909016890409779485769274066587571733332341500409194495438425718349709971444648179045356069161977099797529083598090557127988726922330597894078217176541068009589367421991615172643995287819551232575730526345455968620382317431933057292236810616204085018028658300140283545571735773750568455073779711034235015817838513194551760407445425029438695833936804007428886593503536300748170156477396228486778102993031041965013174004784391437514862471906345197153425980340624213320610317537379969553054531977029332734396585484348383968051099699042045022821553234562406642913886771882621646374933062448067965241645424597126822515995303828179338786747152716791873759482998769437685532283258678826704875815524800751050097650372696116401626577576518224968382036990135235129918873610513087345538275473265444536004177114778961565988056197568926813989961407800393349611578063513862857391196162287318445443562964154935361880204476309638306618040604873118709653188492478263070725700974833987525773685560843795475511793162965614479138583466338958944908824430879697737597225220225480886160525482351026935291162859800654196882154262869011101670454497695230512078060522540)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [416360263961077776681766902993436953932762837577260933857203891241,86599369423825248473667572395589652908866896800812,28558900526089675608296530587429933,44215688136765848354544851253781921725171383282734,696978715159895100070040429053114183593007,4594223630059449393,4269832506096921650,421299992220591011485236829249155042198907865482067178620444912691,27747218134252147846197,3387150244924393752633693908023,265991427100954327112657977,308311653612226236653710394,19797890041791246993900453969013821,1159786660276265793240542032899635031747648,2594321892443204673,3723877190198438995841274096713,261155133526670056931208266,3733781919438559667073520118859,2535609513438380717723344645198,25475964356764217491943253638818912,296222099457449857416768613,30911630316248091277874602942541036,696981374102783347463882910898697907350767,2179007819424666690570567658755,18256347675286510475810356862954756,5397411969249352907061276239535308956682988909,82218076064157726863610773826065773114395363945840,69794999740409629283625614619818018000973911731570,89527011781667728900579308803349328143323637394931,4110191854149645906175587266036,10705054676668720781471374614141321183160446456,3050424501049698372588841577978,7847005796901449560829719439633972020037196266278814133759]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 127435671807609346002760311182659804472707779569516894021743902888870448311663242051455959679307673042714065038318425955102562030971880850725457470092558630945943539108291863870787269426460788795958173686414281507140312071075875606219006358909694082197638907204253453034733841634864801274355575024710639379151009046736124063902017759282511760597869984093952899024968450856262711749703419824017166946988512535517283825984975158324900033868253434841090711778453737973807254802333680064656915392532589714116219500549347410969569111350826072082539467891183411240886995973774201164773233561677311573175576213254639068196772470188058681724568950880408864193593877897764804070957268615037173218192381749461025230609374574444240666064977156603745361778574447986592760541007391062190926395057655492544300735702145905171398124572821910098860496240884459795315887563299443266116753653654696953429889534400550884786000907993434438522642707943397577432567854968622712685691762127289839768960183596869740584793956544535819322108811797688151935922425931226873397577637600879975877318902405744475976956878020980743057507079786414634611061329818145446546210135828193018418323954227501648260945671585596479972795500783939124310808175101891523863651923994014206820568508412313678817296825542426079317503907183329639439979402557453597526623223846550649612712251573944142137011809547621379122172643593269806763781400406245845793320872461955080468160845527433531806901908948611064827454375848025048904339076752072443588609385077736274331868673318665617191663626446699238321233488928474895772762238342694577813801647939522331930892265635627150069183820997929451686212503890380078357801485337714577894950157055123896047215961341872022416668892959453501687954205259921976514153687480548863900047579430768391574989973291112111656033286697349250958794590206465518261654005702722097907179223962443552734839883184040942304245908375402366615993900715295708609580407938213379874400143582363281713199424850580616279753310975810696898578056909889403984025319262027813169707295321587337919992671842510657401535685208442381385214511468749648326179342018959560650184524330355577552643273993430232044271101398327243154193915864377092529324396568183071424571268119367022246447417277882816983616218967027302831669320984641208980001007585148248276510488374434827044879832582154972773675815111310913162183372029670709700430771200909045190744203058173653760702349442420880047092056886227814800084897253543982621014854290836450894474185070583196142235342379054396913472218564595581210594282815895791358095585893771069379582588856523690968497613411167114541133727163035564416015784181884724984064745631917669217153865457212474671680146598805708340699391549767297985466266557499835333962209528292333912266222862968475613189452510632094739207854871076208480719379170245880843282988299367045667837)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3050428136091370625695794998928,4120019211105194389698636426909,85080409565396324542186084122766225055,2525689064472805861821340200609,1388512247267268692208607853587410241466025,2864621454982065834,696981374021653717518251031100181190553291,2535609509748563508813944893132,105019397459191629877923973835258474189,1388501613280131897320932084925565281906384,85080734133502651802055275002784919250,5709649635920062280552764076766525960737664728,10928590305373114307308371904861821360308400101,696978715159776246944607985985818578268135,231612120046807948496797275509458691381840229657291285542397018339387381297151]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 27500768499966322530007260698476412235419546517217829910994124664940228376027946558054868292147663888502958133074560860709876757920880895521072662501144830160813645175950913050579859181390867274346727087145225730092519456623491013777845792428346549348707347705686256115916479513330890248185063704544096588511496341107514174741162092600821607754756146405810028273913719771229201785229695429221276951225904486567448317672164021324367365041673738844222820412765605119490981545878282887710046245247382894778015696202886634975680290996594364019060653086991432479266249204523336260581178505438462293302164884668037519571821987966689939503551049114674859606733442211382708569735226253933232328496797198024523710732570194050899459527801249931520090208032978635486005847700540415508520856543123842467397883891148181590755302393974738752651262269114598384370485479611619745714432469072959931652865011558111710578850242285036639605589814155347207190231295418810186218371831705876824972273677347908802899770022090311957035700352610841017681310274903714936879326083386780483018893950729851547217166765336519612199939294270064406331231704195420082311038592027777156563205772761810108011040014571774834374648276721122691104067808424649254952442571671182052934812029927160351906375008336783278305102675058975377653862173863832942331463368591906194538478554092476500163024255399611826622975950695439783096368194808330742975844343897936359460275268719160611624378018124667030008114311764026254117259652833412307339681038036753636912706732219702419073715041544422611349502310207379781399378522411731074530308134181315507605822535880999764792809088956221218387274675598961724498524452626127808740791811430420555714189091851028705819941672008864545953239257756984760117244579848319180907442277161540915173855361226250940212798047836206380181962679487567762889943544527705697206325091795896665731996674968518316136830936542700725073841857325536455664880050052577203548090290843566329370467826193875597618501794374828382808921848326543289940928513143639277542912488811289580074016605794661406222490762226807284181410116136377524990761922654830276844759135000436748650535011032874646520468225188340582477067275197846911095520313814572116047692813325345000273097784851026779529917254068988593360339610804629119319284899399080948616054685283662391384209507042230724125488007480701896172626869094291432204149191334022654363312733308992030578868770270305533302396818618154985221028946320479282944147037672755629950001135631537101153167653971553403244697261849653698156613984007686368470791658114174035648111496320620235198869088925027702846701513639787248669819273811337994670979977313532353963358509627977078833150210797002739878771354323044881581387495931360595085957515404997051712193532286318560696169)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [419654487540613290395801731262291225053268544444620788048750620688,508512135566688777046998038276789022752972332582336612846109372452,419654487050208731007430986170317486067030949104075671696581242969,2535609513438380735317409575017,77102688326059419759988004473973387373,3837508939080610155,265995560126508718927524205,51227354433116865446552255602454880083721269972463781149061577,20690563683795981453724519863497167,169497097697633707674127224990917898707,742390227964739044278760025600407528111622956007993816,127330231038771996693695959410742094915324923728777042902405901893791631436833308768383461,21156363475811547146779533937384118485288661052968051127237031234685288954872516710458962070248289493624131746239201802105343]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2354697194507750980786279338834302296570705878217860593546190326239463483819631385370426912274767026869159519285713037008263147069387845457514861050624436086422911708055682829483699402827526233949550876854582253132436433886355392947379028705436557188886241297234561261397817943131384058303091744911818792218305957420510214029326928285885287415068577321544469701004860517491573337754499051037618539761514342099939288647404396557169762909942490088196494651543463942634863941997716864181110358904691030685397091987028467648605773145076974302377438857354474479689943318540800797980332288544527930069015374890443420664141299778361132703338647787267424255814887114941100939684700294705025551081677272333097379576337529655482134751658408662021814173573825315392900160940437702440127815711762695389199138479319235983596221832094768837568451471131671306960836282050321659185331211863643096286599275715531699640708896573767433983243039240677377576681169000624346230274840099431158901383454009340954981374497904854238100167091979772434532066037504442691917149445938619775818613222015369692967616715885225473227165094678711252918988846485797966933976489899367135863924431931508401510568461729437563874406451465546171294695769945030483446851485213862184371376196164685364618369758306601932057972084852976914769002244392562820931015762561621660472919031692429108189724954947580620963638053190581684442201116621389726963741531478827882403533242974834105985316836720593604542308170868219893097256998949873209179750908081805950111375804340219255068423669920281700629602869896648297037826742332002464719500431057729412751014639956822316082201844928532686652947468591821600083957352849082954767174851674842762313784665634024195995928871293769071304941961840087411903404481050778719562179092089469007507143231902699822067956614889977264136561051400779765638825678398318845701204408597236157456768456837785953349800842146311238993422984957829312523449038020904125447872259631593538094598881725517926075197646626763938415576166664488732384288634560308242083166086082969378537729880312898234641300476976846649426824933967789311474597899142429976969718056427365942565621737223605262539597098537669550631682203272961113381761781163974217388594206587985228225936234820451243532339256804352571201017290486412184201347906270998333053019439587692304480741372260271485524762097496947361649670193852638642579034826290322863986310245114314526599425291067452429894293881856498876502390097970504013728574558114006252597524017198680281319236368338365852009385740951915442318125363403488551042821149072891553064079819785729917366964555144994104605822247741796089886686958678263180851465093298185781752450888947393411470445635819987714105031582466496579701127875887512596071101519611888847765675282438367482877)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [10036386238300503767513685159306616903476097634,658863764641565211383027917356005025690211,1856657694175027646035717114083580578280189,6253339164198836114081085888971532098194711132606808109911,20690563677750319049715484291543900,230707494241801629051447813570644958472298179552322687472774924394591617987438,231612341010571975300143430866571754385566755829837520439347522156335909483435,28272990846012064411533837649993407023174048794427864154290453812116632529,28162535898440812143228011370397738207638854271886981607634638759568782326,6253159555508105098640958637106095451558476056785106646015]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1010121120075102983529810592309938239065775150990932038568871219024851355433211892711536458512203593242946730918075219894574512389345790536344580721708201168256904409497380089290062662091758503816982039790444544576040901995029470241222894427618479202813553708476324475229242916532532152267040375083712206855129769860172389965022522841826674618988956737558541050043931362192942017289936633897209284033052813715611924554862997565778893819756287559021021611813991125755454593914743998671580164906940217978566038880932115795952827898575597257969022100014412215647227460029535257944023852609563388994003769846337408485237897022611107940663306663479330972932203179073008641501741464443149236751285144641972515181599073782627328487270447219901294322398520556213358524337787112192508640137132329955539324797222358061999982732936166543339583027987221992711643732862450828028083765860590359987828099614620177607505296752668270264856897824577589068294421978531262216836818691394164169316613977430825767421128811442242572586083260203406921434604380848071879423715065508449403853396191425805279506489486881906310634812530002896074587866752282280180244759877850041786229604300473919637735752808363972882957302182932932706613420137807943103259294634309471214999383187291958050466129810407017474925879410153153234769613019381489751853918022394934225588628311803943936372300930111280414359901380605233476844361791710245041137297956391814540009722861315608664995891792406204634389782654715798006380959319185190058605012067568832901060299684107180871673745249664204658283932104893130244806011535438214452646831414642776435635002401781290500225025525939960250144530279888873762109321407742177082171061746024317310424292968191612847602201486427886932206501989839450442086577246059585264264344820194115847572186909600972560843385860831824273275921976027321998848831635167536471713276292356975006511289207619767355369135027807370394614756178359163528544644340904867998433723811274905035811839131250164465014258756715525294477638732233742340701427365982430606509123149253007684504326541003967947502727374204510305086824422138712795826517786145418355401711355990924086697645508474446759018525859061788121727738891566549038354162915353193082090310746620114121824484313710763623425224407377697087864500896333543517111241703588680523047630514708470808668426202686301263970537411226179600033308574355530437052919619582236081401606956891128206951895199841160876773042292393997404892184179742378163412011392432335654431176122437758158085175967024635967953043050763751508464441142112429097445567582987404641747794422920744577075511113101567085766370040042081638373485106768148095219078350871584604710261334984419355386955969168335399921095056755792638879637433273710333704265334329779323988350104)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [763347065094763351914546449636308537140819023255483625,19473341764272217500552294321599728,1393966071762393449945506189550689575056625,2535609513881156660471224087797,560817236555096,6253339157256301613008204844391607657411817457247140099474,631625224633337783838457141342288332076438,20690563677750319049711083023447450,51227354376243624196801431652734931502192266968821379436557753,11419359164195564365267590527527859059440924107,2416730996873926539914798478804,4697656369637070660667399922176605465253118414788079777293895685740297770318897320080779999699309841053496828,4583707673274657672936001670627831734034717471344636640197006347351551]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 24897799457041821092034699114410246371522543219387208284243745654509007669076793860018764749056452241474705765507902297761073811290161304147781815635674217839888806169369418810775285361433738810691217986862263560340159536404699772919884028474729305914606476169051875976397226810618015755820512513230189104994806415026979317652570160236751426806049688569405294749587442006536237987488937449690163751758175561288913090888792268471980300120898470323955354785905177123009568224406974628368498278216105745325535289258988408042319786127150617083220365959321487375615343821975848241486053381258298820584225424458959168686496075845543165838291761396512482439211150069908095322576868569109784527539488039890433154558868780427314751765970215989626826344525848635727651684264071568174884413430494853736367585079794251140332957136729373838174709941111922945936287831226609408880033551904020483445555764753655065761617028753865602877752441299344325803773566460673947083155264644085053671727719374970785798773920055033539909607562409436687007150738731392642308525367030806006492271350606662250762624811410821013207392755651870504418559046442193119787396060563584403372112439623565135727205083061889199538274350933282700506352193686519196822046290158386778539607292796973009578372181613325744926877094960047241158779950649836361388974272761660708674806690813648298362294530686156557599996492610217533710412785491067139783429268878783741591625752980234569842193793911359625216614232686742656199280874337849098041746123249820376005919944420720525856381756107668204919534725944441698360661584261670528074751729451481990580680508045945235737706492080384235455108601103443588061099041981891243817084681762559483163767661438417636837873570508330240292213964005913777029563961858943658278473643739281870767895044220436837162326829492970244754595857574013358296333687947086307035774207323385830623992697602708442329870907609263573804538890388244479168328778547602796346525852975853445731661794292860212271876560842113015668860590808073168654110032223443438845086739974097252757522545318336710708519906859756630278741234015007352088768878270671499726798397354488535715341130122958014310745950542036445855311048401695394381178231929090409788358549828757161321446760649175533040845801547495218877004228426370648402989139590280544848486978363433802445018163941331261670359878090784847596280380178148531878534479790351987071622292136734671335066305446660637696442490854550237930335446045048142135061626757320251274095412464649349161958389220246367619902408009616998849743851982600947378010613383877835348058713901082856509505073735024530849911534689875214472134014579621839594348298229894824459921549472683589133317393346044307932833116404401482898134494715791491415789157584455563325923622145439755764608868268186683751378762471600)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3723878398533872664346716026446,309520579431803472500274775,309522645683349901532935844,37635916048028336600742,6253339157256301378883964515460257244292216537166341650396,2416681425749423072234569644000,6253339157256301721898562259091911128955359679971515086828,37635663806857926162414,37635807867068273145839,2525703571581938334939080996854,51428270746469863965841418960494298442491972695276263887353855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2740482208405982088078312994975399975482099944678123410483839800785471347287849410818820569690236973538532028093851182924843507983951361677812415822554386575710185992469366383227340252092996338412571860192421780656114900517448135632133975794483838220378731506672321125780750568089275460835446317859834512368341239547103118233019869055112004559894187094306631450419613422411229863340302075251111107486660842446789544319099467725653849325299495683141243791969028518206126737674202621018656491165231443895496480849158964488479505202104453983374301896835998610439781026243391094641492370434193545739021795529195474021608322973499447008464430679582012148651995494770033967177701355754509109630237733092947453407606497170321609781492628975999455171407150664398231777489059829449090550690223722757531323207366425294882046892169588743823768639123496754545726101296012447505611491947832709756247571290943286092816937208859416692957458671565538374122925463028980979416300463596589145649223155344809033463333082829423902976336244753729739266361789989581897769108737730407253691650627904873346806961068266651473690630474543331727684059210224800199084405441745085592496454913764854483469706412078417654203029864642088982205359778251978386996788201484388892565614676857538741798349393778396600998500092282333644893081919036635296373099817375633744751758948704818374427028261141358777178160621782222340588122753806902172830802752599052497744151310804286103865039598598101024689325119749459150591848555030510999467511553126930953656641310542665964021942319437735015483207417046843514964003162898529390885626750023618460343929336389886672036583434220529132866700986731807376424760849609615765637956609147884334631772201836652413951216626494489015331415029423097285839160959141306891433710066319650945745039340048696861910183778533887475560893989099202450956795432576241972492124012818803364603055076479230360373113888597078511132134555200347389928384178464707567921991056740371597573855973737727519899976131962526261542928912147132801126159712827174886532034957250665943899668960445742169610895631523687972582075861381472773347125419131686474914360946881456876255776079550981303357337503208257695659233315334595491041712879507105705854801771616627427776208561315496689394746693754703970293412573908023368622755025591922538393650413650777588062315698681057232914933081526032090127379071102514819731524801945686577536776248707113654188331674698072827345092937730737586260375762674816732199523266208496481737707840939288480305281922020085018655090224840140637945106514511492371757916711424017895646288049723315532849120965526837315229871761230928097689404270965462454843478566507293435012579135676249365761908864484147381223926852770461868449316898225405877512921391734570558726005010335275229587194312)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1393966071762452872272037522319671197087763,20771713134083672740419935598295061,1393966071762383533127007692584784856627225,763347065094763351914546449636307946808979867530868794,36011359356102146701379,2228553225847157128276899805252,2594172349196974149,231612340889211071657107522516541197392016516152936367055332537810621701732476,261158970827684766871894143,25475914770253874358691797645834369,1897368296564417099015828293477636812477546327406199280480459048908483561045539005,261154690570570116933531839,1245246174432929026061022747732959476967912064137607369,252570844993723508733944868938359683276,1388501613280131897320932553352704697350355,1897341155363966024771412013282794039060079108408557061966925410007177902416115951,2535592584787088904004961876208,11374605215990840502853080362509074617657342197,15543241068267485345186736448781078967414343136071358679688017773941537340088780241151,680645161547571199489440275286449560631553,20771713135295107641551540827732229,1529994602086104729265390968916284338387212,45941474977061254954387945287710209962753161833252180173926969681996724534,5983536130425501571306704669546895754656763759141943949626,231612340889211071655464483732935342141444882603016461197469810131613562354079,15543241085455704929097056649069759526963655752920473690683133798325852784326353533361,1128513115656149547521669260328633063972963357056580044,8544987153392101607847138509925000871897699041755048348519315100203858222316058303592763484453349,18256308026139320808779465255467501,28272990831202523395631010649185566175618583704463363193308995947667569146,275160580959274943604685319674408876540,170161873905293856176004477079942347263]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1694292179624080131674777754870472136715347955204327814944960261400241860078414450784473012240876249346754307656875723398672093983830133554725375345946757210635998516694199371919830273720342449341203502904248818716137858753535988562316313000022757422199015297842662039700969757115830156622188360958490213368408912266990251213337355243060687728965063317611719932738881359412222679799801750375822494720054044562787153919388227552735579737745946201970515560540876805958374607515570267040266597413953995661746703675768315939093725106970512072230740467071125913676868300701649415169227604294620725145051618293400179608586570892113430372154824504062993250224795660991183094478909423945425128854529303753000714862589887457019279748178920346695347440648088960706506050365556531257843377762301805317407590880801335133090288616947452820374002361031298809600330843747556784873509004273224366503463406348548122703816530974245371873097811779025092992785790512462310177893654488412010293396355192692252274066387750275765928086777049513953029650445114377449946849244041644483611392147639980131737692875235694193218730234574148104441184222942966009976141903317007215657678954790811773997274045536548734163397759156202698894945381575633097037808185160711270079360000446696045549241227464995927488009496601775464994389301954135452395171925484921909987073339716040147745459659110513061631345395957333096684062158038496967947016806706009559307830645223801164372042683063560629054818732692202801270951450517998469149278869080493893587843274090565252265694272422415047855098929345062078068170377751720158569040708219427248282277885492614722030680309868531127943688210670781900060221867927774525688482993792112215860375489633819398615401857519525309482075242470138801734057329632977821696562706987716564059813869986544364377978624364537564114426991155702749713812502585540622295843125131929243719874588516621940693256963383381811815525715935641954936520259738170748251122383849236343927161404987886365724041773546906469981623120361994145223190273545357615840315347607725692165407150619330710586102897126800517931877428493504584276108285219787792061127802685115209364654763894099481431591117002666731087715665996708179043498494725437305126463156354163884981421172845871145489066435954083003653585671497443236051085049355981365447380462249882632712951052061598032140908977738054725200375016013955490360934978030154470748960378413676063268487320059723620437714968851635658568603541162848707256764471387090672531956049930643732199595835086245547763567769718486710280580333201558125301669915489586001301253641977437006056829036120661432790696399954538904235066434195539011206329957185157657808280313653104733092637282480802093501107090274260056749908132169706304489687835923299131339649256042795349582054779028819468992550028094533304370558506577505635856124486333725675672)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [137392573279148135108542838493110195449309679073800,127330230831246335321236772388319315928761118892443858555504248957689195062554845302405663,169494825839859850747184156176257071667,421300393807925632531270097765455131849937695908850395173647465205,93547479394352573565949930477330470113040228072193,20771713103860527412232169717480198,20771713129248412454085742837119752,167500658317455234326323110778263845678,2525686645587860659281306336052,2525686645587860679074663119669,15543241068266822763902786962716813450195249769080306369978943374463564687068335881029,1897368294466232289702783234178299716016876624336108995381635456876808684943358800,28272990831202523518326462659184193353816665474301959214970739549679303608,1393966071437825365387176421834016080837571,1393952112840038273504167502346858683481034,77102688524137080043342485576487975883,11374746774792253507210581692146193204027309009,2466273990020489103136080018386,50021979260422045760392658530325880057266919574418952714599394,3377386961038708142478320352230,4697656368816818264076830781000575529873378252271377640077078864129255939881621143018334326348468767395593205,1889952175099045871544401203691340677796183981723147584430551397314994542192540666,308311358410295443220347899,27585225980556744479288766868110332,170161873994442466327371775522827942911]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 317188327295934544008862587613579029647516767991433018095606212649794403176849680921538421969323242954579535380398297475385459591068991594439115694689291011015037927667351596320119048705741579633247577837754563932389566861529571059150293428759906348629761762607522696687761431039572968021857178647981739846504762388887468688895562417955263675094317739204481644987914185162355422004033896995685673737947805365472736413295301581647387832461757782878316526710874612173249220320063876819900710009409481713172600717978659397397000817083068753323353452554164325213746682650312043232937833194729152745275709938616766403668529834100436444549677454466028292154536734342765956983603405519847758814160060063157080972119459594921254872815354760798611088063921329577531855084694826286472546223541940751487182289531897033823367405900464996204629588218407310972066435288308803822757479209185708582149342934344208007168165827311040989645170395295593415952539025210409787564079407358935184430112925134637862013550819694421153965980044771201857303070275623779694601932837267232662851339742552319697698161502725909379849746253173844999448284158262088097857838289538108650782735291466083854062897359940739831481684966022935630245658466703572712370501937424630338799119174735884954905538264306818390661172793711688108844963771996812371404236096094565700745343319577287939281050467761506696181792648215131364073245423206108986607736940804011101220321057258395801127243943182990748976343388881278743235458846934366944320147275472944294602336754887489187638491743670396667862700935485442285184862890178681897538080400600225740892092387349003763242486342658789476338271234045327680690594671912227929873603091998006278626220308516895598705287997329989037915135579959928424979652228224301454041719229821644673310145182557678417032826633231968823538625044637928536963063880923977743112678625811746556201660000440617146219335742816039200595546430479883718980204754042061794757797906744513044273248343762635793242240378777781838299598908904698850118065319631172049111666993272698638004993615498939247511412630293972772337228247579476286367557071969835233498756600754120166105990375983014838726128016974558676194310540362234641287162614316447861856180959998902992714203313321802346709061333283144628393719893746255791356640869684684624758357078177766591216755491481195590656208684793984830889252036738683814613080086484685376261278575359856810304814178666632729093057433329839242810936827774187120383373031241143574398840536921405143569161195507873261657112900576239291808914947415556930376256586595519068179509583213420121088693904096635131243514566375954745673645706804520959230908861809362193090313604215525425123125332553338831496829816314007182597166956649944038657221933772617971849435116725615911528692912876143154728101)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [170161873994446093104884662605880507393,33588908391192521993473284736728115,27666078287756978340774833254186039,3451292826074526796670710773798962917898937369222691525659349056142556,35569538438201992592605,11882470976562306950230361898855845967940499485993930705119197699164543274837193248307012620959006,103689926024936388666578953914303888674,231612340983602151387313898003395468117254083201990243538040415403695977971123,127330230831245430696281136043115109653171702385724874905564665701099777419126400145079765,20771713126829232270789476226219482,1897368296564417105602667753745997687431503802981095975823980297101130140985245160,20771415992205584108840553857727981,3763492480381300689676313411054,15543241085455704969536974238824583707517485220045411885628801098766432682117740019199]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 873497421516052891815450643518981446935674698602733133538299655633845639303137381318534826151015006210264071241172625260142371834892971051024020073847322911666279694488894830607189497978326751811530125458130816287340593300775187954815368567364966110155101500219646995253939726855582610673463126898769036911495263600095399045314114356621749142533139394239260264653329527710135277738038148461006607196348322464303703445165851072492541877388726239840814655370059518661343960260077271391413847422894409563032146501420054251014495079999404202255718877604570480758866906963719405371338880536446765191976773182306549891313612449035420123883152635917863946041674191052542827354379588762889483770053401131663304139741799932065796742656349795202099403408134336914160209261296107579059770122189806035782508115875195291334064983695346113085187780421578152872233353102200779880492047807867765985923045236726988318954972954428349333982412351005971036937530859705258271534944944315001229859264634834227391569077555940398606626064822608622605349109946537556082689617677388382009847310009304221317311883412510259890023100309051602771512307506872709708058174895771633922777198013898318225541547855417787707102050802117112129285407098593532535190320483283600208025707746218445503294083721481240938418991593300633075631903223723649401748295661261665131241508529425469838562899380876937525735127664238408696262987290376577303182473989518743857947109134031835213033702166391841454902086292435203961301921026700166688897305823936617669004937758238164246872625949135855760331419959976649336640751114161056643930609237568340683650470430159088140327360910772139994636687463272655278135790322936440523376119318842716760743718595404279484489559413563226010193870734397749082941375926465982412471624615984888955619760519508204343183579542220189611361886475394146022389726749637017084937390807492357323020593577904101368793228949739159511463763007873636058587503734466542555849857288678907112156922484279405820250819717850939501615059199072754737697727734231488278671244167269225174410030812845550676894430430866044402116112056234767014677329069311605871085901832132956554756251040532098186754760243260491206265604628673022664713897211692798137741735929805753876721918935856421402208658484051433921354956300277735701340408746318474783573707112172018208882219371913994613795115211395308186726504140823571784387760710033509267945436872842916992599116864515093202024005684430998160755682565178604424558144332258998948891682976935904975801658478741390018019305650878393000041504611891769200532607689912729431212398197356949583743010409155763387092702260863164763837151500361206896774309465899293531732966664075646560124512959570239160328927326447977426672122875383704411299727633411319937653153598022896948212458220429855541423903601593556)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [20771713134085296324112199046675971,28272990799936126671631542322664087593747917824886419653976547300892655138,4594197233455873571,127330231016517297267148368817770587740380887878465379049909218223618855600325195370774086,20771713134087657903736380098133576,419648862717992980432409854819348626240102865013478452400258203289,309522645683371894986718875,6253255348171199155426061618891072164127484717834789600960,2594233920774258380,5709671412660369955034311818230809626464108247,421300393807925632531269727528269413826287945003591823833648512911,20771713129248412345909183505022866,11419370059213399892184681947863272733923819420,1254941491653052552934021579067967332192088415824842641783120674840314162645245407663864856511,295011108016880720856891332,159158978892217181194651416463630978458909019992410440372108742014466510972270130221203412,3458872278040231893,3451292826074526781696164462488646851869704472599556256080027521040347,295010370147117771401084892,2535609512847940792173610352607,2535609511667114938090986913761,421300393906005348973564069521507860177580428623758451593807052788,1897368297006425470704519993031201455346924210270662192080890718150361367827857407]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 318226263358840001818516018143028062427606481271988049384951607845964352923373659978015098373834011404125497609729568713069803712796261848804459209501248173566303506990130635501036004726384371302820044397397099298591881932685659890644748933198826132002471951367255697893632972541451673935107678206216731518177671954985367753185110179959464238473400140006761483056522765023141654989816439147548747600536537710720551843613903091351782588903060249811910358007020074995253726492520245603211074397235844381236333505823536492438694961150624346663178944158977326659070214143130740979899035134949753595148471673219530012114625115658325262030573726074361835050414375401749935212763541537330206498751988340836156981550907068427184186485114355786049043710307946004315889253263158835673679790707094291262686574710587442936421739387697692216276598235255031300716846472212576382465298356876953454971123758495455065343268287442284360255533176056640762168123026823892418845975703768928682771238756370379920782529519380599754976625591768137880612013939826216350741894847718910897130609106161073966940997091404085942800924070667046761283601726445646625718535867201273396352813988981912657920110358410121477279092285153436061458519184982702088343946660656312253702565074368780282728918094663808625447380757421166774232746801375239387881091116381582733157161993267173023302063117077083197464932800734077581298770846416326371229147725290766230709115738497531666478658184817007754413122001413936950905566065976076261603365557058568702693781384848325840565653269367550119667034666106214446681169361400088645414427878547920287711257868959804353044826260582132550322797904428774692540017510827133194805771968116536093265497547006585042236311813493413521074219732371149534875199747688790910314920056871598125533424593658817212401389311549153227075381479013506869267202823716642834209360914938129204134741636560107647876484923172941378345043920377176935452809776203144948263900738122840019933512780740415247508464227948384589725146723212933468231313661151711099994363308573873887301537151647226007980894325490877200393493405967830004425198336093686599092606392412565097106493988069284159865837271664973413914066406168767630351439807238207232988577138682132767638919159463430577486373549022463927995719847429748992795200113218701412409052703796551520271579752105055290803849981603732719322019058734224182495561477447799446465802636726606939189528093434293989454322724810527027454489871710645363282945641229790861250402147068320532120134848096027005730079428943308969557265704457157712135347183625887669667400349737189700910161947442863175402527782778172736029829726219588724858009850412499133184255652582980057195816828971869121203363361630272172837607750527376946757213787344396015063210378049966241769985215069202473721810105439228631399210876926968957771690)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [421300393807925632531270075987383648909876034252875519540481933637,231612340889211073063864665681667984305365736268764699406157253720135602454883,11419370059878013721671350785151107366928826731,1361274370817997264504687130654354963317132,766340952314036387086604493055418053795068056506876304,309520136169443359844516242,1419779518984888238820932798457115803935616738654857484000313573442392356645990486033149134808781401365901717669501017646011047657906,231612340889211073063864893180111520024363120108825958953845010428510289183231]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 51902390615786424134373375538363244808197256750624712062922927595805428083470470825647957133695105238463587405724952796090780330987130625058114387970898096517469412762714800802810293817284376892528627309820646870000589352162391642067066859483199129349561526881137550108121998035960417086550452421751348207301394049758232764843909510877944054653910926442168939730461893811391086811437022432425703695512220575833764884420558843196717195525117605280104483347371294476245265016667393101425266703155949006079277604371148606002257427762991245153528063881018328536754108405884066660358831272963201698175016843139593069151189844441995139278071177084066410173279865344973467706706642980613223556888214908791496548324534812309242570624266801718369674178000574802226999931422900530614075768445731291535515050191621888258968647285569336928461776835641774051650147116088901702744048322684833983840132253435327762592672593978970822683038160020240987015054843696019917119915455592560703362877250274736745503859817373488944993327815405722277181753891456010172445680608354466471382042688022475721894276175198993949025545620608917528114925753263521052667824450952781906662409727500452957621022281172455755246345491834856870222596166631765900223922134362736142779886469130561592432973839952312712301498714898103211978738325462078250082578317238579171489809549858967495688567094647756121400554257520714448949187484609994581916388365947334808903849347711410914104650160319589920942862049048061016084766588745422119256001666578188352730470009792601819758269577388046546562685185767364140467980881601993468066248607634447602254772703374418717791880231653446403556743758785910605137756473226890684067230203828995172876323853259769795133242654692710007089723253601350126695854097468903876368940318584896354850188098784994037482846087541566108655460315240201683138909107309558600013248786730404918399938253883700163707775341534117192601371178060591219912809394834650981351400473200332223791414364962978883157246867313084495578698397699405560862764873509007150382844848538241344762413033414898678116425620008645085062878529408854992868417168926442648116541798254681858325052994818412564352006772361473633627270552100508110120916671313575184860156641733207261425659955712919720004720375217726782174265321026523862324255037323591941017800144247189556532856680075870228460452773299962787581551620451289510873733792484814465358234780667086334296957618586114498612578536971986989492101053934165846983924065560017774658559054047072891916833137020600359897159771584079386431021688471091256341327190884514075653878331597562537353872412186275997111627274522159460657256421334312288854902080876029801701634867629769845092971344024522187510442343958477935604168554975524587323948)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [51428270728506546939852261661165531555613304460777001400583020,37635699906023689306999,421300393342020040940538550870178755126270334964639052159647138802,1938372659728917572804487136335666273666038,5122697613074854134729302337431475512703484746466681780708063762596863]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 145914133801886584293842363198717990043611739614601183156864627065520583063656806734444331886317467035326068740830431977167087478072073602898782674943986256296275548556719204475755925601341738184908247372581642393491332532258187374489514304687070797871408182892141890827124434511324798225936931287468140029589457344332329050492029673542788323793569830811185226804639573141274901787061700532550057511944459452600200360327664668323321940481227305042311697204059359592853186881433692735822691036540647973692006859434157124604797117216163807532568527090508480395226789838087460850954733252654868792656356909573529358318493997753832057988762229034769840587871730698459822414896906006343538781203509095017430760765422567521776761140516243955776483570642959720865116827867349266966995535334907458654238214086077119878801712478941141914496833667063979149907732642800044876284938684646998986187527432885878197521792752064065675135951097214329094954806176893396999951191370039588069995293181326391618407912327034749729514583937909394822045886660526148948974719346032300808986569190856633073095351134868669772274379513631115780277594172621817411336713512478722026218597125710083891139841156071076533348072246090560435287813947485918997462888653531467044569834083443765477072099541128309814481762311540530480555624406417883045202714521032156413105716579893300983630781365235643486260298940964805158222038916498724104229481427468244446538425290100278702665469710576423000094504481581419422560578771316096530114385747706523259715261239826827718296477267751353363157408150639644324196092825695159787367293158820780768467904663363895085679960050658628069682711132515387670200727178557482832958529572159319210143830120311803754058717681711249094624227539183798473935735338873461484751613433057463447812587921562617057496009873599523638696744717546543003735510516994655553654833937568946041507974231187332695980953216947514255973293757731436642312422219839216150926427355602264737803093108155624347938856502238614960279423225869773580371151214209798048154096249918024321896539491142580041830741756654185087743903870674595341448953862616269265402974098006926218094008331283994315358354318772116914001448485588093796035144655387926076178263409288822507103962296101181352408238582592143510903971999835391650685819278611802692059387692092553212957131101790388488666185598837711427660739602813516842984947308783070129892092626750326530734266018156080827653311113910434848763349600978676795493962697923549934290808849526855110083167105386851032734195567749143949593717443465955142764769119182095934885206337666899441078198323871813733809009851037557366139991193990007567152607550204988675188442332459613353361722659385443720921339538545263530152870275981309)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [51428270671633305778852513550409793090799656945101784947803509,51227158216814392916647875116363747394232924405924212840514939,22717160465124173262914251029005697,5709671412660369945128371881421107092804748674,139266049435830238636962399120638463878087103654877807639861749006087839672024208983377303,252563705030931375094062653500244280731,275160580959274942571667651546674283933,186110175173188093503629054150590842272,1694941262541308962786281085065467314455156293475268378921342417093471899551020702315156260323,10152016792685450549080419155935330692615769586769776526823,103905090405461923445593408470176711207327059918112412963878278143127919961914165805575311409851844085,7552979184258013375332149917783245578523225871976911324671]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 109191378586986160026332742061305822257972380313828271703291070527201854737999322930898204936867749222994246801662115493082541911893164954191423676599274293272954130631750307796298301382125714048496255939959079952533100416934865967402025043432200967998775360629024625469842226809772857838297800804394905155442839416170561860565303748924520556484479678720937068689775559582813516471940466877366262978236217878445413447524733730995657717429854343893585218250365633856412831334544487130601388772473844236251279850255142174921841385508397096556129298608295855202376977966377253003645934781043901274625721641816521782949298805576176185655930695738871811511317906388646279453751521111180132057943735920031743646919444326864091098386675774669526161071278827561504686598186322974508979905953630736853731630589875484459827460714055348244560353700342235605383182308049647371377921106139741936439616016916620595858173428765690102303501812309973658427011235825388851888287525671874662040499974391173173988366555064689750514747994804427694699310620476567965029253266974430962431326615110371657863379417267361919482494738199945368907779947316657553392963966999240091899384921152309796030302843292455030881598800390404788805531725250922108191561674230809625958242112341822595410270518929988590945637730936918263495364621535135531304250927224869860758892759812066330709403620940837530644971437527492710174430472557730402347555988919904940697536171544468127159663943021637392211827715034782601034124127784846692457222996914121144607438627506450077162568261688783546583697177886169039790331916713950967448794821418258593899031651303830574866073834595863930977936405293152897197392941778214296723211767982263610837043020550504546979099918966014537524853109137925688367732113124836774687669508301714119426246580591456694797933998388247225541492133427845686515759472819603869348828531971570122511959885083297247505260562924914188946800416187684634137988910161632028319709446262460954878626845536158552143482806271548685169919784705112232632493864362908060563091622820570538596589773625975955846373408540049937983404251660610585397355951510837161287707270275890749580850316792111325502468741791296741304712380060822925959837534229895847325573347555947459353606190387178038253228522842218583385501387172591797269683392705896393036942843610611596794442664633738316199650769496891433839201740962691315959903225931509235065295932634937897998379031756019570829303722261891093924570851705836523180306355396612140130688986123520611909570773961408350525032017777852118122947520185541020755827546589019843987241466617069102506759091481372480871862236788372145774168861412065750194439116097111380411175165438873987438351647645237875411962558757744269245120580358715587451613167822186468958086877865984660935030149485268541374772)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3367337155829680722567013484068,3763488852275532122107911194322,1290433822012900016867660868909503774344994,6277865072220862521789381093374591282170426362433936738297,1328611916459529434739632787980004184705023]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 355757020679584099912234440814520143169232330913263339454130099647633929904557345958367854623986613808641733862909768476728963682783169496001233214945570990004225706650511718889604604142288387461857660415687100701556711692851435649148883612239479996406865748201042873879573434088936579184996833611523595176392714412057803748686550279514187493314538591526961115342298090583660467831731233887827782341087418242037937963672179869518217350492420875840867311065873567050115991197572673038744888530392168436140615791461423068037108197651832430663473010853716642622980834752722665826800454864617230356303963274183759635558949202547582843367667490661539317572967280851217243808763866151521134488251861884260081371408788348530950169115343196750029397625818465249727643223786541637772824615285001609932887614604491185912658131790552692693114314514683316239941967013881861293888671849447475321048785592937277995609701615407857875855769382714069906155290794236546970291080651831004840685653635530513151771846116840383309510057215250517641050611383236711096505399209230794168215560397863569887448073242005648921473163978693375126850048849768073385956748245216356785281048760883900141516479476375341785956032275358092751236505971906616884609545136593595751143384998739996202454225874407859718693794519339949304089861966520855972312997402012693123123217433899305119275435003607861021294839242224897566966018461397110159273601549237045875583057597942110789418113914449466610237731201172344891603408556278843563247926371981442457693547362177113672958468646962761041811200095185165327365370802809200407757177895643857819948089536150145199353697971864305939651418325986355025370471400218256418013622700595757431104502755788644761209462300951452708914423855767774561559658254878746658804707830396656050627213174370313644600656036842188166125964959802263737585047351991847228418233329941494489595025653737338914773902820876531838807706897182097822153655076231355073276648070813768160484493202209829856496471864566331833036647058067003620959220731448809948462526993037953775620020968963751998954303723618240912100191942877733028098071782320801016756678645244523058262171654885685815197901312504181879511634415550547186387141546199853758145350960436115545081611937065163798629033667432997842623835024947478804802324761331443499564227151015200480714528467197016000226846233605559546455746463500512488821823590710738242856552348851830574252783796945868214519775142149277938158041646734685424331918971601406732288619116417254791372522808550072308933547121551434813942976678556135279375865915787295309962704473076467394985641021577246475857214129276241225608797567495870249238199429743752850774134250868460324628620858073264436391506510233864414956417155231748181775170130351709)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2525669720331399946787579742213,82219102181575714654420208511126736847451820836871,2254113484646190218856530814700524784470029,763336834181757953591670166924866068070917969902225425,3621195402294609938,327668424525844,261151591571659518334748693,36602664210315654481945,281711595204945775912863772,3050424501049752422387882280989,696981374021653712680776576962610640603166,332092512815136,6253255347079533768005104260761788077880590180611237791782,37192869922289237248040,37192617700917553023018,85080409565402373451433240510618978348,25477232093217512236695173716691026,6253255345617897787121300293669973394151747745174906128540,33208084960996975364267,3437789811860597550020850246670932244790953173249180712473909761853642,35569466310229545765067,20771713130459698934467073844201678,763325141053257267068741325910145003071108628181600586,3773352469772257303688146209099,696981373615767782922593417164850371119437,51226667791301819207424499032611280975328400223412626884315574,419648862644433228085607937359302278755429782444144926663306037738,51428270710546517667903069919629260747092218919702319289780719,8544974934161579505356282668415457606867169720098513646286394934817257266689257890199120525543935]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 79232887509738991515691228284321944395636864390740461632217108191271398597652449531639366887393671524004396940272631152483845908745605298393589117384522367740069287943209624258992352627731908667625776207497456442639217952303975156041153844735246753785918454941305694094129438029132672449970033645918468783137154998703684263590985376485393523327752761107134492641259838003281733303429362521142075758229829776094852659059969711972311932665103021690418159213643679004779543659219520916690089702791706450009915438006843213031913541768961151059844431306633855196075399745272482298759018285767706376302285730468726134810426488430281247082190780831469170065975905979063594463339392679053083417737669493522552079957366207321924210496080680317992528617546939965378103019363684947734092163073227636687180869533285624757957190644232721295703564189605559722690829510142278456750083162599103945654647693232319321297337405213146928601187309477355180627708182032289566175382828680586743781859674185476855220672169910834917828832767048520732465746487992724244804091525697257973015127150835749670769365046435591433324260525434210104254612414368320595169871747445840937660020865362248219839548463462590208795746484142022906120542974016233338442328356177278941010527114127523931909434191101231566520838627742716283481414038177751121226766981106381723722157559326115830786549331774577620940162138574652732466419417323946129894366433921264019421609042873201435190434197850686823444837601196692421246931594463430277434784216662644894580070971067441427255751915481210720105487476104544117878654464714310678112854885520531394443311534506160533215478837778615205640468705181307619734736052445698189955397222520962001449565646982597403357250415238478014395012987670923877451580649844935118382211444252706324704817613711694420963812546053628581764835109981656934242402941912210267565558505558851548922770403271881955894775101341047083410796280519759378932412689048224429286371298553633278117530306995315898507198521765360516909065786520309623888285697149437418080058472504125430777689686713326113211714008443558263635626044254943050484128377223404295640968201108526757424227379464133906288560173255607573794727391497278874829655814730193235932699294047278561872941528652337934603707528333529270129955415950295764317648385459852632659362285426480464635803582901107178026116849462949814276014503741449677852679916257474420898421551278794299492890361641620151697728725874690092511604181244628081887877940606864112674605168194948660870100808558883218015150176179366516644937292775817342636742511366616106401876753575592224475243513685646496119591888053973909135265574154660754974654434876571451800752128945695099100650325658956020795507225133959221218619673105527130763210873057289780370391679041667544324333484402950569856256307521378592807510905047431479292214106407668)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [6253255345617897814353861534660829664488972149099986340534,1388480343036021192785715721248767862262460,460792502717740967343929578837082247710287250675207918991998110424,236971303337042981392009945,30506893262560675186602127021329114,30506893262560675186564740404759260,9679220397536312097135555729429493226524822237,2476177490852416044204969446111,35434121952,464029343238881,464016995142370,36011575443127452584677,295006827147071980487461607,3909313615108524778,3909335605877951213,3909313611885726448,295010368921859365391846131,3909388382436477686,3909388382434511609,3909388385120897788,481642735684349,3909335605878344448,4017487970317323010,4017421996933466885,2720464469087767304,543190959213322,3909313615106951948,3909335605876378383,3549128999011896081,30108635386924524423956,631631205834612060355015255771366119885590,327677014592280,5932629854014980367708856075780235526710676251,538792912636701,464029343173406,538793987558175,4197618765567118114,3909388381899213603,3909388382436084517,3909388378676415271,295010370038993982719675176,295010370147111172987046697,261158675986180504375544618,309521317409705596817263403,253900693057180352771148588,551988125059886,309521021829358071515532079,393660598143792,2792522055609633586,26861179837989486840629,340889142709046,2720464469087963960,2720363298985626427,297428516934245598341319484,3404994014356589375,4629973125887445826,3404994014357375813,4629964329794423624,4629973128034929482,2900529283439938381,2900529283439545168,2900529283440003923,4630107279459371860,2900458905568955223,2900458905568562009,2900458905031953244,3332927624225508190,3332804475701971807,3404862069740030818,3333066162691525476,2416674169685748197033971174247,3333066177724304233,3333066162690607979,3332927624226425710,49016220629310168929562970125807442115618313112715148002773876,3441027209422130037,4629977526081440632,20284846014734398791044142944177019,3404862071350643582,3404994014357572481,3404862071351430020,2900458905568824198,4017487970315488137,2792522048093440908,3441091004450425741,2720464454055381904,2792359320372530067,1862040760768021310176846826391,3440890868369673114,4629977526083013533,4629977527155182496,4629977523933957026,4017487967631133604,543192569826213,543192570940326,551988661930920,543220756859817,3441027209423047596,222465965343991384744151981,261155133346521670568659886,261155133526670053709990831,295005647204097173703248816,27747218096864454396849,295005056800169633320160178,8729741199065449174048458099985897364916711645037893143477,37783111678449780804534,309521317409705588227328951,229723652944902799149255608,20771604159083880686265386021047227,309517479982482315373726652,309521907705524752689810365,309521907705524744099875774,309517775202462693835426751,309517775202445088764480448,309517775130387494726552513,37783219778036588039106,309521907741557939702287299,309521907741557948292221892,309513052187373504032689093,309513052259448690256661446,309513052259448694551628743,309513052259431098070617032,309512757039468324679863241,4269898481625091018,3405128185109564363,3405128180814597068,3441165773926583245,212794558642941571084340174,265991427100947728428846031,251482546378114711788473296,268409573888073368427514833,262354761052225871796816854,30108635455098540706776,267204780931709796950395867,267204780931648221076179934,30108635455098540313568,552017923558369,552013628591074,552017923623907,4269929250501970916,4305958048057805798,4630221644776754151,4269863279804304361,286545526587043738820201453,4269924866682538990,286549955228785299640732657,286549955228758911361666036,2540322667446684661,3693261792425298934,3188794843963345912,2179001769039697793960267762683,2468265085219916797,3765328176920939519]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 959937288467523969984640769057140557262807754183589212356821813600537242611705263132416147303417012090995510179027625031484189857914171727975284636014503337571161657379386541050564491139428868712801436013236691530354633590028498329800070296116615815306250688226873880478851213381291212198072707400521345119655850100236492122664194948164661296342733462258542729292915684954449075304269081061097124060910221840090391248217511311128495844812078750133045258730669329000914635537064318978060970395317369599052386764477506480496284104834832284466487627366716419520065623520618046966076911413622792359149492655218550101149490186383213290458704913579758889941740605532104684940087202195623738018859340264040952758672580136887039686008249092054589680787631668406754322025046810449555786355466860720726866322427812349612792094828997453089094335778743215846968976014884045775943250191140242365942886425825141471778607463437308760466896498856695926039771770183501139885826151949752319743642376609457932058326377275677930942790705629206982536545258082784614982067692848455072994009379240884591290993916351530088884557610116194831543973308029496478881643514869396930031288272213157977673184494196887038453138029411039173393827546900013792832505602454215760126274060899641333752646584385114985906653552059238978406700196654665220568414342501229105900322824949261851160300618983608997865135654756966151911900782760648824303000723195025862715890441669551000152411949057666979537627005215694294712866878710238671219481405912713696863603683079435162923984737355830771684336305160732285639679364104972684511376010780540521608462370173875744778165656219939348904110909712474857737239831166490244354797387457908279081407967439221675444839732324185257981371266641267642259429527257286147766090263391811489032793213435102524908825032741491506941682871937969762534340731960243451233421631239261986209570170785316798962851434663243028551542750558315022927132570540864009102635453457040113100202536666518076673023117919396298882394291637067037695037388524897370933366699485602171027084962972008518109168658271043434891125838013719667591483453086026638938250328185185514195640683473809756811878576106941752619678617020198912699694873710481568706771911762296193267890739307882591026284969427885845137688215253068741360994302866651016643115112751454281710502543583118273069935430844488002351900499431604874606142084873306206048497122152581280969836290395982308931820734953270257477301861359723651990342366516545922044674468602369255279164841760474394751559681630646836248075567681730176254646876201232812894115579314400532068833086047728935902374736631769429315020297068385062486981906777879867594097506758717410270568849731015108655480602012224115485747716857095635182998538547105612908443597956221753606068245888363944118960672582666357891160651145455629919894279406419308522298342734506664858565633658162865864857330764794946208303438354541683570596414089258513058289810596231850381146008707940445105241330685182119670074652861401794746257325040563351195279366705177993371159658852789362195463181803019284506953288968788130704829502342687499534668655430991904217842286784959296239816381925094819048641063875504964081970148168173659360266137591869818315972522435078966705562386092734876896210124127422492854420950266805595321921484045911906901234544023385)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [3765255598414253056,3765220414042164226,3765255604856704005,2139341748600321390945778551817,3693261764239576075,2900458905031691278,24794892297952102763536,24794892297952102501394,24795396701117885107220,24795396632935279283223,281713661005989281802800154,280502669871779273676966939,309520136601859309996362780,251482546053851139497544733,251482546378114710714731550,280502669871783671723478047,30107626648766975495201,223678138114762764062608420,280501489100014571170843685,268413411711666180753935398,297427631382417280946883623,297428516826132819005361192,3981663682461060138,3981663689977646124,3981663682459225134,3981663689977252912,3981663689975417906,3945494157615582260,4017692487531318326,4017692479480089656,4017692487533481018,4017692479478254652,4017692487533153342,2535564777426914143719394921535,268409573888082166668020800,268409573779986977370623041,4143764709392567362,34386910944130993802310,4143764709393026119,214005550966207418919865418,33945342142012089977932,3134881389465750606,230931693140550125918080081,3711348761387060306,269622632606906276981492821,269622632606972247679159384,309520136673969689182358617,309520136673916904034290778,3711348761386601563,3441091002302942300,3152834207538498654,3729294959841922143,2416695927988831702742238645344,267204780931709796948560995,228505427714204695943629928,30506893262559937046592414670408810,262354761052225875018042479,262351219097215336421575796,538793986378869,3981454772028722295,3981632903649840249,3981454775249947770,3981454775251782781,538793985330302,262354761052225875019615363,262354761052221473750305928,262354760872077488655486093,538792911588495,538783247912080,327677015379090,327677014461588,327661982076054,340888605838487,3981659298641628312,3981632903651675290,3981393199377566876,3981659301863247005,3981632903652068511,3981632896133647521,4017696910007618722,3981632896135482532,3981659311526530213,3909309213839215784,30506893262559937262784987995098282,3909335605341080749,3909388385120832688,3909388385120439475,3909388381897641142,3981659314748148919,4629946733313412282,4629973121592478908,4629977519638990015,4629964325499456706,3909335605339507908,3909335602118282438,3909388385118866633,3765255604858539212,3765464512067816654,3765460114021305552,3765460118317059282,3765460114019470548,32173914188804359441623,4197726519855434969,4197862859297279195,4197832090420268252,4197832096861146333,4197814485347749086,4197862857148484832,4197862859295968482,4197726517706640612,4197726519854124262,4269924875272473831,4197788097068682472,4197814501453876457,543207871761642,543207871958251,543220755549420,543220756663533,194651372189866627919564018,3909531332636331251,3441165780369034484,3333035376365030646,3333035376365948152,4630107283754339577,4630120480041356538,265991427100934532141829371,2476107382894164710101504380159,2900529283439807744,3333052994590625025,2900379739120749828,2900458903957949703,3441156977833561352,3296966987800661258,2468265085220179211,2468130931916426510,3693384924576107792,393660597947665,402469307436306,309520136673969680592424211,309519841453954130643537172,302267467199971058545216789,37783183744840985627926,3044796222643260695,4215751927169207576,288967807336567059718393113,3188920201175387419,3044734620731460893,3188920201173814559,3188920188288912673,3765464516362784035,3765464505623530789,3765442532841114918,3765464516363570472,3765464512065981738,3765398552374168875,3765464516360949037,4269872090124406062,4305962468384460079,4017666091199188273,4017666091201023283,4017688109082430772,4017648513778928949,4017666099254086967,4017666099254414649,4017666088514833723,4017666099252251965,4017630922664791358,3585298547746295103,3188858635233545536,144901349133823219849134191889670360388,3188933395314920774,3441156982128528711,3188933382428446025,3441165778221550922,3441152570391809356,3729418120178453838,4161763684406021456,35274102256442300452177,3441134978205764947,3441134961561652565,4305931677227502934,3441134961562570072,4305949251964783962,4305958076243987803,4305958061211143516,4305826106662473053,3729365358919306590,4305896475406650720,215211524550189711525498212,1584734937823747352389596237160,297427630913880183925656938,288960574339203587943452014,309521021829217317921049969,2535586537648440792181857602932,2188929472002606168336065121654,227302258882196275537268089,261155132968157723046759802,279293744088092273029696892,19797097653767791632988659221417342,227299897410698060177755522,227304324917506126621855109,30993413601521029019040277572734343,261153657138559822728285579,295011993460532464421457293,178940503226575527728795025,215210638998255837792587157,222468621639056406016052632,2139341748600753815682359774620,2139339328978659500904604519840,261148049256180663871884708,1584749446704686358186202910120,280502668286327467560160684,166828499292906827820227497280958909869,12982267469818657986979681966968239,2060181287704068120257170525617,1676988604602991792820275881153107396808116,17526062023222714032383129681841590,261158970233207414619786681,1733309505859761724858858753468,2139414284445529079530338078141,14929438187508089520926071361916352,2179035627817570763241108295107,2535596211121753634608466644422,1393962747637560196879402538445858148470217,89522149609363977548141908797074326524024869801420,10927996778486813665544665420487631814464556494,295009779653006064391704016,646567599135589226004253774973455676843255397125377491,2188940354106518711008780504535,709458572217803307652393441052215052695429424863432153,267204928253599367701548508,571738715348881167390413556215884902469227364806479325,32470161141624292920799,295010370038774063212285410,19797810808792143845019493331160549,28041321078955369516521,287757109908769475543453164,20771623968550035493797628031815150,2535598631334360073257549319664,2535603468218824695829374127601,562780440661333624909834916965971445718860011980377592,1712162325741513347121161952676801014351851295011905301069718631140861,243022574398030506289155583]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 4069041462886974553933976806760974014265870122214189029391048566536368837786400374983315037276461880002669289486195852406170187894401178080445542300314653179305578254626417739387026614977263238821986392704132417793096988698207700215622294157486542977540482500513423290274898304867488832119745689811996843305362147114049627292491389384168254861020693039838637553970364944024279865065396405612409456642825976664573656032973388142233151422862087785502519584555523225819310078049887893825680860840860782148070454187399129477820122126696463044024432755104013077936625788811085762856655184376313703358725174881780120949314546166249068303719121752087763282448495797086464497860658543366365687829241821370716537218185521409874541969844384333919079475914232822758008621332858306783327316250936800693550255536100772322722090235557427169942760569132862479955933317443276582437951539734550522873863905898947976566236341843310242973896530527440492605103336758706564945342352263330084320483740070128048156491190995497512467126963015139082134810308392009578515881492817804561589700330217794763235442292502558262835919383480411549661596290951138340653003980564413387756106031190687056678781476479697940762936317255416236661978019852639122631122123180017360919603251726950730444717978253959515715818565189357060221736102257013896452720347688388629486340740084254055664325600284965458290764035281208973515909635115697131654662161392649915004902378577278445990772256095673272039011657754428456941991236657809749001179488118293210369479784707820125042902922069370497612318060021512580387181572018153314562749897756212065644571854181115790666797911978967291223349080494798134178980937941772961951318118354451108232021547050714984765211313656576770153795591498829353380607152447985595291665809647566431910628208441164667528932017388886195790668809069688280655697493188291180872768852975024937364562042634891859173055503378840579654762695138859477390551892248793935467001091032010486667773823676963009563137683036960566326485176953205004759778591558232385062768917566936869116098774365942279332328874381815344477454446624887344704233412426359597720156255053538716448278570527867300092824273241308302048800967936941524994287299263076185243325135054160070131045237385570977264815797686847367367914908857665740786876007782670399785282071619650923747522976904003236661059548301599405204913463533294942682565992808177312450968550741494368942721818036101553619005121620822459096841657242980877724242656337770174472647938760528948919280372718687255430231495472536902998104056284658680992350367238576021452202589408042091137796635511496560000626872229056774332193171303306785877953371924177836293262310761632256245777532035704948949290427362172817634815585066427345839550344846273115361856236969658516950067377822948438840605310739430765271700009032638494942715745398973157417477571958945917771073052509373382542480471239519355775863370290572261482074252845096865793207776704364482294373462617072648730204040178023177376044405360491719242086981736787661619408621849783922536402982420305515458333256576381638230527374960574170374638159808048877125049656185594861172092410370485473669530540967302323540927761660147480496395330009173633380895704012911047128325407430492766910265752903051011951335943918527998117983697702701194061936560419252184543863181203779793070335608332057351416109090001434461869182686869915228117097042640698383018622581204143510166174751658752745042518636850692906660479321687306264204675158821700696842916469393057898171324805912761960496025429448773337946228351115556402424520033128198206468242014077807642189532723283419957876092727525658645315012557383070479617388383216501872855927454841518577181684920270071155922685)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [193440528647535644902182402,295010368723722972020100613,288967954964510066754932230,1393954106114065040293544507804626042179082,170161143768267149908631502665356955150,2367204931050850553443844574735,35273904049691459276304,2416681420877915364313713790481,7181498817692232650936336697422451404679597587,25476598186909184560250470242635285,210371393944979154694852122,295010370146974803480038940,30506893262560675186602127021329949,2476109802223452991498623012384,421299389471635987807390136381933804517770151274682121963981688354,34536322565486465273380,34536232504485276044838,297429992673586770173775401,2178967919116730649118830906925,4522067079435603502,34684058707055683259954,2535552680641041085551484882486,2535552680641041085551486455354,2139382852079341359376980790845,227316080436573298571631918611824430655,265991427100947724402314816,19960030464274294592935722260123214,186104982232517322365671068917446626896,208701371739604289151116393565360377426,1916577303738237712725997696316850756931155,2535567196014765604528758214231,32141826223504465509177462187239167958701966830631459496578651,1393962748205616195613820747478534190681695,4449939106989624928,20771663582629964478425108410551906,309521021757291681923485283,2198842661361722366229431209575,20771604179638571621174652308573802,18466220345254336047934232628509693877485719147,309517479477901026290978416,2535523666421370264075031694964,295012729672812405223935611,309521907543375366842175100,309517479982480116350471805,5174322827562344446777421769019103105719389822,4269801719767420543,30993413601521029019040276230557312,35273453658931121901186,78926262738714931391165184087441627951380793052805,34683860315545277484680,32617572777710674955915,25476598186909184560250469437329037,32322586938345965375120,33945288105411483815570,1039986664816476081606465686439533661015700,646567598778695631735659234354388012135230869896351567,9411546104985757577788428126313379921643622224,332092513111889,340888606003026,680641837504115213948245969921349211803483,287123064924724094276169424281807769438,281706577618392367849557855,2535598631332954807236491759458,16877005108871725987103547402506083,28558890615315806407566541313331044,3723878399419406515654096605029,28558900509164714133691718383456102,3367337155829680722555200917352,2060125674460034647933258846057,2060145021258005555851467181930,36454964027177931067245,46773628239752291816000399104712362020870610112366,74907133236054948366105050797471849638530885537649,2535528505667036074293286883186,128623563030447116226574949408160742638356799704961,571739446144317656792546198568872449159733232948137867,28558900489821163078004110933938061,309517479045548845933940623,1393950118429958826380440399029102621773715,3397021115976288838954561261463,10304702164991478653268008168607640,1393962748367885433997987246779476648939418,3783299521305050677263134085019,295012730825764712262684573,253228318989209752806616308317693300643,1862077027363117149589393526696,215211524946524076824809388,2535528504485831964019036934062,1465880603761299216141966266288,2179001769039679858728206487474,85080734153315737502369270107578585018,5002508480613271134445734015193947411979638825190993350592,3496068412215102958068530696130,85080896402660028639841881043818794949,28883300220580992939543570423107526,1366659066207492733503746379583384257023944,114633658313,696982703330590948569117677810396588462031,297427631382437072156184529,1214212565989171578701367990889923564490709,696978715159895100069745281147934830776278,5709649634589617270856109522992693976970612696,2476107376105762890976389386201,2476175091301586310109243396058,166173459780890634394043350048433983453,3733781915305984538622388883423,288967364398536516628860896,48258592220999225593826,1049896477030808308177187360739,2535528505667036210634339340260,822207279377142393703076369439114132213739,261155131941134673973366766,250273620558495683493515248,20771524928510009045533165497110513,3629320636249827126157101525936323953714348521739484844019,288967364488604090190811124,227297536119247087384547318,297428516934219192882286583,128619281042344424000567982643467833382310622547960,42388052755855836497535965285129338566886080040953,2188925842863928054217504739323,261155132914114527249059837,277818063068333778743005314008912383999]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 831966419967689342407400354115353890279192293949422228141871877460520978362429832289190675421785526453949549994267523621080151586073243271990435456456908825391070390444601187312438893929912202725821373302102570137956773029873358458076388977055247289700824176708090233270358237538474402892343635504720681144326667644349022312559568160737442244490744974800653343298691316124507515742299253193139008538320026157435462678458287886415197881220786832531225702863792383465612728027217080608084511026762506526774542223371599870674911569218330268045904609367362332840210430952784035382002946882973949378595258508351176310852571509659697334718581980716473990936843086907752358797792148343660982609632960407526746991623797241830332091102633036195207031810826820686827049840261642400455683806461059533021554217179070313521700566604040966569682150372607267835466792213234450112343040656742034591800064680710351441660512812469984390938884531891594315616293530758920365672473588013479342098028356761859751294495353616737533671500943628538248283026127511727074683983500824074600837146014036290344749497737528099331892188429315312981072694333556562750096022784100725129428498841567743679077137421725238148313130517422718975823195608527814107235097376350665542998340892336169963239439088923070848162616251292673688083411203675256160706919833055195239564278285276336681487575804850897394569123516855230827945608450825014279098742732458838693253487087366997728396021780193556569193236379801015710095317659955942906846579062107337975086483366367999245609868328418716913434809618151206131323248264061465744573731580429005775335157404381943169152484376883970170557985661928136860165058673503193828164325595708201419606231714356952881485392163402793405759577454270350149902855735663775390370060887556095164372118372863197050244453838742763243630094989317480228669777186194814682149101441242082601064068316398818002802805113481304632066579687630753254489245846510051021086105590169645211435714702590749455509455608011043505519177200220079892639314130021137566978617835705159533733712187346718647969536492679814337126258016942392187957598451061417967020763428602080360795990577139060911262718575440831760051461714659956947259150469108072848424953581754941757971479777756035990021741459676529010276918699838059734119812915343539036324259632286225758140025183999687955837020068961773993796449215370251521426983617496951144341262726807112056713515489160610487984580720111908586884861639504337390606867644124081734935180756978443134042947084344021379542970381982670231490441068859051227051074959252256025680363561245420575607887556384690531693726006777167361702219258583007683011383626158485357487761270011158650410952491446364626529140253214412450511736248943691316682855041629566070617821585781406583446428088299575121618436881696560748574627156263194567071793323274997152326789373340274094598297080798141208041264379237082714576654400753096793626341616535524130691864751655090734033146703763495145806750184574027234975313050876336098376806815718078803425349111595042778515052813086679263686701658619221476527719060031742898071104997525464794006297661107147597527151678617606028767591956052443573745166876670736465278336314775037)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [696981373615767816776353793599939138965511,233957190397734095791747765663678091272,28558900526089675608296515554824201,1393962747637243261255917841398660347645963,79291816635688313812128827081807354338762017099793,27748544975168081707646068865159199,67600160408861939957363358758071749350655874715681,93907056016441351958777575310490151561143329378361,170156112898653109205799771462936973382,2367161405736433252528250474568,170161143778169461150926210684360347722,30506011840789780536712614140760140,282921554708838226305175629,309521317247553995839918159,658863765047480833564429114803056401862737,309521907597321788165476442,1677034467512700373543152785162905922916511,27586226269962689858565979925827747,67599937363292345676968962969742933156915273420967,28883300214535773545649066701410472,28884458936084541514313764384985257,67600115796479183678860818344530793164376437608627,10393154581407842803904962705132545972922405048,227305210901653616742781114,309521317193286483294441660,302804980937319702625919282614603446889047388229870331880838811839,67600160397969580740017964897435512631586911473857,51428000841637747384219468673137797118979920604341208315515075,51428148128849754674847372281712090931610747487842817494405316,4228943425533794915289316610245,28272842459327308934719069706713865233582206944910720847051202619790250186,275159607076763946997125635692680597710,341072159919317604138189873556739100372999412485991728886529358770751192748261,170161467454786049934808116672653578476,20771663597138697861373962836726000,34536322565486463111410,170161468227340440968850270882579370228,3367337155829698736960152654071,30830530401702795198805484865245434,1862147413749195516107245573081217633112318,11195671072365865904995880461569725013209108735,178940502614059584221761793,20771663611641675229852597520716034,3050424500902124420003460174083,5709649635920062320170476981748371454514319621,3387157494051966757516339892486,5575817930838815084372297086249379895020507409,30830520495764186554722439661015315,237276609157276134076090985359933591828,2179035620733156281831045222678,3763491271455481086040643916056,2178972751277585727135343857945,3109858921119466423308212687130,29074789135630457393435,2178967913803419855137935216924,1393962748367875472442148667154574142263585,14936031068509804429885108476349568353393796472832975257178191720545120478040700113212,20771544757308350255089959535923519,5575817930838815084372297086249379895020671296,170161224363048968507995225404590805314,631635859755516906531661166519243599139140,9946818448224076266951494919852163209087471944,1307417024586530142936145744204,3486193907448872413047189721421,261155132914114519732605263,19482031696802539786576,550782973051369319460431193833084482380592537338827089,2416724948111604731999782228307,5394947059442393165497547891349067395242814453799138546005,696981373615817339214071695524770775617878,275162771528850082796306746579377606999,1285044473919315515213890987942162798760285,680645826567454999940467104643825421177187,10304702164991478365028828407681380,2535569614457565370476894114149,84416120135610192094481735622644388204,658570182937877378986816580942228696264553105737732465,3733781919438451563085982224780,2967258610044536828016937661972128233362930037698872136095,25111374200156767592056837096102144081209844183659478652473827,1584742191379025358923307438565,5122653173201867000424539874905621561781173676079649217119431361483238,3075582644391126509717451063177883597983108731326178070519559592988263897895457279]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1191661220610823269190256181655244180814002928462564014182322336096812554305096360791648373463920829767331027671055365217512543960685255870062219762563369909827201750724290477944483061815725814979823740238244666741576139434634581719612218153729769046558936111629159394895907563827422418925503433672609550880034047860800161946793291598632711876288285969224112810791202320502754433910137200770672522842751552435362344024587898224318564950604382841368905438868295591942883454150800221122907878769434832247905431291208007293004494296272855148581700183924777079796817367667802387096121180331317383053753517814640725301754062828018018772949696711154353820175843042936968147364645748477094989409042202798307512388314401900638156566741272705706712049623140059264284650826337786824966068786629728348940096521897492241228770413567239096722433706147389659892609758059930808242764172547667743442873224240782071621313989098120061625145883156197106782368215963389469712123812616457987436781345862351819231011152427458545354018885712886116472436569245316498813034488208452538818017900549713705278642843550163289560233781822108233555597413990373269847740074435728724170970864676244737882671139508205243440325715145868709445378946826872920500124547947000564307185945264774045536118913055759906450724239834420231647407728833268549821066766016164884221117356793518386796943983948181731347779160858044455301276746224125362511988885534988798740431373881538395840558945688926256547161621888842278003142361468086793534591259370885111295559225225059405099735886927785463935766999866290612471652625571719653041450340703233648608155814709591660158342303402078258846737491039857465626794091802428145469401041972856495430713160942136286730600251459336209900843810992425195576135137034314383765339759823157169692889685476969183982143456952143640159926934875251385397189808258941443670284326682776475705755131168102835456587199436270805312323647339970925149037475882209633246385433266669580301230371231568079741684527341248055922015782440726874696185836239365944537603911331312263871603996320015079451571153052129755792284833382034222011047917573676717400441081698626150452368557824553419842227125516655912970511076088503509956093263477955291423248512432982618780087790496367612764170666600335044833365156370651596055594212318786733250434777281204946445247966395619930946383705628189093136324940688257700503133124210208136881668934122219165717429248360869570723402796257496964993234560613486477023337639523306513061069694003408926556699146389726656551912467374334434164414512111139271220843729033090043973978362675887496662700410644653413531443034342273093816686581404434274720561971872917892239666133530278354535307591862052671235770470544237808808321636435592557766847341632028631791206981568299744867524165090761287185494324094884845663856493855550269166681651695444572493252642834708218673386807060384102199649684310686555557870099415199127800714362679542170541640412044538852419278534272714024307934806648707160046609374041937785546713345277631455837519321164593937780606981563756866844183790799720573511661671681492614)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3065353295917574016503091136443957082780914191234398343687,2967258610044224503246623842714816380601912691999990272520,2060145019929353439854069305878,1393934830117289168279579051821067371827751,2967258610044224595806086750308085071651138085004622877519,374186807209314543103006719584807019649926067393057699,1938453072505124126963317885601132298523556,1938453072505124126963317885601134714442661,128618745824457667289808576755010497317315386299377,42075580208581774890613528199043204348833559852533827251668697020967080946,2275885573061478121616990073008753222505459,936299162101555004074031721519976142778634689642356804488018536860973229927125990253004034543304067961855]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1214857256452238532374649227373899833617691639722813246040282381430086377132138500556394398231461647214296172904067869074848445311911813092930507680964584518574808113609507140326802969858446982980027624355634747981725576360023159433818417576396193749374859102824610667457896136071762899193748369317594933462154158345584084194345687801609801640156065067337124337364085313124740007198361698630636192967368262297074414790990237381577595219820863476854236007079310629171608114937684352148267497340604300161124046686540392792895316317145585456937109278294863232868271257871481010954088436754217277116113806400615384764407612086940375729358196469745583024172838201762003942748656934452490056874589348055870309822290112518511156674819678771110298795522719034696279340580272320741977233409490246962958653908821894992936521448808115055554804760523012204627492465654422602668028065239437481284600005940470059350918232619937188866055310167405705505887789055653287277412752661402871009235497827519755476287271036112256905038482357496357819597043899599795373609754201409743900988335569375189313393268113854163796163701861450893373661699653538115395758101143228166125032670845690288648178350047183178745236917418417176499482408710109445256315575314342817257239878072563178384655238092699186302050179902995787276851851903829363578098048153056089511910651794353864431619030207341007926558133735574479076940206780138192166692547227828843515841451133176320759019372796202156212546611719062707781751582351863280669081487666959370897378404072518117720707467410711739756876123115985025609616318721111490729926808313753543811115377822151487623185808862171207718037046625381849050007420771988259150137936756412619557888739298481471586484344915484387440026834546239005052659652722755639082610392832422277089223490470575404113216022625084433360374432458312588840292106647462553783167479948287051552068556753861845571879627130801202277776329648681106826801741335472271378387382173486340823356676627973947389586928310267225195716735655571617118702204219741161290748103345595504328461237435117072857341656614503201809371013606644421682005567686531653078288269477556645461169129254968886018037807949684418561547577118822855853649591019565830520430442950267381386823818359865815154861220402556939406875474630780313099285058569727955429116651185990025023724299200131646014118021933879032213881805237983407558119848036842817100404809351603520597583273392248598877938603992058404503149742459373496609398783782603619198392377929250986287852424547489997249138613666724260080629770626484684602793952898799802457882800804261397602471629556336990243658565871704697088231442600600351594970426064157741091329904442336124115072292036273546298078858152873971635272106196580948866692358379956265463253583887624648086192001284064561102720893)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [3367337155829680722554127012918,3773381488715303467127065400377,253228075550758770132742034468822111302,30830520495764186554687263879353689,3783299521305050683860203853147,45677100489418279187378746322244620325610408301917,680645826161727554317329862168857144087911,14246889655571775086533418863104887216424737222600401194042883382918436239,357100403880018683283395470482023656005641222758754661891060454804,3451230286053315031204413055474699713946312682688288727989581265786297,37782931523471180518843,357112656880697847148622601104026233310791171533207856713174537689,1040001951019646441104123848249766432396763,1039986664816476081606465686439533661181404,25476598186909184902532839894865385,1039986664816476110624374850135957003097592,1645370327097130478671595016044106945360046530178245352911471499968464286269232639]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 50385502402347842483912862237242291892689453851295968253807494298764555634946611517954903014613375102461361524588297329650706153379231203404082326066835001896165256776950327993499182492719021765843586458079746108417581077236376531239257344915126568601919533760906216221623606048065122776216548757854023501122790651665542074341450148416128523449429306012334742108408543688067951820264808335492436185084583178775332968642652191800410223806609323474118281461388734486471223235366807094099618090810872837419604832209973493117955022655815013414343293934748491320513416737223085975012824415708041242441647417525011774072219261109642814733214768428273983242973955112779598551836167354734842874584048253250013055449875995686847306059613858243391862521469076854120996579853825309235581024439071908622830445405432256301001073540170316919829316282719286771298208947612623738160028409550173975167821124022328612577347813669564380551997723275895313446339419355330757867451114565642208461517329523937752030399478557477883791348513042443562284383358316733767060719247358476608255814197860683104275317726704032474185077250203629617611200583470900101012758046780027563375566257670994396249856109633783933833215292643604206188147878834557110027516468827359662449382899960014334919567675496904016168628607835498032932599397423622459498152387734525966441738355481355226448138107867086061758092131697607081461552812221005473247440033398450452254154941912608655576596616260230717881304171283779400028042042088716879883022857486345256586132857872302466704184714167444515364200049946454707394277207284857466647916438310137305205450767310430764649604645093541130124729601609294828484750146992220113120050755712362698450875714164664907467729072602173271533933947821731538740829968665727516288495624953807788602544498738536866842872236443855636101814307613773012173631675792418413369896485116109245700610383736287709458220979112817229577372600334182434466297103254279213717437900689010990855077854363827240228658538019150728831539278348039409784549024221184773741015849898195135801104781085498517535142198598632374285512569088775456203317620410373911878833824592776869111108656861269365428845530537832107574806606959183941968903318790699403792847460223179659570952808647332482577540255525889233902492766259868818777049389480506006456427747791739361084980371211287121705226444796181443783863127649514448447921588985606525697022673907668176817408712615976172106802047743793904641207407161235325234556469642596398076480482578500301790169859963760955424669531134383265870623366078398349406839676447859276924490263033505710974889508539928578038233274835668027710057190798589038506788437059414592807953395952396389812446790399797715106503207188808408399159057846974597312234107369928080156104237624718527185664703028330401843782786117774524040395008731947282452)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1339510256959229231974047556741453926684216,481943688974333394302168510047302749691130293418120798,386162717893304463731209066959286500606743988413060808,205712377447684237191973877489858637490662575366197328463578715858,28188894899585663489769,10494903652484362465288347914964763421594252812635704055533,253228318989209752806562236530836002607,696981374021653709051194906774752925767510,28558900489821163078034898870523799,166465043884472956749677788624323099157587013176048822758452626848896298440649,4536560987770240335283810207084499990531117712337692710859,9317947077099359822072460468102788258257320684449398446031,421286129314605985796290252193409160391293249153793402896181024725,62172751127713858537906606986946410970625936596842459845029891141723089538108274283829226,5321198706521121679473226807296889449443197150264423798782,33752078799144942454433687227095039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 119144615510202955444448874069499035578885337165065944772622729846508722485519214100877381481359732235658290227173970667836756009597381594717069728776423135072205507041124723732693387551237218127463947900234232575641679367606589021868625584064155808190645419431749903153163873233513565633059419500483759781529211311399862655141602141620302664546007507673795419613877696665468754260253968748542493208850894028043144882057606402318352948478269617023979021738346727872841216283142032229036239853568060771552242390259269222551497621619527108284147237074864103693150491475666082757891185240619330977914546950151478154979629888253954516984088477290570289585919333891366740970825237347326734488591339287935590776213233595618379031913171258555115979567049784423115878333107404121972058856743405360208245987883835887003182459897124628806594110149291173768574358443651990817427933828217989604056727111855802446581282965889995779193090337658308349243521974327974338633783547700389897649120448963209270458545679795778017707392966311140153368930527139204324388345916250908852213240060892680205364234107914319987696557280463162417974486854907641815432237638098230048589889849552263211851271748282867289482409006319067288166517681465253995667803687202679252473986168393884884538307652691235731118496733502548044139927140676667831588353389999297048423615084683378083846396043233685765722723507989871757423662320364880588659952818874260334731100327191403291121018866784206332097729942425627428229415829757869066223252135433105236235805133021638538553044654595027680364542854305468960326872426984540600254941555489056676715293985680855344205113381479496686836442767184878924640348223907024637495670941673848161240713225967921622836423880537839729908800512178696755753985064553685969670635686341508612139250853189382704969517227871737083979551867721647012179275530730438397948051875308467449559726752060510631649318498642009102245823092197781183310158063967527099998410631945445554912472380928440942513733890279759378884609798562451688093552820817115035770925280672491983251780173199183130326867406440252458296424198047412829663923908172284227206842411570747128376784722899594677245081863797276810539765755059722981616619037798149339145014403766964490616308511792610321173811107925075834928338591686442383814487707846241675463337420808783588866508348856490377241664345619763125451577575493454365468389000019368262141646577892393772734180937977902647134237479695760695298546252433351619220631432133028726968341696072687927729997929805434321566991988259720722660197295722270246682095357646567408028199758101864369533621650016400660717893258055315401069256356319665116488298994649669568652055057012638113524618687024837535024235811793384124945494403284085309252238710498817727726024472149797516933880490008454362233758266472869230545244881466160199749289293720444108101201)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [18824235340775347997534425465772072,265995558306801545015482424,2139398573428091102713608951939,2139382853850444941256790136971,19797771156017880778713777266514125,295005056259517751550957834,45677323578559965141163634306257077803858019146172,4697631726975778534851528462683938960841110842125040098261869137259739492307544552337498001206285111415724543]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 41083430900116708295842325722283239959755266044110242735100715600774153335924866279326159830468524370942106818826810230038332473147191668592148718326278011987223491736431584699392014415243123008264818303793115387476105911468355201621391985767605954321833984374072292093011718331854610435617171112317320936289742603808063015258508614779320101720155130653656219311525286381828209099615019694026123787141783070712114534608720823759407904667065340227847116337791949647721967259208783801381256751402036473134319570137890251829597787918290982561359002764940338988993946613188567637601089720092984628934885233166762521409771970684400830642399138762137946861354532602319849159221026872375977142625307936003538759496957898151598180017166751024801217803979927495145578144850613844808459786521408667080661591296518977274328785375667988426600342130052144265442250341123533444669228501077109147088851621330151948537032004958286474122053884414777306669704473969839170000002212545171034357049272332173761490679260494272374120774934224257894062273241593219545344994572106773195383584089210842172388830327263541934479407060600126479270490623274578571333968740924374051048032734570960673994163288593924697472697293691452578939742197518667949876337634679062890456953314446111366736194852590488386358367750113416298648991167949870016938526859097905945870688724814642012388590451450662559950583902236872466159489242273253759709908088860156353420347015932206485276605756272302696719664503621143608252471054514072533131119065692582070165051320850002563266613221362581550004477810131414295565379979463568708738967468441133700869710398063945908168911051464578855240801948425040580017724917320723432160592832730666636874330940138213766483706502128153014358761756600279615790092550535997101524131891673657277187137471428579536414675452273409241446640223273714427202091848764707615982763888612578080801913268352286476841292392068332112616205245009932706671138722977240374515139506836949537964670970879569137865427182559618077404019363333246154475942129426366610846422265065708403783076512320695028060893781016073314663393392062579192558044168933840361384034379152185866353032051217388614816414849955560348174941605768243924674446305710793019524966110252725837920492057813733986244880229800938863534650059344140298405309693884659831491514115923910302815624911270179546991649210516443540766266119850355039744314177843023241387401893731172069193836488384400925447605607865279295962750457261586714229211364741717549613121983330657157977292244777600176619428383106826588598687078555108277037051684073825019857205604060693587711801684715764941941985651318679852374134371118000071218297086886433061136493655327577213231573172121619752881663753351793619373148470018286110273524130808638758960844301990550646869345992179707138720630514704502610952579587964)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [45677100489434894861923848054372830308377467214406,5174360963117194696409208404110017364249696902,5174360963117194696409208404110017366665616007,20771326816993160454655685795011267,1951196625802976387225718545188,20771009826963143520249523743808305,277818063226809448945831058095985023799,680641837828663489052670360903226650942271,680645826161658229671144861691998114569095,45677100489436888703917525428182186018967887731633,680641838234242345602581349947332250065845,3828519785420864911344903327543686997801110942099993446083727660080069,8144330665506707456592856170044550362801360779273779315263431709928686492209927372841894118087674,196317581422585424227743557184397628170252676814804882784985511693794454985727]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 245721509734200063549529336865144225250520364888083176892744871826257763814028656548124431765720346193702346437744309653873389224192409606902118733541478089970151531537884075447936933114225313182713847842749505440526382523193089377867144616010019689976281245299312130752973355003592075342931374625500500339261618130509158316798437190343515281194346505866804718695148298867297058326785602813567426642708122080147575868770132960253818357625949699764570405252734055289290739385914208222122094144884903522463070597247037612987536378159924291556912934723302464436060303280499608253473681529079176552040542722467349204756456102885534086791050025731731828801043227753667837391261570487491690511919713586027386642240213803556849226272125412320352514542484038512326722097801482035032987840467735512218495502988588874850301447442314898635585945309391737356792116824213345962989290294924744543384123502195231684269836028603196318234267338308248125221720769110873741106809539938203451511109733031672018943880997265233269844110269202245912949064670541502886803188915621588142750372161795332755535064266718241569012160980004622101385930348189095357496340341548450744583134836040883124615340766801969524742496472211063439122407211999565228017520409591729367942486842247306249279647164701524803250937043438765889176117108736140684501263946630563255315103151229657539733257391791387244558149542228109519869630507518842758626338482347608870711454010514245249778356129814508136293548544384289299198470803857143989225638165074881296208012811605539328156971424766282653040988770640618268361991990276094877048402854579025421257130161841438787971286277438174532794481554883029248494605660647342288600321477807576346506105942846998136080639217536639181963811175347437048066264677205484304585160062614329065448537696360943403365379924092352305704550654538008870985245798107354709386567552752877420839247203390787089404592965919777376124994598472571575220018009903012395542887815855374707260121558984081049247193804197288027916099005124555150503899651786011834044510370445012264630507303930873580992191681779687549955581154353743960498279552258829509951868026463121170200762375734539881448488490133521456010871331093493640780281430383791719737573354066156417256575976380271734757346583427572528670025397506698624522038625417538115368648004256904823904091491939628116263404373496029847698678297711414313391009243973756293833075366437860237788306880045992510760769680185629373172262819104625973404530512426468907560033969479251844831781041521503439592108231288652725962113452853702989497084549295005493015746100195157816723262467305446064564004858441501192034884534274264660591204627198315861189567858857903048110672405029693494590697582345664273233507909927057045502552557155409782645700159315357210443950359593143363704216621755433)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [261145687928841642823146619,5575817930837192283615569619414626502175022532,658573469800099810982558745109952646862038377635306969,2535567191292615268062612577758,79292128873345675868336752035053053748639297232357,2179028370720229602599917739500,204710522943594356702487325914293525998,42186439476367408811444450151375772823856770958016500073012225559513980406,12982128803609296297551719360388601,1254225640269796977142706332525150819408179811758792191]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 4326174152400983288177256071295538760729287446063366433098978663737692521452335729216294503138316059704374775745459432670269149979748147113985435600595851676825886842952827878853642627725312453011407835291384642517573647913238754781617342017232092894111034146703374044373546191291664585252309209900938586443541608295996009005986122590759348762584691113153071448352695743816698852433988330281134128569357570187324524429379806450783385092634165564125586107159027394953166056389299966142809151165908936327494033797264916779104433177425413837293009362936101033698008486352449984167498539980892622403320808681790351604554498989814236521726041107338566357872325999983270145884312964844081974184386455448355770303664672552482438068710729823341541863985300098406430980849190298714510727230634998403080250270055215346241907742560280181333953746422111900697047949421001855325659394710181009916194443616424065867429746135675901526484667602716181053314749845004707418272560542556891425877556678259545686374081874145185933300625025601775488754690079617762213640133119666017262556342207087074177839045525409795569510719509714254785686509275879784888659979807279963349351301404830948750936888270269586379584508474978040838555431472514543617254848187420174261261726659808987627074253585351675974746856610846218880582674978794675880876411017739762055294181568524962875504354936434188759271473545096877536171086120756008821457946851749343693031312803273738821119885803736028259712874446379630554074312848431688632174577819330927192209840382692807306283885026636748283449534578499552121569879976148798867670838264410508382095907461904302720947667617317706523388840358183071244536913818590652153343761121588420043372609527735171765352610786967350629676118241221703666892745771867876789504092859394990247070085200651953550479445837817046654362196728796319696288737165064447430483445249701456115447279816209682772827211133986616749376599219731957108314717897368699046082842307570026940308110704335926839869320115236786964186852274935490039158028037957641674751488509874244226193368631447981263734228394485976976735168105442080959168224384448863548881141331620608362667644273237294277262092736425696441030061375955299388963233398775536987448182423593514002175486861825266026462804919088680740469370404500105053785949898857514700384394147483509615626926385730808510580541129475961983638510003199466588558714247080776573898359428630908371841883949088163298790085931424482064802170450407980443599431461499973739230536818171710190998947983914935875626742574295773023558900314488587902018822330471050638244753707784813231097056590528969546666803926585714889888771238680596607429249859725858840924370051420187759708141927155858001392987011725816788717272043369002303924342091121477848016624253203660406739218607298707994912339920559794708761501533481869032)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [49017397430244399235354938027077657030338755144840450998427143,2178996933336257329013024513652,70711110351969757193464474875387720846989822945612117498945320,18596551996449538072375,2535528505667036179848013307754,43592706479611606197261633393915515329296438392002558474772367,2925457011536632975322268001936523705818632272627603501412088642199467,36962664900162641371713137105368669219462789601453605640757189,213515960377118207481745361930500194855018827870856012291858354908228623982540,34014367494722258053104315130318575963215756535333691121535092455748591570,5174322843515676861561301519368793992280563668,2535603466890064579184571408344,2060103913499629170706642132953,8519570752193504854072879817168342402715803625,1546368697395332417187813665117891214335979,28272518939979356535621187985460873441636627810038299223229369984848781301,3451284598953621821277536024336168096147853836817447674276752344899583]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1465381865744721941377091507336959363346591878782059194714889865033716352434374204350586621756373687628411187256650548570063277747991027059306434552612358959799413122667199551277391919979353284523616990717540462343573971965475621663043553599403838731606734754809404722114927543347132682518297714386071473294996225349596634153003960095870980817899753387426345759360559786135413576329937466816322599006772900311374689838995359973867579711422823309844245979108069658975947345602721993618506379162916542891525960481646846908724085155811922155469158167599362285906375913783640261451249738957564095755132524100075372716463594542423957143492759813517457271362311511201391791965217880374424199740452377536501474030674014576239685024644687398200050039066432186772214493233460773319833501945663964008271216648190641048589151097388967302932434621021843746109628789758345928922040329927047464546548840371684908643265504648943084353330158169442303177660318339256728413863709626704943874012892966769101062552280603093092342880746308165683144102453887964357221493551581634168862665497604884418884133661271030090485452890515454953405485957378935799306565042282502843832332494288183679328385888591686822461923301755919482775681373979650901217501896990819293061027771274305292856956247039462777740964988692036171114442840120408868619720727531138441537312866020737849401706374484194339091239135605317600467102557112837956958765641670716129358448216788596982075120559632001751267481627624780268087714867937257388687750964500681359483879982458845882783900660560444307113476149747358085916685931309618440382589557577061223578709517194127683996605855253619964249823970801408221532606979689295280892710176200528112572083402910580956204715148712657078744575234642145526534914910936690130341496051635460512805642430590005201806958089380759604200742776387998915317587169918254857187412607013527997174450431140261911010406321581753753474834391085900686340029509186544333403536476491418624329430811701598570249371068257248861979770484896801969664016196154031261055170542080457600296245737447068015698987643557319817110373053166253273023452945722051194559539442849230642185802531606922341843464526902174746112450421168969993017394743425799439343933451977517223766595142572095060995477626923948039512001647558121214405956287386077809083858123275678185733725444228988358987899053230999672939654314342731616715915148426006352620371453377441459332736477187972476909815885462944017789759519681500581280692542444263291230911376279576413402092502861733408731871164683237068408633428735232360528089633724822262494439285406201464100009378965517941176629124065111925658838291244092227530964839249872110648305382242836680199024982121830057779097156112769426895160881696245507862124496714490660809329319825979384963952958446189106768170090467970092722635172101717218558085469)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [20762933597774163281572311281248362506413775955601924724549611494643785826,166172729059495779901203433767468195941,51427412363350055105987000755942734876662341780368815238570150,1897336621080909953537536202935724318314839070001580397118515360753381724977029288,5174322840856977451365665010666965907125461162,5709649635920062250831325753470316844273000645,17038967250566775238913589023623702496122790150,5321375302686963647119353072991069690814634434712232714528,2480522450255454029108057410652100943287306369853044214474910653145393,1897304055328955853589965724731813561095371055532517020516765313793499440066519425,5321375302686963647126663826967886728115605373543774609865,196324096725050102822899442764809599370625416248355462791870573876381022085594,5394761483810491349653661023445116474766342134320830276067,357111451603592892495394168429053080838293064364092290432558883327]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1631173116387358578656667833180998112872598002375177208216391970189101971632133806286014883093305237421078435254652796537394905601152370513253669290914735406624583155766519471807741035306807830365988332933729226296260050440141740789587258056553064789344963390560700058838351323634813522996142889795635351487366474636579619939093053506215132426220425683806332620061741957037721413618572868451323766175258269182207096655232679606735998576565547803300272565744974493335762166300234841803416521864352170781960704210833778098852123886375602219968458886108833077160059629119531938063508414940180070652583813811983965366983526104321938158980178345572086914317084121796405947875450700764349198953312020425699550614350258915283868148326763738412685326578351316732163723081655863387684791724135233580164407052609688905565520189930733751906017177528005798006915089774794643776959074521284403051055881515842613856128963595740498170687416297734684884758220675313979045223147532115003598262270092597112723038540371096733076959777038043412129936359715627448924982087544641157535009952436031456007540870598361851626490739525001289929597396414528314171460178776617712411121048636757880329845871757309339950031127540574776474734554415169674686899139274100020251499463073808850276265824898622105251344651812080186332636478559989920816017342874948206053250236655285831241473412822939830036194543111221393432572778143457676902335741184049386689837039106617105424084081505265445659682365824432064993931080625982683184249725934529487278378202833345246858092074252650803845047138285527221017383693689332769075731839280641645891200051164534818660435623017906991377676323371672202033605289838873061085673142036524136427945309950531717714962482597727375643296968223590042790377637201196560065849340546020655812204618769701873877597756905574776896959542786015702031678792942216115008356457127260495138798779364730225938391959644038118183180070549067243052150463064911401562041943990953295342742324373038828125767769147778654721858538290230777947485928788941025622481276743637307019638409898111258473760330417459139348818240473365792136700436959287736917171305353803936265302795598063115581132861575663277673537661138678047613274507475100172693522540144260118350268459642909612083994195024851124686540059107857614045507746171313401945585102949861584053131122114062793154051532001805703920920093274070051663836060969145410794735677455724289112438831933455180201303600283703542196911081819047344244031726903224914135573480856041379601018478062732502302813754140615878310000820307056210129096563781651797116718958242655483393018660588194981496294818632881755439982386927342142431541060688797437751408233813852195022943011494066869432261367764257925847675026910909604160226733995702023116343349193619855230505421653382234370327943872383608752275413)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [6277850110828645832167466715366538239840935815704979759631,6277850114117916709369285306512331933640334888129493656082,194646502501632747462124073,377182886458134060153290605522074959534712563228500524,2965896931738103578930752650720652172337097896804490024599467938210404,2979431218976640453227380976009859049405583168091142633952759119274601,43592706464640348576758626371991170512889495156530180209959547,51428000650072881103506671868399070030913884306170566821732988,85080896363045947382709650666073940628,24795396738501280457365,170156112542091316681658199807118729958,1862084285050087471287615644493,15497504150216197642629692290261838,649581946128779742079593466602028456715754700043379619,170156437496432512295728194077079298988,278081128415299336834933677,162183422479377574523268365508885373882,34536232504480978461628,26947383641390746248196750507522594836404177566617570458470321210562077653,5397422868256576292305925507778959304041325527,2535567194687464722361937257444,15543107683922094402414745484309659900135142150210519443544339372313300442611859645439]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2062596018693892510362905645944148782816023364948725222578294637692279046456398834192805393418179963811559762920722926439728628115793611964785769977768047649956694263821109237852867902710837263268055743466040210054117812355115477566956751839237745714969712926923862994217358072092720867164226943704763987875433016820319136664996427182884103730195561365499323955815549693569063254715129248688352611852833075330296429194443977192974238550284458403514328416914377203579564904891674249289308939235466973930691585443051925296285274470261357017746614833918579935207186537173068495846007616582553431822746237659059183368981630518271597120427114507921993125006146254678373059213326740758852276092162590427197436692645040289388235689552516270069398781420916036545780581700174435226959525613581402744324377030986588543277647396374684975683757104231476203962662229060669107290838006114662475916690501146109027856069471888678552423917223307595445575222899306117274750985326796886821187522966452744805135155431710943480526412505783417982442114497509434662197692138525342752069257568352648533428539416256356116305969665396606012487624689134828198094587110897939972793856031710319448066922068585555914761914891092769164755596807113154209381990495865204305119096789323842524392503058282658251060635131682948373845470173279315350582372040200535610798781810868845959909741599291003267358956625996062085246514952848877711940897372119274535837812528575291613028973816102553456959927854628691199847188269863298921167429649838844458377737269739150370357055024956517590179640113030564466285270411048488094791748620705771042352405598384026431156289782124584950099415406989990051357367380389613044588158815892108285458357683968700400817229324030741779297305073361639017693586838321891403545836574036614786953557959558772486833638311805898163276136431792563588129240859861584065169100637262067995933722372081005589770034692188381640693641613563752143045907737380015292885199402123372026578693739816218004213261407470117208515421031234412649069252914099298249338241430898495535155406483707723300598234005237585326718247811554624554970629562398068382510539331073518187700915321153734620584414396650366455550803351499527965711347290406233271690180827163266434387730327923443381884557636335488909739859541081288760540520473631497429112934614823165454021052672722012417628442719766969975109902675265047573958980267928843796485463243755323125295322021969028932638480258861161204634561420816599030520405805839179141273464713517941508323010709249244416985668098549938033667958823858616460727437952899274147989373803734926753432077506822005149730125243737460748474752132175797382673081648335106315051459104771249405656921184079817294922253675791718269174196551987734700912476131905449251412156305407337690920741045539997407282552129577317717740629806993874768569184999145428902)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [362043144485952643598492501924589817415065565176049336049535345673,138256263751080854946814046342690137102,696978715159984231752573828512334404936844,32468539656637070861519,20771663601974991489778396503762135,309520136421534974927135964,5321186732072162416006577960399308680753415139088491013553,5321186732072162503121522997227850184306350803898794960311,5321186732072162568455737446048035169274275430798291559875,9813003087997151067978597464266529463962461650,5983524158168349081091899418852219038240949529919904835047,11196161130149509547426120221242460339930949112,15254035992299359008612283017782777,2264898824073173311818365471915883093104191804517224951925252288865791]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 14574577506847028675005573675121954859563148296526278858936906523122035075644770168041009100944711008232662899905468573751033522772921952655685934549153882345673239744847395744980596277739369190544593811736887834820161414652772271314452093634341183841371629958291821533538772414351998118970609290351852992508313743710537255486336109785937000823220868041511251286871843939866956414503646414283289130480415284728237757807721045713056077856495035479593148595244307677995599509012942658907833918049689687398145909333721007061937742069498328270434679514793804983335569142593121378081064820734503480913098050624727893146788427905955643356258244000022952254859356187315224183604835473039476442860285424663813916284162981953957857773287633881550814659803213951572381833355978485924930823690862630416629670779031971132679856808954589874168690758146275279396992141116101812046084952601646706553991430668369314629012136773029799180346230455633266075654105319004772860952394368487755451337255796000077371266019110522537214615582871196213021151500626279748024014715307544019011792283000920502401208227855829809522827751220131399531659564534870175175657733147858509961437459461864234465484020488960403922611923333898746691676655016501522297582089723813519544959346732841684498671851347084566251907011837204776040486426355721605341362877405532173795317682487840163204285093432996379294148151274247894069499369420695317835658055312948058637405758593821900715398868363878293456343115235608841410080773448564898390637189656741616012963470331900614102175698042395355032588852656134630615405832816967054091489670228967880791638781716630597514244922041996388466605391868958093844379659396434593198372557570179769251394217398871829842559325034522818366653042074931878935815538274838957208918063273049392340348355420738874784489572573608774522184805954218513897097703775006525704644420469199866851334250115940525542530157448417874891831522372806346604305363868632614615946510185982151317788734585229344483507897938525768546557183211375815354749082725786046311385288723799162584221340898144764323990775773857551141422182843184353969141630317229544232103635741510205450235519508188586311820827019645128801707506782247679763587848693232843315807359243545196545826353377686585938606507642290839628732908387359553272177312020314434655274969255756144140908894847975079300474484863051885475429469183418297139716371922967885979701408824863807594390503484596546562491132452586948748694909105321691206030369892050014929178069696248599023517880688371018762416472744243369319589001356900438188994656545369911544164203647207730331352921813529286316027988520255435092907774906222351298848942488781678986787976513697683281284346538387769984080303046244719007789318348195743605191716223183701317206569929900984014015713736271671176)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [33748543576432948568535688439279214198185413908927264581936641,649558927254902638672677973681556235443532118786238040,30505942512520507678397196467463785,691534197289090749130765407477906252162909,649558927254902638672677973677929162800719070518241165,516750304391394814046119357459997388350335290226473726628854261665,5149560463522144466590349360641848560157528809323234229846896082872270,649558927254902641996072560930502561972629035750451171,5321201699676474933162403288443426852390821405614271817715,1043052942912228998403745230258163739279391409822523916268975915485371799859535966563201378303]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 42750821626885008283603181745262557094616282058349602360427786866715458045933801541818800683726674608161334190260968687315166396483237865443180464648360157217592564672077962724797690531463056269763647779191132333162500739509520157398154807471659723878614498892683106408612550906907218255773640956794935313105157792189272032764846202052065131916348788510098913669874549927788106776545617542272039481565653236626358189508978724516785964364752867224120339804503822896259323887986795291491850252307001606765628316561244143816503200967364006392222008546637292300363522678934198049608096723072902860261000840948207080539075963631240598046801072862250257616261300387875474898309801044219536127947797599243269088539321150713136897332606267229447082498241672803504329509482187367272206968387939776521990828221831601338907358798495528556815950402923672991242223033954483955907424926184756360655397508744603076086866661293925210788584506021092390701512593551688714870217394428625874438276740534150978916889263244673994129272113514231168413359019847541783436820098109042347543948380091165226022164996145594900621983686348974167384137077857267195957245449978521176595344418024169557493621833996691899460982084781367013456648734485178507204621926503475482342214544340048688843028335455989146723640302802075321167342510967551223645954692752142989856225826681530107573709352455556306157283031856052791656892225125066446728447064059877665249661173315239690855882460254282712536865130151531661244863364820254349504931394909717847147649818781836675958784182698997315896831601683347175402898431815865007044059364072628731377587259361961019642045471362968376961363934921097839690928110407255552058153899823567483100922612126696653642393858806526287558444020028438889453078622578498857738651808495054922700060912822916476383791636084529989335754529880531074668938636237428314703139544147844096281451517416026137017890033027040116961139724929860246548661334154515472793363202706152663751320351527393948366350372296499501723478057666181634845003616710172145945758495084975876924565388129756314257118441492803265719789802243455570449748871734188907075271719509240576143486867155548090641545743773858619123363944035340445934983248778254421627779675271939607734888731425484020803801899368924897709808984218140072027202475043289528702149247491980624327394847132446738796099950582914985018704856709598074047563261202987628985364336210890471842956402175018758747612439924875709993364245382188495825567040321303554255975808035960744610834584436217008769874735362037726521712799721715650668218814829040759396479447900426193492792319503861950216633754745138190513959514304311994584549201445336321810944131578495408578941107673566451854590982377443413833913228230462991674539909333314804240212535529113969461753360440)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [170160332214349146885807890975955642389,79291861237170732259848385458731587255944467638516,9817835193146799265425077967022326,261155132878006552507345150,2446389568250697590126894672128,3089873224571428265462073147611830443403535734008264976729,25312241455689140127636067851210412109041917765146845418809834,43390417053246049998591810057810663412151390944330840480868862,2535530924109403459467052870143]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 662527241634453423417285462931289429395129699819658594635680807934342725690877094001024712100992859128386316440544308724194957527711167956855317664604029550792833587828555892255505379647278125078209226643321984569130396791661160255955967337503790834764371766490064272640462157946284588767388982299062164531240035878699187654914277399684228187025920978384656748477830510372107828658991048745248846570567985004369432708858811407819985038708096299097262249058322886007827026214222845882554028090376788777210914052773869134096991862678457579125842516353279222458132054145754542818590613575559801646138021401310075283648844783243337183573610094391465200726469599464947278300595272201670727154094435173160305208444887441493691202530095021136269891018234358113278138356347793648489458517675538940076252297997348388103884510313345964056792233281224079842395157433413873108812333345605182221820498224363820823226382593954403014324499328482203221723816757648430780562565983214961015291769169060296275453448797893689027491231688009155367899825387933971172170989575048572571021487457998923815700233105926063201479226880492817011969295947811535021280730418420400961462737066949977741431135210336136493205688186014556378031627464915045816896400984100710104736960808154817576790083346022405096598080163443113070135404104788551109100809104010405940033388890021898623322162315786353313471579059702902126682709867815380548961868158886248209464021003347225896138026811272032852396158094114080126628529900936358581619735180433519816766662807157976269174539024847987383149825441344566451743623807219681893949852247868136257612215266826105396365825570804395241725790218150528574943993202510831339093393458621629087935512178345068213082094327139546321837911923149511235804543151655490557833947671595462263836229453895848928404739576685062868074769876469111661836333749065172045773434436166797236328249782883686229293814282541005291819807078449434473558001753168368963857583795393294882146400947459875780160835014975675287538293339270030208032600885441848497165903606012735881931674729318577762153542749549797854860584370941376220559374373764778145461154020880632815484197923105895513489674673940008413713374664767297346118964963662224424073024402612636564449720171013717933601823900021718127982689525887150591209676680080367375757412186832937693478911524179497023239168346085762326875775690186653618055138024972847306405088544916414735022055562124833182984358187766947560182587039948103675504485726281785076263430599855543111018703921769293761788027762844204123118964270804747218323587882106230613760153111628320924403831075033487177513380827228842888380550338469693025999697086639862864136869538812970497949902132997310899712710524461566758992522501969976)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2535528505666423584736447851008,377181790108816923612893638777888001636295282616887846,51428148057024256708247380927833238309526717298683589077789339,1862084279737208899713297312412,377181790108816923612893638774260928993482234348891005,377181790108816936240884196521245438492041621543513029,377181790108816923612893638774260928993473438255868922,2139382853850444941243904977917,2030448966096610019133438323711]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 33765974526922404434933592255198401676013588870358364904756141836416396810052188729810803448666301018510472291812033914576770291021539865905889946522732838646767065599132081451667208667771156870889849192118239981699897410086377195875911969766758044676826071440640681699109044325474040355636983963237718184125746197507733910914235531649204798394487779927035252366268612982709827280996031958364715951162273245214169561343021840960251868363275769486753651779972795023274844353275835872731310188195123901612042113910729620116081549156657841035506154067667816859754800742862484187012324839458855567529879200676017712250975855979617156442371449020956166746626241359132324197014325392120638761201299544583393960562855528639846844500508703341749689843903732461980922086924230912633081853799466321356914668894291018878626946546286774465071458614315588107720556681067465974937665812210911991421861631429768798214305581101413525113565934439897112134586330953953586156374852071314777286416724391522385625834478144641648358721862786815684981052246619334841159087564485557001031998905759878671804539446569119411830151166825021917927124216832859787679735934892780033935916953143653608264039483177314464358022519124097183682209330027787126384272547155687433620911599661908722818340125618581611099636143893479712638722240736085292933332561386693687895029407245679629378864350885704040251133292502373672311651517434003152728228771222011660472285838798726259084181931911217085202319555919273400565230210105724579865562524080879960978140500757462575851088311548714515694147692632059590910758987713381546794325606656157614829960376590412614302781884134183083120483531701581038317378272455431238662801555655333105977860268400560472354850067172380031131240506164293058121041264940531471916034862597398493903896768681255313434953476184293230810025558179580199576101946208524264744653689958220839389020767267379547831688584020023973325544407592018811333302469967363216469069635824039837045154044124106997452652165703815903079139216218733187647476717190970605296894391150521380348706014253156890125822377505809086010363854496931493198947767873970287634167736619180214336161123609414222499308625848450566166192924604327082771984286699323028652427248379922251547715251544690764740089918955457762302697242422113573195317218026900237498242268105405330930183374438928220040543750866809157297843318058679121076195818927983728464489347786032900559420466087470322267257856343021499426529184785597456588443010908076866696234173925915126841553227101925365984345224591943218445688163077613006354195485807134653086356284169226440090765998451998665339455036570571915565770615724052999277215784307296975148065855857343322826128383874887444414743813492308406002549529398166090618425044792056353747205059130400729707534685023472790996)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [46042698987892690870714555514436148558772002286664,362047965300061472037445391933673360851277998517131372620637727884,20771505123888708074341511910157512,251482546378110280455744891,362214185796299786397082103722216139228406659498307069,4100197659086643859691575832063]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 2635407463147724177556464455017675641627003083005545205906821054721426224696890020659445652562886519838421871424687499609718719991614100932795882587139331126648312587227380531076312869089819522611160189791549832474363420690230055352631262666387777009176607240288413665447386640443440737378981125437621534878354450136920290582910910815891926546558826305943153857855485646883083718878455309455344775583093916411540123772781104782699433622875063851024541605461275327584892547206587625709666373801179069399033005826812706842802563259711945612132012316366573640459672757138785369912793904401220187859367017255544830874939854513256618581296968031616732136676361114575392163456249466624194851760139285374152280688569704752276745227192013371338355743331104502340185125722885921868071528195702708545862918901160703906865363016119875313781886965490637196312547195041515955659276461498552962442016068165065294850089539081996524496693226377511362227639711313557527368597076200460629775032106783786110781754141656444202859046185054276633840445217035094702952715329963177139615448601562112211638594860548877291680274594622790556317700981824878662606239344932626679707341153827301188996017465951327013538446335203402843354513484069534024905536931673040595308402247686169420064828314623981582126606633696530833980247096197717430378780451844036815658452971014231861243726278871538898811782719804103017150755183138882419303927018374474654214330118258139957395995047128842821341128965726569109477173024913152076665771678452244495119508124305920172333563323750932137993354709813209417708124235890632505217265336843615079268285863051276150407284500217653296753827943575512631210616743636885732441434426869669118229131432437100319620520605004992987084996548619891741403544371012767561794374410641205582378894012658374668752236887249527120130452387489734028926956824156133221569482657081912476415130629421576401696836993123855943955613237207744315904529782505104907114053426828449352752271786798295345666012982525497460528695926700191428241075466458667699681273111946228144318981329803250326552497098079152991291202838058498649230940670398159678467729873809507133752235605718287492808194268592978100955565059465678097125039433859444310281099707237642504449150431763519395509224426893542276862275528540153835577269052336237791897210252759833694847531647360287741759442489410058433647730584416676292985760092996231534069262660665315694815784700114942938848811597395733375663720927813133533667684397325600947703312074503036403053092574579213372630399707356094021452236497267551687606922217384401932122285224881119074574250621687741927764194779496594485510960986395637269840072273192023863865105703625113647744276019261169209057168651593721843795498300061306178928326926160035609145109169006641199432077473603293663004394018738)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2060145019929677868381021695777,78926619632309199012150142179826155626439960358763,5397411969248947298483283873233439610127183791,261146278368793577884643248,17850659747015215159496151759515569,347242928175971012588463734052577102536674555013296075,4697631722600208961381822467703883592140760067909871098509323819629690539127591655599201258211241805904015359]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 41446781699844202343630303054202176350300272000074159980865843765475791409352717077182131623704647761530353932433894233279003558328260975130873376980910035757109825690563037969241506687186968732893351026847930648932195200102254457872401596993877948111157947526152283419520107551993498570736120310179722472175918588781472038724702243260861817741384541142336419496763572178320894820297558603812464791627969629478540510533955197002235243131745239419150577970012406575203443509487506203011752277839214838702935770125953958457786386965005723248561859092816575548334774661616070802901351502905653221173735613984998272105063845898497136867978738270497603881206212909988455733440536573542319634872036525706184725339142710306053979025920054334737412635419761813449980711353010259143645978623466738729392070412907413055059202537810216468630700030018652400131040640747088283583642083594212375158725651250568963967406681589031899309638634717324740839490318866538564649381811796409574272898378608453476903754677792461165948481684102059349365864893674941736541052619052934383834817504880039812650297479734939898035403972293570731003649445135859586350164493408407123377420640221164092483033535675513281439730295609491895186997018922091596154952190494930948243014952144255828864831614468432449337495582073838423987416948626275874728371202485786353448275162949354807027074975878218260892730808428836239107234381779964161484793916329310096998362176359632605570107222258056617526356063350756208181459031137740481306361601919744087318045998408250371675667381019201283552594076151503907701172288313385176164614892860810186392507392203511689650507210762696058720016679789007429810292578126661626036823494227636937303782403131315679336710333538929409604023699868340054514849519633238302125343955340644347505956307866124209267096890197360929646644493524671973136787067590239407519266307825515410031106484551657845794158030757543608355449821198195826966871095713837456286514351129093290695846592444582262847435010119605401774610781793899950284422836157249041620899369905966037356232856157745528299686641375026037963442318334982978302798078310829086320983201614251300071404317638649580121639530926596378864886189755036030220747092329886868472510474622639569866676296675090135317768910343259980784914088348676653596292641368955094216905456869390309162760471310720461467662647104635922848693260250629020967829910817366369355111229313467776679589361473876280081225302655917118245618930919430243588316827012579890870563311500253612700673157676480551757731967526040461753713059767984301689879593473541297626389245427257066955496718102813420890383258471377764076514214225259831520794625630240830862214351862834944133159729587823002438331577650764914898692212867071528987129128762007006986524329010229823277260695972217495420)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [5174322838197142077664910560918812358313701703,347246947528394009611758167350368684824110254325690870,1328617230775047188950598584818885409042937,146230333730760354415983469395055145471]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1086888456912053231807360947230736797121931486140930270192446310121327552652414833790606273737211642010846537797003011889262392818942824095865348692050288795638867939460926804612512931740917970313273485672857876698188894864699281584868360771113405662783970894267747360778681876718678218706223295120382677057304123706943255954733969352030811154527618319687209219790284064174937581808094857337031012813645132001546042188315767948955593335393876196771514673918816323525258111946591353324601484105128112159377857593999959473492802450803429271976202822041219672697900579066569863343332141233731416582466140394564653773248717936444140350425641540526354372749461239971374869880030680377978676612885873196303652870339377474627967212606113178930231120085553106750631278902763040294178621833536029915469057164294524274374662133381862397932739425635845110955407116902643107161802441813683954409632437996491393623892985665416716216357583785926012178477969162612147829048082139929919353331405595532606699695571788395998145815722981722959956982235456382436393777530893806535144133855788940810687282524571736973528807329557012362368597398432650060742905504507162137907901415941302207474924269528910933725622076604181533123386510440849447006261694414592021226838624272589079089153990549856096051631909447202278789305189197500589521295433482366744713994856686321822765806490474105520575244546709400920881700071564140011151533917153087794883049773207851755820072174834903727324044272964490955175913717074538500146526351157218340063501410239613348949232395509756278358685008985206179326526499357802673202167085402063333347876756537008890525385634442086655551939393011578490179223892373041846816435823826995776365961619677380420311485704408714813708343581011723530043744136968836987982917033765214144885138853136719107405185532561925151675929652972187707996492180974931801741662919343721790433382309342383951894223717797361939176256502769208659242426315440480643333618758581855974011879775847614170361342783527572551988853760784384259676564415566663610347050781760379709948089431761685110904622092396458706309547991982126236641912549852189809005903960726532989297826833833055916692594915865243188615999808141794703104371146028039339599557218372100727805342218262529567380922606208639376601855497710398769044011379559192007717809509314432223171964160163859977275128472737360803442017448530457941097281618542996275490637386354885632799063863468413930139150609941322970831709552558008141946479402563374793827547426979749443731255564706839200261960389386285827139084387028106027949287765575154231843128012910984335312903033244328627047902063889583840332809004827114727061052452445189552803290705568157264092892110623129348763357953932128165420118112109214506642570738432882035218843817765270065458083774644661966944810505)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [78926262738696320576512579893612701838030164914845,28883300220580402643788181124838227,5174322827562993513595299860775954765446574981,9679155047366826941658141781581925019275424704,478947245063989730396359881307634506683202667217875926,93547122533444020008506953155825516212894999278557,646563944355552707322276703211336701674643764118221823]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1054419286341506138241224907983382101284060273032101780572778641363183995995577484424945628567479249252926347797632299995443518786368851732993587068521807713547372157158535357399327964077883940131846718735001573036819884880738114679938256623070576458163897037965387772625341558507071232584321214082999765826570483575770464699684784666389615319431614858876843280032579415825762753836986073899362592443575108454488656467099156273600124353153016362976763692942708824542283510507004744704408355309050103441766346839643382035275409395043970241614470041898974190946207733285736524364759209065182973822310720199594213640163118101501851546571814392871676068831892549554502270538817617770941705876385936185423016828191023368334970059034214730159936971748587738877893835212767654109416518211389014961636474212185186021748443519259276742652901165010457161576664394732089577386129281776939969330849069834663651757197892826756604967158748480045663621787208408178215851032880957004914053417933552576561357432475116143927934937968683652513122301260634664622211842574488825127610852850864319836219934962776591032210400402138400536605659805038487846179790744612902480806819266481622642443726840553930506504029905950466006285641971179195409247706160277050547521708210372180182326726633579385185255735601649456930745872899841298074979114923619208277513241175802698105246004336457378574657114731795493845915623795729838865763504439120255279334025655283693572159284086314384002894374924308015293743324916013263701261971938138302348579495732169792351492150365482229967743706851335061064820815992142806793944726494530828223527569042407273641811465139619724754050355572197134337820346264951127501196188572709257640588885632762884185611026043456740052707955062642011462396382496260787486635374879124191628250896249889176202463466788325985904130605482745493070998509104579702168806043647016452556157200726407494848440247409971813813514589121534073526661913810773999928790181822771056790152399928346334190097408007011451553242537115451189299231543108865512850002444182959915518283221383429995667409246865942998788350534475594175897705469933671722694376105842967503624360701937806064881323289973460833028730049292961489520491719804520785200623440567832829085036618235939398747292435062429902953521720056708877997083302444323132320980933747788843580874710758739451046224305863158233013929356729746529231825573592302497609590502767399166723223718455496364445393705427796648963632388870595498923575082732412877450164301610278345378595701462204854828073261179409843250779957642320154578303970426679113676438285578729874030625306770865809406512351908063384670670474650653961552991121592020365422717755160780867119928018555790172883872608233657910686284581268031249218434837780)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [77103418522512084352387825549923775527]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 40 s50 29696 (Replay.Compact.unpack 40 29696 7234648989642475089646949599340805317948782679956980388712580459336782269893187304231591150081576722685266339671697732686571220421943139791636942289702026635859980956385999607145677579822186016764160292802304)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 83079285037757993735992579879084032 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29735
  rw [show get s51 29735 = 83079285037757993735992579879084032 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  have ord : Good z := ⟨inj,adj⟩
  have h := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  obtain ⟨i,hit,ok⟩ := Packed012456.last (assign z) (Cert012456.linkRoots (h.model cut))
  have bit0 : assign z 20 = false := by
    have eq : assign z 20 = true ↔ Seen z 19 0 := cell (x:=19) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h0.mp (eq.mp u))
  have bit1 : assign z 23 = true := by
    have eq : assign z 23 = true ↔ Seen z 22 0 := cell (x:=22) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h1.mpr trivial)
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
  have choices : ∀ i : Nat, (83079285037757993735992579879084032 : Nat).testBit i → i=13 ∨ i=19 ∨ i=45 ∨ i=47 ∨ i=49 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=116 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (83079285037757993735992579879084032 : Nat) < 2^k := lt_of_lt_of_le (show (83079285037757993735992579879084032 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (83079285037757993735992579879084032 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=45 ∨ i.val=47 ∨ i.val=49 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=116 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
