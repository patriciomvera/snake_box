import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,340889143185424,464034445496337,393666775060498,464035519238163,46981746708,49129230357,62014132246,49129426967,62014328856,62014591001,278079800105610851337310234,107763146592283,90169885888540,107763145674781,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,138553229807666,406868431835187,420063108370484,406868430917685,543208410681398,420062571368503,402469310664760,28725121081,55572860986,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,204529834561602,239714206650435,169343313154116,239718501879877,459650896138310,486040249208903,521224621297736,486039175204937,521223547293770,450852653797451,521227842523212,486039173369933,521223545458766,178142092431439,244113327231056,244112790098001,459651433074770,490438295785555,525622667874388,459651431239765,490437758652502,525622130741335,455251237245016,525626425970777,490437756817498,525622128906331,490441517404252,486042933760093,552014168559710,486042931925087,490440978436192,512434434576481,525629111111778,543221297156195,512434433658980,525628573192293,239722258862182,525630184984679,521231601340520,521231599505513,525629647851626,525629646016619,516831405510764,31947657325,33021399150,31409672303,31408623728,33021464689,31947067506,31946543219,31945494644,33020809333,33020285046,33019236471,26577834104,26576785529,22281818234,3664450022650534889795930886267,66311590012,67385331837,65774129278,65773604991,65772556416,67385397377,66311000194,66310475907,66309427332,67384742021,67384217734,67383169159,60941766792,60940718217,56645750922,302267762492004626020765835,274910391472268,266113224183949,266113223659662,266113222611087,274909317206160,274909316681873,274909315633298,257312835670163,257312834621588,257308539654293,556419732115606,547622564827287,547622564303000,547622563254425,556418657849498,556418657325211,556418656276636,538822176313501,538822175264926,538817880297631,279308438048928,266113760596129,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,279309511921834,274910928015531,274910926442668,279308972953773,560818852565166,556420268658863,556420268134576,556420267086001,560818315169970,560818314645683,560818313597108,552017925607605,552013630640310,3723878398533908750322635641016,295011697808224143180173505,398064284766407,398065358508237,19797929666750622442888318721102033,468440545136855,3723985993964926170235758448857,2416735833167861125340178551003,454574999821002989960433885,468433028944099,3723878398533656513549465063653,3763492480381300689685440237798,16950504684325989337030410764894259761806741737,27585315141255268490995351576252650,36011917996005155180782,28883389355891336869634975299932399,345287726633205,336490555904246,111413072119,102286266616,3773396000105323967916475683065,36750057930947762262269,113023029502,102285611263,112484978944,696956778759917285346620280948422588240131,99063206149,468434102685963,111950074124,102285480205,3496097431895766654288593293582,109798592783,295011403236843491831714064,111412810013,3773395998924552176819246731550,696981374102783361978077160749058582122783,101212262787,3733781917667420008022474756484,696978715322273238487904338121409338806662,236619865813851644096680911161841193354,32470161148251430588812,637611153198628660769530356874304180806005233095578111]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 18887903066347799052429520106358597935041039621870407216684898423519757453824668862116755632618474436287835986218043674305185135865198999736217120620114226171717486391807455059931282405538315515034646829866790895350680611959179340690270921184156667807334071155494546407807317796121071993117095372117004758059569742936708157095745759576880428020557973873260870239149662092761690361593294621724021523397501631554412573095171494372428300287376996813613339314391813215674454938043539632863481467410340097719575960918224460828607375748467418091737960150647207823092547860426948932239769633089113837065849478867762445847880624969341536414783601970160325172544948715495838449609181329593971900579211304605397351338481932235946627880945167112847248889109573323961219281122296986201917318696943791171517532086434404174854459726265799039172786464755432745336308955420525732425469835835264664249464598563928012516205249015293039203108513252389423452721128473874015357466621541128371462914788281194720578608154679155774707426913034149184438474697021961698675668580216590482560898054463902332661857625233213250547202063439060961005818416763855765369568158787832260680012676089364839704904239747169062512245279505813849658361779772231741244242787917000409745133074928451059675764561874232151525868322249021852509519865261112116800264722805174871647274365861065360876591835757818331256281906043357891989832087958487276602327331776255878978822064435741082315091561037290340915447598232353596943738366724179659297284607457504227100244602888582087022537654199801324453923973845790582008148256238747352289940959609379146533888645221676655880768200561838025098310569631499184489483654055539806509345265067375616558826244400899712019728034616067352352604150685020226340456619667481965500644562821054806924910833383512609718660206519291484878319043039156108496862850874087100379497302400553288204786129481066240774755581117380553621245836505269166698396002710132576244421733106879197956450675734375267175325955239388119394493860496772893985427015716891249205211993323668639937627994244413701861922300958095207552644861181310105516438144813380432573269159445753031700729852175326385088748060133773146445445701235140506055089730426797218731501524531332973204023893916459533915157231598796883797589597033578270901467568955769225295637601082032812024165238078470611570105207815528984513772350553376393086352527786936543757144325864780314085510641243796441032610123782297853598448738311001289661250025990381034281292807678025264479114487704291471911529746528036657656922571933656870190009633756726602661306977794544542733723193422601899389745352208494409949585668723938164076966095143018593067459995667749639675399316041447321935585260639838248700544685681684534385611045332773406902963811132087550901710289124811004853922075793878603335207293589029798201318388530764249811464457267550468156757194100070301325016629041000317967499458659085102851295624929250755651537635451751091382836009315904662088082069862571927064409464992098381997727090162421382748220957798527690146518072167240237660867824405242637084648631039076038190656907580027739211702106675010321244375108825270885528546112386141737229573344565761270725326227495676324988997879859297120049527009146010011565799590217142659125234677015363466944140452579829580019759936991673916525490333200112592836069162474721262991072788375421100913073150474023063183043088319003560276784751630106946579686031603617011795329269415588863766643647993831964592590710188910439945950994332314596415727584541328406353362567058582831634717158563842057694562524006763214407377844762704173599910047579010333517163056769007618)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [77833392724441974461307453823395340979140333703680,17282603826867026243898903331508750,295005647095979992025797135,696981373615926283982748220930853237166609,77833928154664266356678002031945617241723950371410,1938453072505124126963317885607733932200532,250568889313218673551303019961871635032,77833928154680883329346827536576030113967323255486,297431763849446150641554111,61874471430925549456012246001924873723971799647032966716199622,236971304111765484544889543,3723878398533872666546276143816,3723878398533872686337485443785,30506576413988409151515739703448268,2416739461273719718727813075662,101210690267,33207976841616005436143,1239237936830496404687966318850476083281439999691231998,137390788881926944998404127661442994149247440425732,2828570663971066629,112486028050,101211738899,3733781915305948501027127825172,11151728447728343269381988608708802159084147489,3477198968457204514,3763492480381300689685441286947,2069153403848387370242970064074012760347428,110875087653,94768960294,3496085338062165424393195033383,16771341991252068620764123024893310239505093431,3763492480381300689674971222840,409051884000057,3763562598521722343127789736762,30831174205481346995383677681537852,138852468925220766119874323716672135773411310474053,42789654520770860563606322405073246856788210830303609760977898,2871565105841396868704122440832450315263609055312081268394074920457212,9220223584512981805414607172617552987017541331971312686079]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 10422786020980173209860943028151705934312679771619575528301454249601347548588961760544153672883173567282302746277170511005920081781693185301759504123924924054757033395365288537327266904605309764649113631916771329672599346099953228102611381961237470135093491015498180024479653195440251325282633758198609473861826868035926614820581655119012053236993241856094675250004591066014866735844902408206699014875227284165469332712243889199799814065379958789599693353402651678203931446975069865322110599683016723105168633578327711365303347460913628227744546752352309497651477958231860481392824302929708391613162709358563595203801498654730345038864975326860329453469033345248437321534233868794099240365492667186826215751903583880560577452595257336780676150300858001204223372797257958471516181560393876974940968047220517931245940885692310131269077866213121440175347093605110631398770977303500594459248046505614591202021595301885582837320482184365476806548129073745385960211545484694160391384307085388821869435885491205261564573041551886667744825165576368866011929801022479849437735523779411301743087337606135614162376169803430543964508203101533663791377129824427289931626293161748856826998794384625017434392418045058202786764895806495792442641603197879920241170203827838834925340593495772440672427918061201271549221888330223551886165161245120054082132890121915447922241887236553031865055217459896099909386536417891081766707501124363654267191734636938107360541219346261028688637228958385122134833305561142907584781990912477077239606359595093160429348596945378303769620425301386784862230017918567346345347604239338360622962624076136826855611891160230176718989507486244658958858944530171120728278696217707645041210493954205878074337610333352840734109253160169666271764512189859798604962614363573701424830154558729568360405132503069498233956243471826612387973132849806528745023283076878436551738418781488844207543498313900620757774745014587185434593252908826602682168264320920786764435827648865619245634140868920957896653004942221440726761832933212711528157291838684191820169728131119122884986223336692441826259879380771814698079842728919166575410413496181321728368132525150291217359210098523349430919952710704326239353013257523963730690406815105920466825992690108617534846364109749400737278442703235791898392030429564229516239636066480506921670997962407863677489122064998002743857193140059398271123017037320795491308294328858414616023636103291285936666704493802627517670030138679424272326416445452914562021988622168389931801603371503787369338910661762720857740738449036631929798835946611806290557603978789203889914357888417247423819414596723362868424129513488639977200843170925188505598281496263951256716522295853063574907660018661768703767615262715542835059429449245831103936597768423057364196939783586565170733496314819135356788435281569312827310344956)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [77833928154670248612746537212405436446100926960768,32470107067667943396482,3723878398533872701730917684355,30506011840789485334709264214955140,30506893262560675186628516106245258,3050483746679072898637832459403,22068816671940529796077379719566484,17850630138011716246702509595727005,3909592900726428831,3773395996563080669823899800736,696981372966780231897218115868670189933731,696982703574168056091517517974264265315494,159525534553754731898718516881628861609,1911606726309908463647973577900,5223331519821880265242261633141483832319870837555882562946,77833392855117715816765909124399835113144156722564,3763492480381300689683561158021,151274920670236879824294417304055091833805491541446,36749247256602929567178,1125555034468656954852540236335831784111308393473676758,162183665868291610893845926274540934616,5983500205252327103584386208805441885194266926849110349288,134467250427507951637567557113306621484436265407995,414715362324617518607653359817971895633766566539013260352711693823]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 853089466260073454365365955515874813501470368110103669966024803941080870848294237377720244224472830390899586952548259547255739355661641400361720128708286635095760960323979163416569856041732210697375235978229621224495127438320539741539181143227726573512812305104563084086369454696355785762626037655678917457447822265290683321693528954361825858974604025001354707224990127020659971829589542518896959654364975177360252708830675882368495646450133848723772013537779689039418988815877250736943647104485585372166815541091068344703973653193552392822354016830481491483774087389589719710850460437797424085254366762518597667969565009275502652089889315762823950669224845604755769251143115509818920077916947821696707433572107954726077269004232551843646637843609211637484227216141893706477388599533831756152554888403172051017698062847405241169886732776629580049886472540489158675387536751856701112153748159667789790968942732646259822410569053366667110250828659561153432212383753795627190308559562074728928613560874935075796780450355054879102840535081378230702712056807286733510165570311886602250413386377939752760048015139797049349512801414633650647330447115524073484724624998934470029938492344882034777584074847094240016736288058761189381743514055967804884582833648121449122722509255187787049566168157360456438190857854469822400682310435787665686540760670823624176938791998037633502498150241355954852202045720144490094873378217896570022525626248898765498705125694502838302913395081098466238405223901324029078020997550757439816725901858437099525434828183962754976059386071116153895064825989230122079481888626739336027223912123149260672925934484378888540097789022405440874307222560042819863432682795299050637898635152244824535650640204012562413737024920279248306659038646784888612047663078188773349282801884277593383370085652104368344318358688838108308544512607501228484747391460942193055729064159698994199766718280932133320886843794684729925726154199754461757871632337930416445465369118068784488328595290725845394667023823673829816341499580087351071392538198947060707692301179406755140308904163095781822508366535630154060191293145448318261318039568003797133129681925829952240128323856880197864463772080909794671343521904621087708174750679552557112338852934506117078317791153189701350531042154084523073228284192443617235507108480478548234929437727290522756192093319848359135431715767945823806534355543372315494091592380487515031440776060511182651860574543414958475842015765914176199104798320456710926463324462895302816387769681748739615676597617171430307491909546753803731448601923833961743755608761729647762472659997464277522113305735106262591892069492158044662734374774213405267484247364071789720176104388083551063477844984244709605497792906886177445500417707646100354322162630994856228661718779324511423417087625554034757)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [10705577402895226992347561985749063910454367825,2228558062140731386156382590547,309521907741522755330184788,3763492480381354750475570648661,2466237714718169757560147809878,2972668251002508888,2468265072335001179,301055737060873274921719389,114097165922,2828570663970149987,25963990111823803076141878122157677,2179001770663443881926211049129,295012731510465797989471914,295011255230437562432755371,2179001770368223919152820295341,4149729770867307780388580497071,9501184684432953236851513106778242438216488799,295005647204097169408268134,168166895819336577706230717011324770217,33207976830610420045740,162183341597344095097311435444065572788,138853539469905245913234529062049234633521312438204,30506011840789780536686226666985405,30506893365324092436534248543590339,75532390432254554966494833764202158565215508346798662389372882,567352831907798,39195908058,24795162540335207421915,29517817253581004347356,29517817271173190391773,29517817271175069603806,324003335781555780356020191,324003336069812544786798560,30108185121534821668833,3711348761659152355,3711348765417248741,336089347386791491111819238,31584104822205691008999,32173968282603196323816,32174472690159508330473,26566410312165588342762,33650104160455031429099,33649960036470056163308,33650104151658132019181,4143711926126647279,43978947499132458473457,43978947525521274410995,3351060798986622965,4215751927441758199,4215778315720824825,4215778316257695739,129756600834044,402469848455165,411265941477374,398071264024575]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 185277778950283914294273647256070862778199770881983932323801300266128697488588634032791979972322554285195713296012931381345342617040776794714975744794541285383898565303341285146265330690994860372620481758994809423367164210011188459738656267539456274071981916039981099788640995234958582753158104023679519591417059954214821012128738692510142852824418763023672608745270389890607168916572100964605010332836036418783313897642445934195563362951396093815675851904496215412665775599767244036629689970148849692484254098563249402494936060837002668666124393545452889051366240733516726952676497310424576242398057521440390842567335675043345404688639904065284370767961186316530973679692126822974714568862006046795023340861694957425045081329063575357577872894092667280199491870431295489533910542270153243969138823919333436551494546429983018677890865141439895797843132291421931060042884101691970104796736555669391431025177895494519134162701491623053618980726892964336571038739312748113054632640525916549139069880103377770816989477580342880760221329793474192443499872823835201085152913134690293371765524649039181420039048567764793283081409801902004510093511698703392570716323807153808921012161367049982848648391436762188895535679046140281192262170141967939136958804446592563162786769654032007699839720627489680077620175718528603437852330372170549108114073642286915470419815205496570919315359078210391989069590442572577705854775866935632344347130468718125908195915673571431372208550462498272540462072438661452406327586057921712922306892063639477023142952690720561936602115888461094562321974647346528324911602033509916971325038069394221322881330265634661410539386145610532108906064037580557603906585738257651411815437566266873733757843491309456128551428542492382775190419146495064046426154098531187925926578734678478473232241783459619546941872957799454148694546147666925337813051079606837961254778438807660442170244057590996418566658056821174167536851699612769607269619846784294719079212783428825281736780009721240784409933051524897591944774612321071289333923795825009023801572498936151357819967562276354962583068783497042486211525627897700309776469638194245973746875717401050071987107066912821360271366342614964182801043155763754112844438156135805536228591029056643196623437320210759617299986862726148679074214857078302837415437132401574501157502083782240972394051904829150229687480225484970406608861711009799099079327017316116814135387018560401169628361331185424918475992714177775850900079716537626476853338709429904977107903671011981544215034279635300816152513783230066132041358831050751079232677632576577733184173750215039744736048021816927244562237656654573467656707055269026175055643504202523411660949273512409603420993731377602230217181957880306663532907675381667522127956475883178281704170273348507695946582117298792262609757866687457669248433108232515227961734641705662180028330844715185366288325559305580831636328563470390347266508636906791925419026344320932)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [411266478348288,402469310535681,411265403557890,27452034198080779261955,391706724319651455163308036,33650680691584670013445,31289353326164871092230,33650536567599693699079,33650680691583862577160,3855534333513406474,4143764709665118220,4143782303461775374,4215848693592889360,191337842972689,200134472865810,472847183616019,481643276638228,468448598136853,481642737670166,32174977212080062011415,52243088967314674128921,508035851196442,516831944218651,516832481089564,4215875087778289694,20771713134087215073809799312283703,2047375332365407694500056957029581749098553,30506893365324092382458066592569437,4486062474086586462,401551526218289104228002381914915520991891746472689566573096933704,3356918203198875970415986726152545875967096576683202121313248414407010,401551526291899779311201499823002301050060560082062709095073126813,93547479530522019664624067250888598668719336364449,3763488852275532137509664201122,2069153403604909313644324564816465576991139,50021930127766323582840564372906715414445713576477776889584043,295012731618618168333965742,2416739460830457272853517998512,2535609513438380711120368277938,124966597564477058100972034400593419361764636170676,2535609505025602480425011157430,2386981745581888718978416482747,401549718412989304094441744490250267591355009875966334558786099698,994188949163783645186440808909510374232108559671287420726017012091057296845363467379340614143]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 581949483786370828290837535415941626686892515650353423532232096927564773246757247429891955710078786149454085504626378075508971451396255723162915772014761652278086119780205055340049884116382932253806402854306374651851103425104355919168878039342937243572943488352817116835561612446673392890625340202835877616904414657036030385680798931518379060472155198781309983073210587961072107664987657868693015898949397720941306605007803875081661435034642427544043862789086451422093700917202484947013791695023752236781229894256920737401097400161720054994000566069721226864356790906683003623637495329534205006653166590053686923605769066216849604082757326810349725221109810166207006508595112283352251617974620576746029329411332755564869115493707307813785268415432903582905543821250155891237262513711042068457236016293386785275214008463445936172158003576991569167066978081327147793168094935193493429563502980371811096782363074777149811777948430685134919455965383800458132728153544122529148594414871275398426899624310340748869624898146109179722735052387096724679038175494488681567945127209986941173695711382317602804923902856300622110795580811276424101342823788731235875739643727445273990798588234172278423709217590789857214434689362179563422018188173130434658945368957580915927763574998888971037254721869377147627328985797425698325859378459834190647619977939322028153903034077471579979738924720129322263786083504996722698990734325625663301262517826485082564664382747524184528042710774204149700089886582085023298740366546517671189617003123614959019870532175658580385209170480648021475780157667228535782223372669204723143552065452357743023295034811111218758288855702543748338681666460763542770819166134529600064843829988889470824428304417621414790873823751769909051066314863100654238582572432440719715080181449871517545123820738522785184158997812736195824944672531025645051480591612078165642593082254066443422248015877371006351830630586933408988194118401915269570012879041035488561744872215295562019192083074559324356851507691814459502812977424199086195387493302269438239823501651808771959742501826390439634028159754139145512434314361567702250493031425103074033687413258598125016531062322419633355001957676594417390718034890781823143706292464037459940565158030329771975445046076141576698365021511679196654102871593144998493114011244557771607188828088195952884223722374998375117167100235433440846640918586985229648382246340360918261661063910104921111294292187875651567338448983925118130840620360418710413454459445329968034437743598334007710955316809706009746864303828769764294429391279667313622549616751701497527665733457811197830851577911239655532756893300377842177823146939252464528859010360174980738771177562500036713315758200527013493363514789784042324346099866510061982799237800847401043570569241459567653569794339316395401124804736350258750515423986607162344708371811520511066732663744427147697999808194053792889985217780254710)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [5983500205251256596994248788029410942145394988349890828874,2416732202847744546635873950284,899405343496781,27747505066844585657975389919943247,19797870205724148533510801257306708,101211413092,1328608592821256100855182736029941960219244,111411239535,3773395991840137655824617052785,362048769553844053538640732493340192177827450278452229743215385208,609134273763963,101557443197612856434629244,12488896484581893238355989401732141638922410621,1808427304619965539706949640551613479142622424518007662529046073225922748763740889,212794558696984766614903524,4060585995976298829747195681521,19798018802064361204413032713820916,4035508973682334453,5983521163551850893088021960002270789347196093826822249255,37635699906033354152745,6277850114849068979558607319547374231768558077180210256691,3289464025236919622015302724570775563824456434218085085292513305172945,20203696715578226576073574854597587,20203696715578226576055978371226582,138856394134090651218749632961140965422449468808155,32027385062549857803229,2416692306082340262381890444254,2466271571725911845520245136351,67812916900811567127344552717553954546773772152055861166209809608206402714846115343939732639095856112,138853762646167196249749914063109326053884699253745,433468367255981882131635392112636352088514536751428945020998227601475727977511183209118402604738435824238937838623743]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 95652489586133520183234602206656703446917725762232901111348943122508796636086381116560516901193387317287876127479081413263821391373663869987022606383113700589463030123365473461118092441191180070672789775795902770165124821367233370554435305392211739269431935640200168279983294705999650316413149498745930937157575882319959369499678685366905413374696927028404333757535880323441715342300839059568882338096182310928446689852025406128014838108945921994861787584792647080691261577449935247688837548227591213629813559231372174754683569960485152866034596856894448595462308777217846015664313099009681016180028717582483760679491558911241712718291319407006626157529106742678188085301619032186621620235852664952060456037799693476134939225137196906430912162459999677664716418730056139055537246022078966290826697299692591945292767366566154376380158005514947365432749700438818010289789079882771397392097325161582325836415172128030904557233499458886146299155924916044511802089942265119277321636614483537605985463921178207755969584456881422278760092996550577207935855063457060642201155088981393285732989361109986730119031192822509446094963152788305699223723324418376396497377214039503022790424788889064174395221544835054836422680872057514428841185268747029029545568947220569922046472478024350327350317317857205448412771689712708061388150927769497168063583575772106987131722074898785198773754538935621366243558247852571352874974249141362026103396509623083685269334880236920390743023712110276559140152057221156313146103267470422874145990838678062650383075736425837462554387286521158127960368600055007098327288212760735354526874409911199703983129887509805827375933530158126397944385340572044136580265911672829472119514928798235096666132512814971619648667754561957338421840423543993561904757841430473013464683633298179958363286297900042838042601314718267897127463396220993181291248647683485700737626100719942670977440324602268188198685462011315025530627561164061970356295463517419005569796623595923673119552481677247223467705510072424709287274493364280841195635048634999371770197009869048222991063111439779210452212468739734162884642109097460593943674088701603624486532699888434449936527699141201532728943692534845448306003775515343266124109249933427716796925527079315307123442163644351364959944342069492044510928051398901163503749347010207619540758517706313113063532560974786402453455974115475585624481396601122180433164268177506021292994418648874583913449365863748584846215574327325986860354011182417788573998550293481819733096988198189459743815869284445861696801131231467270317091696289131662704946139401416417124248088616176752382690946632971498481532303527635528607217808038130266548014420259426810896482642857371306790936399443248799599837783933268244278189467845655288364818217930076734552131615656372093451574591107799928606061600415804263786176)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3289475547184520524669160911206711596338409733988576066713332551392345,1393966071681323238699775541481266995043425,2466271564641497293737410829411,20771713129250330392972684065053799,4169522296563682141103287573609,3773381483992414502928971340907,3050424501049752422387882794092,2466271564641623431916009692269,419653684047074223209553838654693453721373265296306092198428023930,301058098604371898172447867,2535609513438380746304740891772,233964330370480523301738883669832735876,15701586729957516055235879794950007807728589962,301058541002038669656857846,2525698738240509980494467669243,1938453072505124126963317885607733932498172,70711380146035761075478060116968090661549525629389287415651598,3763492480381030438512956448021,459410703171527897864084759,3763492480381300654490598874392,2069121502376488532259658396730630276783385,1845483489372092862130532050862519951081584037687645715151152932338972667483921848,3723985993964998238824912657849,2525699947904613748608421699003,1137511580746470614784402671131184640104554291692740030,11374692338253528000999674354067571808320527815,10385851615283155049269660640615884,393640733711822,3224852227480264144,1808427304730393481259816996116392690702255590089599513473408298220514153672613375]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 495736021645909588645647270512278516185826205370090032188112761384084973832344604649639408759055984616632095219257098703852064478790758010569394832863761922110875497731683883207543215133053722541339058382426472625168380608597947782151067925328186490034861885594129467566635163610539637950476145816246916450754902573994810420073013716082659010691176574553628517376980941949991869696847815952809663150138954203048488199500347704152478675078696465738818707005629589342788103075090476497694539272323160506372293898052108943364517888255738823162037779550740667118940425331398429414845681545471038844387703397436749752036712117862436353262191579902082929428633016467153234353925836050293939162969819964424033156827262872194887634772015138076148494364154751085651108114110458286098879448888017141845722581263231444397298373085646776687792264722430187887206893650218418521232721227435438966215345630441442206295574019493193699896017059526592275491566781010743461944571001438045499580774347631760691032095603475298589563222494702870510953714331787541091598573545115949033211971599260112867530076878263991749299211982950794710146847720106283838110727320150807327149672735024313858397231019362920589837874393940738645167820851168251901967839309935476680190080823859525719594908078091904289663151854464528002194998090294317875192445692315939391574500724559135692586292959182020923715638457407907680736913180910903861947843310573388426075006223395389002949401673265012676293232534305471476322120324737775926165216281561268803065357681818539032295551420648836478765578008305519229061537562958649569086499288003045567437712095511592286414670381000928381369280750559359564849470155339387083030510952385725298525031348500996050605579465984703653669135625804681355095739412313037483236986083617813859681456471751446467275485359078633917994050793041024195850251553498425138062150933342547655492101043184012806794390854649306885973202981037440308857856809039892102614326736550473638478205129907403905188524090572269806842883363905451303011130930018364545130562932274023655151693286600721954524674802948121302684948541518881662997085947340657902453632024754702962223186932000691453091783113635578889167642681227899735639849496603750630493869400618362213151460252354707916192906708909022588624219859278871392174063729965192550994867525314489295907030287061365045463831938700238708775748183917997472323894474917327223551238509468344456403717467949755165728261750620023616032048428708666182231104144303459288021239113950933766802841135551421509733699934703016021847448708089811383529826453515609640337247036711511005850441291093127290038495763411598921516450580600062992400297177739138968545450799614084565882043850750412431817225808103826216171797337511572397754373179325853451320965618444453303314098029018926153044795612941405965008637)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [401545901518178664796789850698030566797700099401429935412467605089,2416744296976998177242364419682,2416750341606096250388237950563,19554352559233979247999911381573256,36011990053599193243275,547623098326668,218002235469401622465695805461166825104,4060598090105047969224826232465,2416750342048872151352795635496,3981650504696471344,275160580959274943604685319674409393970,295005647258146966304595818,295005647150023187554443115,2416686258943944477469627555694,2476113429001218344078231379828,251482546378110312668209013,2535609513437948295185249836918,272039746142385536235872121,113023688570,2416686261453242209024809803680,36749967902938632200112,2386998669362771676685198958513,26947666761975597612159407610286840193632695662074078601495150832736411646,94766931967]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 454022309915577336553241409933528265731664836337663808707796654724410430796797700621425330837101777996102847687883330153403482456295146892133575491215699148653621602937309978499724079508686840580226569146423167969175615438389757537330126689255804535466276564291224815045184263420310667249721489614505588151864720299200255823274362350977275226322892421601850770202073388158340579150523166788341273065447740687214536477537140652544198346584099533821563012518383155429090666695889045795649981745494790073448752883280969407472110210565411940629626300971604450767095340305124192290561192818491585341513570658955688316634757150636715343594951585795690180613620217764799071846302235702359802118852109633495377060072241547010914985414579399362254104907239924189123740271119504243126292094072785253687327795506330672258874273129099381476628434384939866911087824329447063827671381314690987449011257513990767572313755164400132524909736224126602927098432689776264019839283784587628245047674241996649163010229511193339889059104101817517664322548433452949860820018304721451749539528187858861543853002508019600265900613173992329548907384878410851063521346061203552474922189929780279253315792996286363172674197331288329912723550109388827077121588861289568213300757656274614451507215390341456301964723355013423462433383108829031608296452461100475835490221505759630491141210733996576788183146341840667136849822491437569201268038774312703983035690778101168743085845781217825499897629369002142959951148862606682396097678384739106273428327359724042176982852793944473631948810777142569907960439273626748198638177130988692512409797032624730115007805456669709014277991269432388270659707364575267565008377946329760249542162452187860104137772176480628320121857308015887873490505654025832491883222137504507303364551777500880618387907086682830575585219850379526614886343853069758137307861280501254350484928114484799672458331609168425594745563035028768104654528776300440234766609577573409326965884952203117125156332611106001535692610131473639322005835169947792216641726557176783920323081085020031628751261125781696611546211966596520198769910687762379456231097831629050895387944191708696115823104528117315252650643049118536473494370227304013563492565314125894491243073414836571786195276829843910304305540480587120708248495443536602356160538082359500426407204886178385290107524500709564422097599756931287357058742572064588426389144803966685730336529415543751707137000412100987720090099211592755175080412581507064575339948414899068807604148895123307504801495618934370878349892203359736724716203755457367850726236855247943356487347227920774766494685523911907121536546917475250798730140899452368253869247971065354617227368779291556967715900808155906804558328734731197195404378471611853333932919623317446869343582741464274187328457837548786320336749300132083822326823014303639109239180738983006)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [17850233953679143854710165421924397,23762234893601007640636,27894593875670116114503,2416681425749873643331191480448,4467905097188941954,2109658994280714175353414525063,1388496958548881500465190639003944322736267,49016833681418294042576886071536934418710048787243414809878959,9501184684431898710045929967033930241734779334,82218968284547720641939886652459172747874281857489,2069121502376488532262019579972065099391443,1181545458683631847794867552619056606912987,1334067067910812081908337646999745309614587,101553901350693110162792956,13737890662200313272906749523541115590641066493,2047343430893508856516154993875841633624575]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1752469078682611932861650051260117988707805877318375233803359204838637439253338756029902072966563665316898162566906936506684110219837147268706033105681333770416429177837868838158664516038891601192901394957509223678842407093651003914484729413922603540659761485907671956773143311625387264210561216843358865644108342175258397785244106773639078769657506273662341936024996275630039702063866827031458825692189186066537436482666737239774130812709018736474365040896357123280028310066230605146709905675327221303194464275004728113101366998875427670304582849568191517470454619993480042239783980325203272130401492477940616374531832684774924717495624132624397311343700377509851327341218375945053424542695500894414267554830979004734183801514737749269793224590209873293529624289708918445159631406732805528932010334930508190580794859893136280241944358634479580028823758933957840122825115127500801956599929134379889417743377927427484910113125353204691411145096776435060438186377671980642907310656854270444125667304718570568606709206512717869307529516411908468767111086189805238581536644806405952977645806094559553387337617254280910016516457706295171996135662906862098755560616001736134897972714024716707926515640877876294982348398157837111235662971055317233249493725362537363233324100038572738033399926567731338681764746876576314261187483513854772338209141205064880506897282579356979718685668069435150523071252588655332075731416067750854259098706927631395204050831457798132698787069353782759981232897739450988990691853861257493534559322722005224077497522706106594859239543924239987733843010735981645753685036634161171595199683751695516692295636053883411107918185834027441903194934756173930780721223590540576120970846836559698091907515885740300227909111387100690870333169911189321329197975970592573332408871106245765815938751552826088332333111674409217526710143858127221945169750584455747738081680611819119484011470384720189752402740813045237489584589905493833892953514246875244739967204964859195912261667990798712454531663547502538913803330619145928344529077694167439515591228344303287248957896948678869137784541209235384551306982511275490341483177450291755428643183007181242651713604338056877748573419525807358760371915771587582405724584940711655169445909572557436642189688993518872987591245123297377300543271248891146021965034730818073356001853749424001132274736675053164649966314426771244720552097722536154078037417795304053307681538557577056673865371223632675144008178391705483546756367005525290782297447580862298675602355121351256228195755956211267298288785773234127938750518813861106694362020010381310150400786911166361635914722042795791265984421583420575989977880436283949572730557968329279221549106735992744884441256997499832579526771837537244050306573045935904095099794600172480387926811625668911513080446718)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [257530126901150262483526228,3405101791461778005,309522645683396082896183894,138856662036971860673801454674907067695233898455650,4233764126655849179,4630230433353638620,5223331519090638547042255131475041782857476868233333187534,3733781915305984529824146793423,362053791946310293114183997393456332246768605830449277855821079509,20771713134087215127826616226358230,309521907705489559727776727,362053791946310293114183997393456332246768605830449277855821079517,101210498018,110874174435,20690533973234595540424794495198180,396610794456609841566688783645651874735880799150534359891820127215,170993363009336610132086744056454605471280926800649075133882383373334804767743]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2575182415658224635668896666487354403715160640131513172755950191952626101155575810378048348565705448727910382275962778809987516710725890690157615512497006833405172023129740151659842075278145096744555066004300292761142411699558566842293982003632702491410019475188863035618904426121890650076086767452597733439032004232965212919217710263897385156822298838384941993317234316206030781223031034057216507777177837794642339486734566210830098096097664207575156409099587266048761086234761579333438249807710902723058929680585462963546920041389981284291279994074894201347180612512454234177907358793965615040521761194578156372243852305776923143993592180811071402698512118732525733168875488874541433144153153666859439633680549691338474134837129821361044412330948970611474640037550804449083684761350760533956033915163042824310084624377884496769331866666305590935011120088354713965750799111415577476655150043722290874576248278818921466133728882742536130948424593972738279900709769676239520321724401366083850260697881002999737371922201490406840395513589443375658960293389664498389400550758702266836158865150287908681100969343647280165926527185736398048918365457463368516012859573189512528622551872826875100867322119591467457433290857373561257418068501685186076336992560490789174004644292243778732826532277805215601493776962634148886786185160043415190526487184772221862229045640909998093821503010094935627876137545659308403639816269850037574519652496462254397947301176782567559386044821172675071803538558500252061798800951007729871377940364627044263656645577521886724944867657409881657698134471945902533643318963646924110861383725643433476734874101424785234531014375836722148657324448912940688284361592289576158111853028194656061815440814182081474606063268665875947869147935838314167792324048639432284557517667671486015542420950142182545571268674093213997768654061601644834508492902847869653404055375045064698837499965984266212674014346194395679407172875224078744154352855336212382275090729987461912683931948211429579929314783873621942727044556715276058993425975638813463594640719176375248252118168644287412640733978778128032601061678909626359702264244711839542009843617151660117177380997360476295679509380829858279317812113904153403116814555394871805144410556557318073673500740617290110835315525288184327882425229979275705032238376866530129903430424250315923045489756665082943925961926682512195321595154271712542146505434925999558681014548652189625651575016757677280296327109340443533373112559674125992349200940846568509919804285347028724959547110524232269236098392916573225915712022848390524358540042382440959987925744766041819054692362211724426380779972516842780121848219518279199270186770947437448997173382151212027153469231486337093858385614282656744484554402309297938307044310518010129546771672738569186)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [657512785388624,2337513710559841927693408281791,114634302656,309522350427347328759080129,115168027843,101209384132,114632467653,309517775202462680950514886,2535609512109710710468713063655,37783526058004213343483,114095858940,85080409446555293239122726224929236223,85080409416844732296273599627350254848,3249035627183230606618121741476306278621972607095507795036912763413839,218038316500978021690284035900382092128526886284437699919140783408931466782107,112486950300,3733781919438559667069225149854,49016048974861355701449546086782080577020529468934175420327340,212696033321576718561003085986099111344,28558900489821458297966895062099378,2525698738978848183778019124659,3525797111177821447951516575157,75531384962498129181355072063979795619582669048610158486365628,66719191320319123439442136924237335741454025130210142474954315935287804497007111137306888534511003114,573444380925697239607292255342677191462970041654584808109870279805047902292566675028209070075856583042559]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 508714498639575913478819267126308760953485220710397088308878532931619310001539795602761278861730863338284375933819198096338666031444567270266099085460447135603496984770377832163296562903105097558619267073134832711978286834167255400087606746401763597091831757323271608926114856700648341317604760784589107842004316837034433494546115565142795072343367781399269029995207888769395487572678550425002622675691642950395831682387049439279367495774232852690068758180841947436774069424623228175150064958247187954776108216048214369097321459546224397566248422666692948738813262769017498289857335795131961209548281177320470324126550093261198284124608309516001258818857899987203757570352524459688059165681095248319174238803450628827997107508824319896667901167789500497299119668898619710490265940558303032668950125928130469897289475935938898016869567056102031879063503495389458017578005555318965876344615262383599738381839279084698537278254906092587249231879229727194321041675840565538388738985634380314787302229907013999030506270987093155571218315273528586666346977514430334554581245675605256348028779872047990000095218393490705784562054072264498730142668406926095776405701406891367343757488455019276486217310370870689762520548314894520821665006081229942402055667438149244596489997293494064108980124419755041738809138238589768689753955508995578948302727681978168259330413228297537484405233366724570431973082753610801094352154796124168558942444548407626398405592526711496048007648232126211008480565290414172367007943889677606276336916892109851473302184006620502811346976646432305907096231026468768138718448821867220022285422579465486570454781467844350689372137809544800566544261935038319738050758117488988611134328981141422647757128316609308822200533958738282818120191323531469080185419703265193584134314750392942735611494120789375745545685726665947262563550669191670375084952927889512147626491894198176258840854035300535062720672991175661149999742762402851302237322491652635626678476843952932048664964377035554165483450378789121566878183341263288504529056654487329199364126518648617374285151052767190685414409916445350759487737985363823480481692063641863959047888420131559830390147974388960085586297079353134315321040429206934237594507067608511619026143787745939773367709712133461237432462585954428514053914927180518306169168366503872072128943441645994792858215135705658321573567698549736125554912280771349180971106001286533895922175875882380552929963697012176449922216920702544992663250572268766524808610050331515288756314996298939296744104296053131951500869489216886161200502725414321272563453671992665550815004039211199486249712806928662201224326380009412693475818894682336762377208007224276832039247811154639628059337699789398574977531677622588279353084791368898024103155143119913055042757002478438637339824190850788444076146803345256)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [396609387282256687631677843274486809301341632547116241058049173130,169494257635361510844028435956245079691,170161711675713076072135289223885760170,152738340438469467284614626496440655161901146318521,20771415992205140432098727211345615,3249024104633591895738969032540146130781603170516466408663222191269757,3773381491076774974126438885246,218039642175534779196422516637464435165613134157647390769933866219687785932694,3451289530244303698507900294531632000973322117193795506415676069914523,26612432974071876165585884099520418,44195529033331898708514649192705760357640550102715283369240491,101211875244,3535711512562530955135843837869,2416692303573204730794384959407,1897355629154224372855738337904199677720979005699923930839612065838866465902700519,1897365580147361619103059286820128960110604366997153856258032425192799431929505791]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 31336969883480389339834812377447361344233694674329586792556139358786807669635901032949837501509876272025690049912284696666494563170707852313746908977861431321566779676883249593226795206179454731057622431004051559214704022934812080202422960746663305407540570349092136292823072993986611969503519606632023977939908020437212006254995459250287148436571699363094296265223473611580185582719894771979889916106854223022498926357480196785134448813381644029089260642141524218363468016105458998779692363058977065191868214652175577797351348797173099435334009556324774870057519439723884964009555241139451357785825995291529388154327859905060284479317248791656654594466506995843046582246266739882027523568206577938707685223937267037728136911688423097758770589334780106512251294244449918014289735204934368479695928186880623012347276359003747604943706043711574603729705146560899466810210923053398610016292709307200469598948168344805645073480203289079160621441569403881623211880449341670978744376058471612274847726732585134007810755136056569616380158203590913446275991059234951035263902594015949226519893672354484493879416777770569172498596276404493224143331155764337058633912975981568849351893060928926227982029946673273938944868519670949254697503938551334547714269634023003671919837597289972433634546999514061879560761840707503751675502069311918592750870807405486664759277553129089810940657947318299419353407593121414667592474762382095880977373448073422456446319442745735290972570422403215786214868812739371054153492525249640230128107251473429106020209134186927915472026726403410210144734275306633407911067362000424117481883621171528407511518106698607717803075542896918698344832344445958885107372993154449518484617151742946758835916099945348341743325989936097700269317415858838178612254211267486264434570971091728910009848930909887492947436117565323127157035198793035421440549106469853205513198870531430046058453891870126241320985890744329232611085357591263558991034160249932271760668682224443210680204310612409551590451194556458266404376445784765428332999839116365674842169599210801098056673814022598574487006858282607757738246675226140653337923209134316991594903866536398527156984770971042787738882629146882715173444304522394546595199097058964940980293360097327390140782405208652133221659874763855874320823434809374050640820330853673046924704186520630919523591689720474365493443879914433304298979883406917758386788203739553312556545367733889390959537485612018996677996230238478838714616790798800993851896644834833012797121956976789031163199723699734333632688430518628971901929946958961282266763152991473701288429286036574780031743821307086273594999541613931908154172369939677106320550486987543241573735385598867717598106885902522181085917368653878436585413251088489278738253)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [396609387772655260708762277949157857989440571305112760156801869918,20771693319789193640304440762837089,48414231798084093489408890906343081141687635726707202262706288,1808427304619965526547734118753295304485440691385708017445999084052783941917223050,2535592584787088904005767178403,261155133526665655663470763,95841593685,237277583079404843588110059891242183004,113021462877,102284044638,696981373615926288814909220071280999541092,309522350427347328489662821,409779049004778388589050862951610904786510224698656157937266993643,2047375331797450693488095628601432407681517,111949294062,1377625206665866490512593426943821297101302,757357465786243303814625891565409345887389670637185535]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 573348742893130863473182770040363206784647260268444013509619632130254565846535387880546223096096475631812533754360676822223801719476451549476332765634611202216868519625478703431151833599196086554240791248426052288975859099072066795090553907554599343626294190097380491236769505374266644853764117031719198778015392713864091467257197551149872695457836934240168729756305457940145094337976570044057740369515171609830741425701563381610375340686671754998346787410239228364733583506596328157728872708792421791232541460361263050509818967891755051283354094273865574750492960075015756055399413927513523560202244284728872938909674991619190673353416756991027212684727188023939100950815959326927102835159260409264584939920057630345730926065501059550474416769461719286495838146760931684820950960909250978288110858206905905415450685808253600800999528052270527467282475308686013802754591171195733588368604496001504742588028748665422767519853709529629010482414532604030938487569166139868636051268003514173500124658953503591258245455535640708315907725713287110104418907651504492573440278484328517815191357850942855530569677720765537917054157969092310353913999713943607042771213839011723814581543686314105334240130899320332523686862808378569362579303095667815487579391937848435771733160982499504259686243161688782678429045916916958291716044516856007915327476291004797422977249255280812112781695455161088663139332845550739135659079140578054850602701859309427277495664490165106964035019205847714134550455712385960572036723543081207831067118681312272663044432943775493051809070489155480299398956881405717125992553405281196966247741078923625968522003089461862642285155845931255197499218013662745679386190246052104363345740227706426837992228887170767599720814572667106759737710433682046961259022111402984132964360612778156215823033285647113839556217892636895860928713897648162297735911185985040498514576795942683760637359433093371185952294049230620585711762983856318353499256988298568130048184009368256825548433267836746353051562643705411887295979605637392972409153360033226734404404712408954923547742204190514358960490608962460699033516783348834392282469235850065138865448564622899086084679956045999795227171864734726032099687459024190528519438217331357363994510031395798471137158380979583323083685223070742655106965926859728857948343803800536936181302707672361883182779907629245025110223824248515508882937188827860828773264974697189645244614023369748243973090271596943065192576642350593023509880106989346027866065175557278367747572734557575515616423406745920011517098246661017549257937665173667788715796152196435105718516040927649670496934330920805717897179097347051063420012092948509014801155590503910708340359029279239380652521347847384857365871805583642791544316265899450482573713203553371524)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [48414231798084092463536494830629045808994155894771963463346807,696978713942792046971073328147257774090872,275167477691614204853775309866681641600,168167139277537778100984269539244157743,2965944657397019184680683026084984677583577577533541501305934229678970,3356875413851440814007407866527407785782593133663195618103662160784310,8609116764865172951459556796577227566078405565,24297018692636755377303591762002041114157043916106709801495131471787207656,167502200840368185860295686196086320107,2900663432448322541,167502200840368185860079440819627011057,1225162753520471738400237795981076027714556,295005646843743204093340670,194660228104317048376273919]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 307362308535890443950270480594406418114118499311918136672644289187783216446390911294720031383690872623237258152199113735290096383438870765573010784525223196032240787621109988312486054666926673716234185008570439940800346641018658867245811277127996329684405244705759696800058276431728668691519300852275357635290092417177724985995760149882047091751088127476634929265571991344053578530344660610550025873987257659131806512342565473328796267518331359893882720554930516936529605622702839160891784868250494521894769513813564171332330054917717559128710443435359955593902223137515287467875339796131555840939344463588304650766900466687287572459731715575645523027358366523397433293352122809268036178800752029535534477744411102125051287220437561544657564594255973921453204188000288561348467516771212688077930391568514698209139565993670570178769517820428284452378647494500351313385849928404720935190913153104340859687176021976111870737652343617610257714969289315859896995636791943536929382205939742467220302216098159254329350868400622110767743896817530446659859314245924112923566258388119752397228806750771733159063222396022861179685735653043261930836044891628508282885387425274989302542487439179333778017235101463334032761795613318538768133443507847981688652169589667001622121471293468766662465675564340170965307081669821659468443501675715052316284246448697785016114082324045432389041257135897156748677929917772611640454560760492149596396331244126526522485843016809152564587984674972980583507247223745907764720103099705892229476816890828818373107343093916684487155620144329684222814123211918246572612553217876688867280063673846919633130569567051664384408361883833871971031821878458223196229760623601754939537805597658355824768540196017837997439142232542770749756524325117856194352312104017832501795688164223391009606592007723357789031100890754181055778576941780376145465918277077176479855372643204791902245450589205039569301151484476268612232831477493343891171836470446554643283302661531256942022545699609052437000136393455865062778505706367824072458415425443263362075726759344213787080182482505433476959454791802215214185334603572230569344989019955050747803603787691563023424856856910984205994008879749301693157342779099195158858948395114165975183704178116421898490343260074377843736121329035063465932882960574847921635821833150057657850666515019659417921630846852646753893664784720087079854019061802230517395099205537691591294757547772272821512324942633497685809642381729779884314111599446672639722513759047988731560239014504291931034173985020988748927839141919402644657637284953876086854331437721748352546994498686399620450396361839539023418322805170773975363555034147348163131421487416848919900540231603805211434644887831644971678131564846210412372207542)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3486301506421700763510507580524,5223214782010412834886798851522408012790707065329299893555,17525992690126003298043480203373886,302259202013680962824383808,308312096280054001072418158,1911588588438081488895001275760,1808415543712637171314422276730826495030253270888086398953929191130035786271042934,376352120841972533445351104253024055814953814917068239095067375392049542081916,2139403405146746744934171716990,301051014243997462827773311,36750112053307322609025,295011697808224134318665090,2179001774795568617424694128003,2534542728206205372860538388470400877060183740378397010822096031460745,308312834257920928134245771,30506001942105612290022095569300876,3763488853161065929439659830671,301051014243997454774676880,1897362869031305682240679273038008524621946827018255066628881827934422515446853016,110876405145,113022512538,309522645737434884141362587,3909566521305738652,3441099793833667997,3909566521306525086,309522350517476503427231135,3333000191993851297,4558164037853523362,2535607095586705378292838968739,86177918372,115169996197,91546627494,111948770727,101211352488,309521021829358088429120937,20528264756611389824956225522445743,111947722160,115708046769,116243082674,3441099793833471412,305890702523649436389354933,413470488450011326327762360,538817878437305,309522645665377284733545914,538809288502715,3367343204000553657863777168829,2179007815440115920856705543615,4053725690921364928,525612734590402,101210303939,4053699314453065156,2139419128709628192471013141959,3367337156567550485514051792329,2505891693922505007149987016139,2828601454055206349,2079929089491877701312470166992,393664624471505,3367337155829644656380692016594,372358007887384040822156756,411048357058066173695503830,3477168178373078487,3477168178370850264,4630195248981487065,1916638458125018507984374061391177277517277,27585225974511820179247453560253918,115170389471,3981650504697392608,3723869932510838033847187844578,4053699299419368931,305885389230775280165596645,3733781915305984538622387301862,309521760131528172884667879,3367337155239348846021986364904,30505942512520507894589773817064937,547622561394154,305894982708713084797332971,30505942512520507606339600282037740,2466273985887697643546584591858,2525703575124884535462131936755,36601799413621196598773,295009779743183624014015990,102285094391,309522645737434879845346808,309521021829358072054558202,4269795122701577724,393664624668157,305885979526585640750296574,20771713123204816301605542233124351]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3829572446428301109581168464435097081443016554020484864403076142567301520738838985254725106162882952249811768752402404399719380882555898645779632733271899906269799051378088934936256690182899314657239143179854738640730145342795849053982463774760912501622317654848815480660933501708688932390636834208048693168749360455226373493051251087667648407881942041820716883680549332461732325379849583748740557172587533735941618140116207127324063935784124792968645325325634177125665767630178745566214130929195911902963880134072348793635357942934851500097324732365310662930654810205490491963719984040310397457849756330375721142526822693051577252041957059666969693721409278020809164217133523013099100329537780912672411709978331102827437185087880659054864085594529577998218092305864411153482013455272878789050582101905131662873419615844220002068238562003621907914386010245983624699209989668008441227976119864836456599793124485437127160657747038963400328505142873371829800842232526437027301496370481402138328568729698607242794385583541816558010566389401890279142940060320615093195041369636988463778406949285333145244544957392491138586498374773916893953057406650858830471660779788151400422605275746644236121781313492735670384977930487341319030665005530477090120843117743581643341566505466301334349439437797973830734663001022311155980444282562881376845385007109363715609347867138554673747058745237287704066739944737313533246426600021578031197364627139074588640229203066451800753914960060357777215902976970089327660130226828312848702883771245082815575923514407325901674280516367908957836904789102075275439225710171925943237247152917661015270600616737013139649105830766261188848437213399134197954496514119654223001927727082153679801719241198300041469205989178721792272763915249641235851100400614443424404164415069664674954101455065698605044354666485787199472772225887730389365720798621393672658668078924571688864878571595127685400168653945421955679776520199026262734766590283066144119762731203909723421950082916484471500965785190289074256888586825948932776201252089376683321061728678859135077176570963369323620701923164515011742034851250868990681546461421787913029858574471174978377567802946272947490219639058331057523223340726641075735347427411209649160945347198629929184504768031788972314834612092410467236111832379880143169476547452946702554780109806584660862850871836731840249116042745637924464747092116544444327853111131572469766901581100984493727508061601170648577803111533933939591855189871466156663693192480067771220674620927154802970924801047452611063780893328452564220699534631571658154065270693795468399757622755134678898076752543371686248792883310645576358791328896331556710134950704822342829124977179881933415453644817321941952721963137695122089205714629598603885719012047168728402985686039039054191457478686559685656763636384876134126489008955944287385297581427688005711622843730128730800993132818297513569823154921298177774588041306229250995623138777256405540759163527165876109273264154491020469835437335499160772363195945450108708007074552071360418862764536892066519983215716107922099027752)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [17526111601279579430322238547602947,516230216621349077870456324,696978714916476474264982386933970236354055,268405146561409287078227464,327668424650250,249915715753162148540145622156718157326,3377255187534002279944459922959,305885979526554850129718801,2535602258555117275268959972882,3763492480381246631094869962259,3763488851832684163550658047508,3723874771756413820453822180888,2535602259293131199588933611033,2228519375481486008107172146720,80427462354874916752865515037598035494,116242689575,301054408678979835053256233,113020546602,19797543371422103634332423969353275,20528274693979708235415436524564029,3763492480381246611295070236222,15659604967093457588579049094688320,301058836167914263832047169,301051014117890070554488386,301051013685478532941753924,229719520333741153487629893,35274264416836689210950,165506411576917374084186690055894609482,3188933404172627531,2466273990020489103136084241997,4238861454876626951274250382926,696978715159736631650144885105955707694672,17282524576943847496705151156923989,295010370147111160102137430,25963356247833783017090301526060631,114094943832,4323598591941193305,18256347678913287934654244387073628,37783417958417406111326,1203380024952541197647945583918601238228580,301054408534926234663267942,4125695326173933161,3367302095947641991225313734250,15659842680596105442085650321682034,3723878398533872664338930380403,3260977809439731316,309521760131561166825893494,2505891698054629703074910252667,2476164204180790063686679867005,305894982168248144163712639,229723652836803212342013568,2505848169197843091267099700866,538817876078211,4630261234711539332,3405119383649791621,3050435380791725033106872872582,85080409288097756185361073678207037067,1677039787589145493184710281564888775667348,551988664086166,305886717450398385488670362,3405132584231775899,34399838300349620723728113476447903,4630248025539620512,3367340786149004507199608336033,2047364698541441415170712255066095569481378,205376111140952779020607747143664021160,85080409565408419409273415886410100397,3723878398533872664343494799022,3723869935315049426208776007344,111411506865,3773395996563116707419159277234,464033369697972,4129922732009881355036944903861,32470161110855148252854,3367343204000643734258934492856,2466237714718043645774659858105,301058541290275644221697723,3525793482629348993020049108668,253902021312825652406759102,3763492480380868238557358763712,227301668694507496554770113,301058098532389076026011331,459410703171492704633401028,305890112173789270858411717,253902021276796855387795142,2178967920740494672309856382663,1851340786573205404646491160347910930575049,2228553227175755047148752350923,2505885651211994240328923131601,261159413819881673613487827,2828601454054289119,168165922382542031209002784850960854752,276872497293144161027927782,4630248007016656615,3377240671420984715371491241705,4485992089236025066,301058098586432271553441516,29517763210385475907309,301050276302176912354684655,4120019211105230444888230473456,4630230441943576305,15745023091536398202709564798879574753651928825,252571250958863290673269543918372564732,1377625204962054981138424988636404317826819,8609116764865172951459555762766826943852719883,3981527350535794444,146892432085930503468685570847589281559,33650464503393553624856,94768246553,90989360890887612697430911022711485025384006823715,85080734143377154207030551772196122406,295012731600610368238530344,277818063068330149456789276096889237291,305894244658814945802497837,3733767402735228284338795327279,276875892503018377040211761,2069121502376488532259658396730630276263730,696978714916545807370400921198742957764405,3723878398533908695342758244150,308313424697861878548541239,309522645521213707139395385,2535607095586705494855033204539,309521317409670403855232828,85080734133502650473727616095751122751,27666474501114692461457323891502919,3369037809536085832,2179001774795568617424693636937,295011108088938316237156171,309518217924320462598319949,2828601454054289230,170161711527160271948743985524848078673,3909592909584805714,32470161148255189774165,37783490024808610934615,272041219575793519569088346,2535607091159018465829089357662,4486128434318421856,295011108088938300935810918,16771407327461332594134554514840299200068693866,33798488866542830006129,4053725705950605170,19473341769107181990339800780910456,257530865419563517665390469,291385068013400438760288134,3367337155829698741366789123975,37635573774458804383625,20203587728492718965585551045701514,251480184870609704674930571,37635663831053085716364,20771713134087215055784415351222159,4594166460012507024,302259497341747723753041809,2476109802223597352983478251410,2900667843649482644,37340551996411657498520,3050424500902124420003460689866,51428270743479997838819843187676236007865879743506146632544214,3179184777706134175467579650007,35274444571820121534424,4558128829587927002,305890847160848200053207003,82955775964,3367453216250228667713392881629,3723869934872273547238477410281,1388520223608808888809295494465354424266737,3367308141019678125708655865842,114096779251,5174360963117194696409208404110017364249686005,27586582918801562721498048884256760,421299991509360418273810885871842098247939841229174331309853257727]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 33503188687686903978074298968859053423740331375708740610997413007119310285218189574749886642263358498321287303642646377662403157049464812150464534209495532285805025667583216364500665830174111177288711003666244578435293083106396115358905356852808246622250524694427524722946379221038954859550201232040458556298640908785900597231833815992012546955501882615137816233342960269576265933683581026055541722991114530210614221904876964778752112547505016038747530635802506617686749055362953342529393837688594432372281366331261113303218379718643505351558138510918908048196090354435309588845644295701254733918516143882281261065714931264601960533867015966184378115834922055764366499982274626010560006640858469725578524857386202672814231368250349515707655070915225429596184399802947188769698168420527680930086457077820133569374233430266357419269843944363694233592628554947395935579312603278588655566846704501954354900151634772093439359074073930760452162340563445668285464125935506291348384703385593793807943513270338627290073280689978177330970279018699157706586727707371764258462305838609189996694786914089855872015915770904328185444091728453694119736594410360492212814304252978414123403590485914947730691319508742240368488609392137765180541487736503790823451523521937543674962424763581525429046723244444066729358059379914024534924863988653853803593237273994209627379836975152264418678855430457657435636925685226171888785304725090631551051360647617974325321210658128903558717910755639671388640554067531906109112109120541271936381276981288507209487124157684069145595021090880711996301386391201868957679888635543353107876898939520569383961360688470642749383741489113544842134246194271815065809894637282127653256096302025493163987045266499995271659906474291088953157638963468102262764796065086813754027544944013613259940987639317182472508802778684524737751733701042265726908216844102453028016318270565451274641858035844744521181629437140927706586465610948071480247487128334656637030229233470866976861049449485417579566993134328606316263476097859834726503774700188125679010780298202547649609542692669503532309783290898724434892623904463422281511961097060913399683326139480408545031855909970983498774510863544332115672242888475839711363328084175885752119584766479564684894236207903194898319046563949490234867325478144105991371342620763277097936842329674404684997032061295969193581631279149254047832592891133124395461196300368790831328490968035476019551474857471903219866982923123787721328526372658819612767793776632706519492169871180068891817451841718773234799977763702875819173387334178217851689591614631204571377184382699384106795691476448995375781474646697997222446836946099877962148002372403595962577834779056087391385701193255612056627496953302620000985334710874345776170362128713577545758054228950845445959658323568655078708529219261161006899288204408481863537618781569848872552628388614376721653656183504886341609254202269397130208122247668629400692437401240228657011730136234021269787859766030493421254481804110962780804937246765473275518800124272840292459166575383527930307391333058477075037537062819123677517080133748065593079743157455967531958210998811104924722410879180574339017862589772757959708718700560824667698392775210784126931171371706723010086041889794939335085335272192686750422042743556502224895543721065022426706181710224432116720117335938306513282901139497681594524525432859888589130034262648483769247712014622712761329000446)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [92450550317770448442128604820011189468747425132551,93547256512145769936977017393376489757204233990161,864220971413528,3729330174547210315,225993748123297664182642430146966597773,4269801720039977103,4558164054496522384,20771653705711036570010122649645204,4486062439458418841,2476109802223759482598521221384,20771653708129330787032541903139154,302259497341730100159820115,301058983327531287866421589,696978715322035523773821349377396588556633,115706868058,3050424506805154581182138691931,3152895787706757469,302259497341747719458074974,1377620552744614950998394301878195066909025,2535609513438380744113234325861,35274372424054317789542,35274372443847674573159,1377623212498373719080254356883194757394798,696973397598874853085415211177519138517362,85080409446566175637804836508893458803,4594223630059450741,4269832506096922998,766340221563206817309468222873933697666534052847300983,27747218134252147847545,3387150244924393752633693909371,265991427100954327112659325,308311653612226236653711742,19797890041791246993900453969015169,2047288275395967057894539212131096501957006,2228558057861086761056303722895,203564305562019400883152188886160581623874743233261495692127074329280454472092,10750184348441792251506789389638108271180984746,30506972598331164416485735612035502,2079954478262363281442927653295,3723877190198438995841274098096,261155133526670056931209675,2139353838155034741221621412301,3733781919438559667073520120270,3302963748040808803990238553034645585418603121653711279384686091186645,85080409416835059856608916077070037462,29856974738307892383735692444316119,3477168185889272280,18256278286563715567167150199845339,696981374102783347463882910898697907352031,3033344531295601984005284771211661605374253356706924621473179169337831,2179007819424666690570567660008,18256347675286510475810356862956009,206279508206762585163334308135358283797876666098300056240267575782180971524607]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 385335332549059639861826645327923902166858582155994988535103822544182853561100756983006889392929789079623704253651405488730519620293071399358136335357853019309901794173002208964037476797101870831895527608667987590642466690754561861983905663494938002318394678984908966187749304696159582418887321934938970317460392304310346433320066235154385783183171983254730616655480218360338455210644871541984788347838954190880113945768222622043181157952129294091577673757495926923887217210103140702337964973504687501860132507112782058980574912031475846459547334253393489143801594190164545736574580640179588319095693896057993111527651777490945100200743812616908653378354210251632154749788686603544156640899091355021737424501085793437083917268435043586769954109355695359707516274016178726752301403592369315076573256907180020640778021501942436699752611612812162032797886777794053553738839203145190169191323286791549786199090824988543363261972758748643276442233839853306761203536908283209398059829565542098008213591425366643191158006720532730514711708550375758218065237302245382291962970316704172069421446508036983894223443361268452607635278337717381276824504013407720038637141709709035093777942587410096941920287637466920789856202487963060443411508986455854195164423491121786215989843151618665409359110245732199747598748400400001959325587485007442194811237888737926375364290039929700869356315780300829086822188203760492595131304936225385084155047841645515756332818803360698068888934710150530107790989187865055833771515387158328967837555161132517261024689996145300755846100473789332643437676969599688513979642400963151119616374829482735023624054440747798880921129234345642585888323406541880529526200057709563532930586187669477694960867742830041690409861579329605188534907964474014423408836067095835730719058753524010582997220925456835200385754784835971512416806394362641835125424264752198188881248392931066682198394934014936695004430546172899558241903642225551435135265840036760127660309070419791086016476931857692665411909286207751074535559369412696176470363137678268089128638597296124943545279698248267336709688742724792062682849864704070382868084905688461398325917349191792240467983730511257893341317259389343092064110621571479259656034515308112997110509082570432850229144515915946347505893736825443684812066565247151224146918990563263521579792865736720942892949086885013155324224025140627331014582829054439611723670622498854732907510946428094691100556804188731624472418690442264483438577088967417525716663517982550751869462116911751754760907662817239500821459510595373270516870522504302530374972509341604189116086851195531528320604679502377237641772089794166710391987295693819063005752538265878047783813592984618962424008738149799007299416260794926813364475592033569785202853230015985352195830192798307140662105602253583288332939606303111792389410508859249690828657306583320779717323488372486202906240845645538816246614939030694771790298529689600872310540301035710743134377111720500)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [49217995226991306278413512671661939360967995473355367828828726,3050428136091370625695794999863,502932032605588156948689464,4594166460012507718,85080734133502651802055275002784920136,5709649635920062280552764076766525960737665613,30830530399284500837738250574934689,6008056057977921606522897127299630663239691438913839313618,313126546044700558807413461,120903798879048162997318358,10151633632257964753967335595082892006427267026009473561310,151279871043618473493724145106590477321612292141797,85080409327713050205361769213288133352,2535609513438380735317409575664,265995560126508718927524646,295012731618618159744037749,3525801946881099906468214354808,2535607095586705459666366149520,20771713134086034446171294494176146,3377255186353266526451082474388,2864625854103827349,2535609513881156660471224087449,35274444560822589338526,20690563658404404396544743397274534,3603145814046978983,3723878398533872664346716025768,3260969004756775849,37635663806857926161323,20771713134083672740419935598293936,295005055845188785660638136,2228553225847157128276899804089,6277865079163396843241031346426466256514168246322364036054,2228553225847193157073919128536,138854074753141507656866020903814147242017778775007,6277775276464138666825560311807999550506596820934604927974,41525516543454031741221571468863558953422530574655747077846784515290051570,2535592584787088904004961874931,20771713135295107641551540827730935,85080409327709419738482046385229804536,3289483775310325736084339311968999089569367253648347078874457706738683,76337110006657414991288470151136430275293947887024048817452031]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 60586634324956521432760998451439780198492660098089619610310556112282081211359904641752548431140555715166803976866327842084268328006215636981873305980349459618142111949031109926887363046597406665088674749923921936923763092575664267359988188677162389422998399582305838522843228910434916100215705274850738396410385075300951791628115713698286158939745612717378354954496098795003883695258533009021892167367800360158507002162606579246234385134969204745066047495597673207863846227844715232826881769875912531729550986154350127994019673352457748513298162483244529910451660231258162398606745703630448352793242709379180254948414028486562781838836496207250524809725103423669535221377917425686173182325613134473073930300095559396141112851288290720544814450084574110519245552101553254096240203486983215763125422852094785224364399894548482250384804594119660859166484057009806898203002392523200368164566472901190831572176576990324956766380440307192054347926020840531874000400997237973272071737845583416834582802656789307456340160657028395028847786703614931096631203992893072202131764891717772587549391898013005919483539023805236528210950868453489251614098173573211654352393340363437445443000335736679971543242603429025250869220485484900486118649749462893013022972951608400001595184857173540304560426980910668173439061740520733589554268167298325495070102714391327686826237636378026030702783800428346152736773760234268317461953865478384555030102246503787390998910930667627260588612311103730129888890719724390897190461160292379006361244074997763873818867121961548040821087287488937700239125017271336846151816534647038250945237097700174289490808172153520634555428964193564323152542526649234061001276534266641180005023322435941860779816904299209781826477968663969127924632603324169798675176886135073068117132462766941174136701484010365329017138047995553295533449436687251532385893736276268010767484908915967457801117954936598982058548450049298470807749002525207980692938353005356871779666896914259920991570081164614699472496487750439655316200687903745467566291324940185630796121117845341945504220016425455352387492320014338174867688768936064704054463312856471858287453812161866030767715845535365089411086971028978703076620503498214940657215990212319771499686378602564393704814659488267934585492918202313936541368933741033259203304534978328954253254056512835208955447291412048987541273258312809858499057642806070844311198453972691609383768814828358876912414145078380520093092125392399263848647801754290479881337639753586472499103040342590800265208200756646864206448214143537759441277699555162547675016963455263433725077524688736584302136612392572971576144198499606740982446783220745733038285408523116925115510754373158174894174994057578482930338087754163147788437244027192496783296725657957888971403634692548745700632912548619351442200484608308600293859693471817882481025617828617407367613417368558536359231082036721685707467775625956391958149121948)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [275160580959274943604685319674408875042,28272990831202523395654980737227323336745321389345133002674834806694622318,146889511369394916912506330647872025716,20771713129248412454085742837118070,2525686645587860679074663118007,308311358410295443220346156,27585225991437814761618774327342382,170161873994446093104884662605880505651,35569538438201992590796,37635880019229707384270,5709671415985387214280922161650049456648631759,3333000207026238929,2535609513290770745133011088850,295011697790203145453450709,3763492480381300689676313408982,20771713134085296324112199046673882,4594197233455871451,309522645683371894986716641,3763624253738522689202814825954,2594233920774256099,162181069709958823165982806009686144484,19797810766472360037661335134025197,28272990831202523395654947853128262069614491612424066002502377670545913327,295011108016880720856888820,401548312415811243789820623575174530547543323203299980319121356277,295010370147117771401082358,2535609512847940792173610350073,28272990831202523395654947853128229391872063982668298171105862437092603389,3451292822257950727125981050849521895477703733340973158882988719224319]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 54114225398335665571500594709282186812143338720919605224917193460694419551982192862502731765228605286762722215930931442519854398968604704761576955034610606104846058095100259983126057802929434122473228825657192524097164754917145621207939210725482801677958299230879204543209132360259591725226897504116444797261685715785573617996237801048284224723031408537075174980068535570838821224988068467675004728508481304654658322123297178002660751054175322239502363702158635186029688131955602572317521468125935296690865867817422710763603404005064856151556106458343737653134409707611237989016192868944825950210359753601091022557537885973506109013457375124274455726951796368595916988769231156605459312932736211117667014889361267597945942841558976070156562192914848481719814950406277410749744440109909239175456360255401640059810019475549159631267011720322272016248149892693744372019018207169357306082748067224216610545617823771435977711006639844634934195336544505121903069549898176938297212506309255227368039798765774613141124138174366054789182573719521671605458623917814576818640108933347425942207731089702824744682465216010171128378472041446393158693294963383893922976876564892454562460599504179732102694510401273930226072881205457381901581048624351564200097407450901050827321473182975434072710039625004907777829947228928417898881372908649877713401159371665671871843818475921511669520168891068075593567813047676912874569679048297460839092524071180255465410067536136978605462947895748434087510042922718966212442429674726017871822666239442991540767134431656064886333222815487299525977400513692573494174822738012755735346487756293067200213445488088579289570816967607183391319851692876352906391287992523094189736164973847945143141887571329322383657600731640366897920607585563592279138903568832753206859470420751693961083052060605648781819946165382976768383200048088145273469245686473934141392629922661438594142570439381666377625283346170725140831650263964191839620244009258917819148965851121946986333823967078954609151980190668809184770169450865787773685379572160466122445977479748445190536989676224265014202001818840220983291942989109525424677328806388594326537292805156529131123990381284387734535549406060621353337851835873607573974848552198639661124143274837750986511290759660493998140775128366853866983157548520443847331751274783750350298996455235342698376399686455188922362451854872880985946168396314630395920443877676250517344013833606586277332013267849437245966951970872422155724897308615739166292801094048328933084491150762029889832420615956654420633088870698904408757513982430592707565249994942357735630558199470109323068195100140373042785046612380106994307673690328799260616926013295824259775701320370666702898026785999532803036662705083108767781307146368044364263780972189505793106517998291588960067544113769354182656699439186394189716703629265341292684209319431706448271225977479446609516860893687159721852)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3773381483992360453135567304223,37635699906023689303719,225978171401102459143261777304692012712,4090336455013078189851198174890,28883300214535773545686455465162412,3367337157157936372267916506799,3644784443315543669867396904629,309521760077484973330577081,421300393342020040936479303434772531556885503015214040011677775546,4594166460012508859,294999742732520198994540223,45200429436972792386827025712573290046645600343287887908976321,5517630546502657888645637748292695097953076621666454484674,232513653370672139140515559043715839763303705201595757794381794489277964498635,5517630546502657888645637748292695097953076621666454484684,696981374021653712680776631060793294468813,18256308026141091786465079693555407,18256308026141091786465052044703442,401548312415724454345087260062239223844749944267595992130574661347,295012141214655439283828452,2416677796463207175065404618476,252568654493521373645191966818897377013,26713858069393739003640,272041074794409155326162682,41967579004537288991093751526395426985440304273482931533748756523844908806,696981374021653712680776631060791145674504,1889947650645424732064385083043123178009292600246824132268285465693335673200850828,1239249994932720803746507193856525703910140692605351839,2179001774795802811204803114914,2254113484646190218856530814700524784465830,2357052904492552736176807326833735391573840577805625416463769503495113306917614518556285507041836896624262073126236511453411037820927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3495401131703056745579028873972305297456971552399997175549107419198914744019931637823599979539705924013027334853540118865793276004265396743330935307406670391339118197980001082060297368765989353320950035804085266579164685283586192061129330131226964946469647196792327891256464759847211810550412083987499444910608087695393702360212856895094387319650135555193960074092752494401703039758376481936880904470416670817773982142884420475405944297944078300543683937329813742989546541445689680430151035931897722201888290516289322356946088093478772091520074112642074697925187942867836956470996363895942146184381470063903585923902774404618797217421174589841667552649161424656984365246089995904267716420829383180219098054033469684712205074057972420662278940645003430874795560388160272089143565086818073816592702568449881639932886194391143256050438339034583811339167727050401825663638401828452614811753178697045818638341523001706628449890791388015041321088349610638936632880228454655961850014743080346794268915398315453418584093646886410523956161052315676209817991308395773275660755188674630600196706760214475093362776732864456035134061531712723628710239760998108410036912503802004561376512557005775168315786096328292248850378168518909617809453126737409089442176362392776273261833382743326979300176440123698793974327614079696299378088232962827023634266036149337490392471292973131054445249678579666172680779495703412169606050226894776906641703015803467744458165050021998842692204846569102904179162635678662369741164230860863325089861632927609544228370265130528563353049199271678329527928371323620833797685445715753037315872783277055697125217146400615169383168650024431360136585558719898761956355305661565817070468062319525151395263136883803967014090901810338293062303560069778556728325950032345608282546523111039115136909047845286362616664412534373784104414532231223494365084818327741013534534075255498877735407060302485790448592072869996332316143072229000489075563031249830247360118601367623167421914770383207400499023721901062796680018970410266840238963032947794237930679714813623444075244622214190520249624972346312056178424556497335075674492419648598130794661961973077374759629142078541840046689012558939108956700673106853311623368306964003822330596035969432574067855603111108666321846583663307232783878595316319209083205346539132737200432529943628240504699315297491649276838004796352815075138052114278823869225273084680105183006138509089731685154468078851603391705122412839505482046332733014149145754414724844774618222207378226803278563615019202037954180932997794720691005153406205726948593811727653119748472470240392709349654990027422537500605661689472000256589986825230156449942434779425422297741130673603233636779146698482669213479849242620626327096358111399978576478954387907255141049299562829469723628372083229749432898638594893225197250402953596324620458676438311124772)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3723878398533872701730917693466,130939343416618824950044408346765572123,2069068997870655035339776343743965546035255,3621195402294605880,33797804233620110850105,327668424521881,2684411477176924315,261151591571659518334744732,265991279761195515935078567,265991279527001735822719144,17850105204286952136353837123188906,126831086305692092723433763333539621387919236682774099619039171786194642125020174049491133,29856974738309073029393002677156110,2416724943979461872136324266260,152214131589349191340581872536205801751,538787542874393,3437784876753069934907625071270010635630360627880023193817652308097414,1047159842570299062321989431277428417573381208578467225331077656417235592227523386579466992012,4053593715431586191,5517630546502657888645637748292695097953076621666454485392,20690415101969076453852086119840162,3343434938052520778636896262171388474025298511997562614249465362397635,113198736583210176138905168167898193185447640662045185049906612033108414380398811012278433490594314747,374557004682517930944478926611969891007762539177437229543476409131117274348031]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1592498148339156313131248558030064366583227610316043606463922310109629257913312457038543021179702960242339341083625694592314656926029800895204445278969813702018291685600154161921208816314306461046569757247245193456421134662783192461073609462876353675592961894684592279849818813530985297336865205693482068055096043634226875435053120468904723748709493883386598573458386315743743560268830576093912899398157671855792731101986758996086165745819091736423095397516866631554267047153347109269316672505030691025637358342724913922734125944137734178566447325225739737819313079611984905322415105360541088470252747951224577178428835881325133157679726815427171365046536926406478786187812869280917110580427899438847676780073136309700683662855528228423335938540196971149071140463067295382258886742346203260725264037269761180576610949677921316708308688293829515018545646336458243165148955023237402550512006889421199646352293881563073624915299807929401303893350440599741367740798130276009526433204447376111331280784705303025345373243107435012537325362163654651845422544534588549628538462500108582530245900745130283395933498396450469086152772506582634966863013801516417434096946363430287877195598551371322805520967562689878861220678205636313853004369020227421935916894329153350134995498078496420457059632610872237776222695781906938372378518169750831226591090535882714288352240313791387464293212851983567026143162135087290411413793094268016415633431348732053654627038055313636639987547980089718186414630327581188446776230596957000640486344274163925382448660685189287178636767442804073022586650809813297673111656479218444526791728281784782332635022655606454934799485000402896429032749302388609416417207227946278134618917678698144517588053432919965197634991110169621946927419966849824552450130313395088840740736321563781118408916043990855724496481790896215993803858650004341303706188367385236455433751513069062799386514256586821964458206589747018029056837743511162991701845445274970472966448019954354323447795527849863020203557654098601705785227384974831182968936156325850831777720515544697102122728385720504338404353917102368840214843475360647656817299363411430766999905053860850453808043709850034764847296146420380475248649460918396586319868355264534114974206605672105138465500482021790739113663988068642440441079985895066277782973662701984584876982838695645910948176907284757877319018134132533044464876936674867280582210392624246923909326640963919253947673187142753292532058796972884163065949651528532581555635203288290332004679517659948325136165720049197509001297147651187630270572862795244506430983220390141913368305209377687255780731386320581494258209362159237077959613848472753459363665965741966004395691472674894050844166497214216507261015248697782262436634609549020996226473667348606574200669609908747324861481198089513991621086138770929085623377920711877307060061053)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3050424501049752422387882277565,265987294813891301225675455,2069037098021378679838680594260784024795957,151273627123537619163955136656000814951566762982208,3437784875346778394973145773122673663859930881360927734254072443845498,15254164748946138554231537517640623,127827554163998758712153678495675520587439445845535161685241678441464374258838669554236415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 22030413396831707542985514526015072470146084306654239425625746750044856527992046348384920248661190065437040353405525388363277257716929827087268804456974335648349279146598428985787497736492065544525428325436215689906878982211621074025199289328856071197072412247814580332192616897512493358129295629255111064378176115348219427124602617974913440222982915608431259735569026523182217427415438258220090456131629702500417863074182702946980720826900354704204491119822000804009193426583602377369757205873488394791111411289238579451779746660801192532046631604348279754375447617970060209150861832768219820195080997520895182705060393925264351733508183039821151014373135859755303716262498674841705822784235981111967870702320846051657076778770408824578643374350157284427195906753467948267149702261861539887526152350212850222547980370474090235204751588348411452318802207662633874170528102182926685062061911570304093099445265653194600370156146978423975252274906178486686460470360869781714819345998948314202237019763722614341977546219751891339187352200549948016786643853045309168025214085651297563688290552698474769936397721225408163273443914972411163723693450785304742022715466259948708815490268047106440704819406270127212975819234053452013226662162271611623205014939830273731141813855289785407719408453115494974940068259409711236853131785246436360080410276198645822318866728478334517842272519491920915824751503478191206718315106753710612361448330404552788129116134833663029273018697120293954923289894545116813176466421091168712977534938056764881208447975711593995750178627619277660345214809020122493256976661438657873708433938657468910466550490206635711994264030829690755514290879734890233371601580881618505169033303008475571552092870088512912884250610500312507343259983516950748094373039209635753019387015975479106368200976163770590612473400377206902622501689787355303720547851818771182769761927433719429862172229788803045351151670566807789331816793140705852972810321470613397456450970885050187740259725727672607312321415269505091238897431807012491387177131422730986041079865083915927760602719452555509287360011833239432862467751331816654582752826422868417235741450187490496547782079057189973491617262196196245578454879216977213817191930166905708590460219375328838319619666388728289939744074836465740849257005241238053625497898703298808171896422822482061035693912014988461060767905507724170458673596002220919000614962008179356293128600178438342805526819320649858444979522095250797180172762084881887806292712944124428939728570433378550573957398997499266066296741577477029477007339042278569823707716945934052888891458454114495901545881297504449902592201761656128423262723487541076781512809255703862085679304516459923717395404985274122925993090220128614753247750808133831430356733466387287212)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [2047343430893508856515712272018072604032242,34831632655246777531636,3405101791461588214,332092512812284,272040188702045547884985783,10385792154261403776670171677900217,19797969280835569518417393873239484,51226667791294144807192700090802281305121413017594994433867246,3723878398533872701730648800752,230706168944738427942861768994999176987019163745950736239530067526917520768509,35569466310229545762302,4125730501957008895]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 3170872990489334640765487467842256289784044081140314955003410436805059437717818918237898866360287943980276827489786319139677383666555349451443849919181663652568653694825477707353493764483628233370031383139721719247998678052344609998708776273185998160797497866762952322177034426874092257642467691514203272255425761762345429970403392181469432007989116461253897007842942890818762391039084333308512506625671896814640889413509076758756134244329144288879091887391659737484252734071342516466323805791980444453433632277079115611013366836013623586918268458864745146567632366580056238132881064078265978068146395916701227195033606408649078991580306215007471401446441587705739362640283405201620427045952544860637499074686807117402766012467276131933855963497218588668877549687730292923788471647012640454057599056752461239528245832877445396298637253939967007630956175963615677526002665737780713364615415699602813398152780112272969390998876587819513106781533665249816238204879772332406527442960858628285272807629099597839779384859430790002404428937736902729759564664817294971159312146776594241294686217284603971851583011620981445336311000434024042152728307794654426229688938650373976015912537360384269302293074835070706085165542724190398730042703812572719980804626474933020141580153871384538255456339027455510581030879729998698789787375686291549649553821925048486620576127874644955864238609725104982846679714657029634332731252000279201565537504167558256723003747125146420007982948325040502148720337310665376035252597855446559123119195469633854485372109604875132569957772590977786021561214771318513690180721191686470706709447137092782771248955568137291884060889803819554897962687628273847484141206808901470975879978939417160758042613176054201031980905769991622843587889568048795188181204963710220311784421494615570781003016464967039311933570513327469981222143140351017907413578043916481734678078410371577173369283438517222180876649592670091072451265975167466035165745598438922617930197777813594679606455737956642982075910810124313107056214991586626805381179382208624030988867638563690381025445414613968008916318547292473952019116594791580560734832386495217739073179854738717446511528255594381822691278346459049707500124614959680492588285955807933008989823021093038431600250288042085702524617310360454075307259029390130786501516232336517019269768861761004722683773608499371992757526852360234867791541065910371325926590657922963667792411702568593930910364161511658078714755731564065959338758816897123582073495531688152631922925124715178274209120001611628842583885406377939393706288297874993492828890176123849270328232225835268222574033615267930000247004071950513853518851383841359837233404841628734543048940545579077888102018838258309618885692539912163717581847110187415828652731639098368419484591676)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3549129003306860032,30108635455094245342722,30108635386924524420613,45941003082534824581178122509285245364389615576660485372714337535975898632,3693384928871464458,327677014588940,398124011152004993245657900326072665584519218150391311,538792912633361,538787543924243,464029343170068,538793987554837,4197618765568032280,4197618765567114779,3332927621004279324,3333035391398329886,3909388381899210271,3909388378676411937,295010370038993982719671842,261158675986180504375541283,309521317409705596817260068,538793986899494,3549056431244459561,4269685152475921964,538792913157678,4269863279803907632,4269929250501574194,4269685155698982453,4197601170159844920,19797929617176841428231210399317563,4197618762345889342,253900693057180352771145279,3404994012745973314,551988125056580,309521021829217316309450311,309521021829358071515528776,393660598140489,2792522055609630283,3404848873453010509,3404862071351164496,3404848875600494163,3404994012746759765,26861179837989486640729,340889142705754,2792563859868565083,3188794843964259933,1822441184408178196353467170400,3404994014356586083,4629973125887442534,3404994014357372521,4629964329794420332,4629973128034926190,227298716170479831587110514,2900529283439935093,2900529283439541880,2900529283440000635,4630107279459368572,2900458905568951935,2900458905568558721,1584749446703605406305039695493,2900458905031949960,3332927624225504906,3332804475701968523,3404862067592543885,3188689285478366863,3404862069740027538,3333066162691522196,2416674169685748197033971170967,3333066177724300953,3333066162690604699,3332927624226422430,220749432961246611762406682744005288664532466117028021576895804074000893755044,26612115992504192394536138495114918,3441027209422126759,4629977526081437354,3404862071350640301,3404994014357569200,2900529274313129651,2900384138241261238,2900529274312998585,4017487970315484860,2792522048093437631,3441091004450422464,4017551756753845953,2720464454055378628,3296967015181270726,2792359320372526793,1862040760768021310176846823117,3441027207811514062,3440890868369669841,4629977527156752084,4629977527157014230,4629977526083010265,4629977526082485980,4629977527155179231,4629977527156227810,4629977523933953764,4629977523935002342,543192570937063,551988661927657,543220756856554,3441027209423044333,222465965343991384744148718,295005647204031185825709807,295005647204097173703245552,27747218096864454393585,295005056800169633320156914,37783111678449780801267,309521317409705588227325684,229723652944902799149252341,20771604159083880686265386021043960,309517479982482315373723385,309521907705524752689807098,309521907705524744099872507,309517775202462693835423484,309517775202445088764477181,309517775130387494726549246,37783219778036588035839,309521907741557939702284032,20771663611648759644268030440980226,309521907741557948292218627,309513052187373504032685828,309513052259448690256658181,309513052259448694551625478,309513052259431098070613767,309512757039468324679859976,3404994008987877131,4269898481625087756,3981597723841150733,3405062204747038478,3981597727599247119,3404994011135360785,25963356212774343754119191192190738,3405128185109561107,228505427822304283288059672,3404835679313477403,265987294922175630145371932,265991427100947726281359133,212794558642941571084336926,265991427100947728428842783,251482546378114711788470048,268409573888082164520533793,268409573888073368427511586,262354761052225871796813607,17525487604537522976166258582241065,27303343170230489759531,34831632582670418067244,19797929663126354065530604550766382,30108635455098540703536,267204780931709796950392627,30108635455098540310325,552017923555126,552013628587831,552013628653368,552013626425145,4630252431102328634,552017923620667,552017921392444,4522104459341283133,285334240503034159461449534,4269929250501967679,4269929250499739457,4269929247280348995,516831403196228,4305958048057802566,4233759698275680071,4269929244057288521,295012584026615990945005386,4269658764196855629,4630221644776750926,4269863279804301136,4269685155697147730,4269863276582682452,4269863279802072918,4269863276580847448,286545526587043738820198236,286549955228785302863789919,4269788517574786912,4269775323435253601,286549955228785302861954916,286549955228758911361662823,4269801711714320232,4305962459794521961,3188794838594633580,2540322667446681453,3188794843963342703,2179001769039697793960267759474,2468265085219913588,3765255598414249847,3765220414042161017,3765255604856700796,2139341748600321390945778548608,3693261764239572866,2900384138240999301,2900458905031688072,24794892168196845518731,24794892297952102760333,24794892297939217596303,24794892297952102498193,24795396701117885366163,24795396701117885104021,24795396701105000202135,24795396632935279280026,223678138114639618760294301,223678138114762767283830688,223678138114762767284748195,280502669871779273676963748,309520136601859309996359589,251482546378114710714728358,280502669871783671723474855,2540322671742042024,3693261792425689001,3693261768534933419,3981522957050462124,3981536151189995437,2540126954376937392,30107626648766975098802,223678138114762764062605237,27303361114260523237305,280502669691635288582143930,280501489100014571170840507,481642737188796,3981663682459221950,3981663679237996480,3981663689975414722,3945494130235162564,3945494157615644614,3945494157615579080,4017692487531315146,4017692479478251468,268409573888082166668017613,302259497161586142177214414,227304030166014491901706191,281713661005971689616752594,4143764709392564179,4215875087505735636,4143764709393022933,214005550966207418919862232,33945342142012089974746,3134881389465747420,4215751927169662941,3711403721937436639,269622632606972250365345762,309520136673969689182355427,309520136673916904034287588,302267762383909433500450789,3711348761386598374,2576369085911154663,4017551754606362600,3441091002302939113,3152834207538495467,3729294959841918956,3441082206209916909,17850105193405439204120285546430447,2416686261009979831313793171441,3188924607005868018,23761586234516103380979,233959137509047581510133877564958719989,19797870205722967851824703669190647,262354761052225875018039292,270831410744459934653267967]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 219957710130717944052343729240601345701922655663141788383194011308743331166967006624953346914434988940891503497179374880205837033500006071705855604804995593320752664883975700860965021539528674673105471670570313241250353921266600645121708725792404558652016057450352326599153185939084304405795540193819009510121923236261569985947499691016359975973124449364895591851393036845676505663908624074358064548891946867923728851147094861523561022414257266041536224183283487961261379039189986436506506315779533967518511607305028026584999847013432357943175948114567423165833669546448713066217300430136467661951054426183644323496729685534230114740548247459436860909561257201257582241729126361389998989288428598250811043227934009494200875568231713736615512169670036274340318051229316857637643690769351837187192637392035650791706842437493583744910165381034639172891422245654594199052131192668076247586967625043921570035480232857160880029082761297423431362566027138017661973454516003499572590695828239333608604838773116314610422721757118970984837683668899581925483591890230997153158362634464466112701298890872347083760112224756550474977993607636850494223535912067371915135913477488667306964787694847372273343670678819628568742999426896041453150959923938345769732480357259898748301642284387130483645178921431495717660051649853248377031563014285229885598299812578235352723447864585773834700975496542564736739834462994099125751559108995649466989674971107761479270886985954150659874670373259441125308355324522399006702218657591893808381322999985196096727700708960848384615634297868300118922011871676333637778110961512160048329150784701718775212045626340022373821300618143012077239381364466293050480474378457178579455667550686345860201497233274033263801840835093167430221765956615054457663920484184662992141394608816535426844476224635669118959030302329767528611194896901889819868760469556135372943455615682188640451403149505544848900562809592729670657080144758611131865790147935269724079452126435853583023549756723537358025456248667150374226293914170234983507543734199586352163846696257283084434795672885059801419460572365585202733527173315616634968289630144734092970399998187090707908811959167832146709512054332099245149629021571263305601027034732342818119757036668465394486222735089784748829210626070335772773622347616317578512170215459853295558624760175714126544742276902911750275740187478999129683107286576831146241568626191549701878255975080919275915720529351507080171012896301005387609227653309069105043469476048496862715235305453469932503064432806490866813355158103309615982815481046562941989525982191795942546167999338951555590514512863820368837703903667580320963804547407726249084489137124523458279749314860983116714599680207826235953847476915312380261172716118362805881967123620956428845802996541299156620427153555777720621532392595985360743617892197830089006079553060184374419626425307680567601439435185415547900242038409897229066261171896626000158042454575485777804523802917264542257904296473107834080121838971439221928685819431257600526389798465120266036353786765691217125331673787209277770568878503313646191487600677631841801377083705356532949396720163386602099065513889489546685707188816190948124909758943998757837878155212997979521494495153981934133442677328491510913369589587225075371490014963366969870716876815973428201044269394581682331874661919681842132298223603253718085000543195937373040541441213143678521357294548445357360204340864001840691712818923421189387289647031658247692983980460750279479995256126147587839292704085667181473680929684454078776827467180860943150791419856685367212983760388146392511456042163468550365805954521335164109317720531092811634491454272880516917898067300591014584200031521876490041751230974946868513876775404270141368352118076719571806593009611789809208264701)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [262351219097215336421572609,538793986375682,3981454772028719108,3981632903649837062,4629973128036499465,3981454775249944586,538793985327115,262354761052225875019612176,32174922995128408391699,262354761052221473750302744,262354760872077488655482909,538792911585311,538783247908896,4414040056906137633,4414004872534048802,4413934498418933795,327677014458405,327661982072871,327661982072872,393665163968553,340888605835306,3981393199377563692,3981632892912418862,3981659301863243823,4630186457182519344,4630186459330002993,3981632896133644339,4017696910007615540,4630190858450255925,3909584125302161462,3909309213839212601,32025871844267962449978,3909584115639271483,4197832093639917628,3909335605341077567,3909557720916967488,3909388385120829507,3909388385120436294,3909388381897637961,464035518758986,3981659314748145739,4629946733313409102,4629973121592475728,4629977519638986835,4629964329795469398,4629964325499453529,4629973128035975258,3909335605339504732,3909335602118279262,3909388385118863457,3765255604858536036,3765464512067813478,3765460114021302376,3765460118317056106,3765460114019467372,26861684241140236861551,4197726519855431793,4197862859297276019,4269924863460917364,4630212847609856117,4197862857149399159,4197862859296882809,4197726517707554939,4197726519855038589,4197726514485411967,4197832090420265088,4197832096861143169,4197862859295965315,4197726517706637445,4197726519854121095,4630212839019921544,4305962474826907785,4305953663701500042,4450068853925101707,543207871758476,543207871955085,4450033669553012878,543220756660367,393666774581392,3981536154948092049,310712679785004512639500438,310712679712929322119512219,310712679785004508343484576,3909531332636328097,4630177654647832738,3332995813542215843,30506576349909879917184437866741925,3333017807532867750,3441165780369031335,3333035391397413033,3333066177723908267,3333035376365027501,3333035391398723759,3333035376365945009,4630116081994842290,3909531336394424499,4630107283754336436,4630120480041353397,265991427100934532141826230,265991426992848141084934327,285334240503047353600983224,285334240394947768404558009,2476107382894164710101504377021,3333017803774771390,2900529273776128191,3333052994590621888,2900379739120746691,2900384137167257798,2900458903957946569,3441156977833558218,3296966987800658124,2468265085220176077,2468130931916423376,3333066177722990802,3909456565845639379,3693384924576104661,3693384928871071959,393660597944536,402469310054617,402469307433178,402469307629787,309520136673969680592421084,287759176700890805498822877,309519841453954130643534046,508035310174431,3765460118314434785,302267467199971058545213666,37783183744840985624803,3188911412866334948,2972668238117617893,3080825021809443046,3044796200899723495,2972668251002781929,3044796222643257578,2972595670350184684,2337513710559445538330243383534,4215751927169204463,288967807336567059718390000,252695900208876776013218035,3044734633616621813,3188920201175384311,3044734620731457785,3188920188288909563,3188920188289827069,3765464516362780927,3765464505623527681,3765464516363567363,3765464512065978629,4305900887143366918,3765464516360945928,4269872090124402953,4017688111767109898,4305962468384456971,3765398553447907596,4017666091199185166,4017630921591046415,4017666099252248849,4017630924275400978,4017630922664788243,3188858635233542420,144901349133823219849134191889670357272,3188933395314917658,3441156982128525595,3188933377059733788,3188933382428442910,3188933382429360416,3441152570391806242,3441152570390692132,3441152553747693862,3441152552137081128,4161781306925269289,35274102256442300449066,3441134978205761836,3441134978204647726,3441134961561649456,3441126189897171249,3441134978205565235,3441134961562566965,3441134959951036727,4305949251964780857,4305949273708511546,4305958076243984699,4305958061211140412,4305826106662469949,4305896488559984958,4305896475406647616,12982267467400806311717228552012098,2079920626715704056644019044676,297427630913880183925653830,14442541505098924770530442886299977,288960574339203587943448909,1862017788374426322114429469008,1916636463795692325614072309806430837293393,2139411874859382312565744091475,2535586537648440792181857599830,227302258882196275537264985,34388009956585591947611,19797097653767791632988659221414237,20284826289905448847676945359847775,222468621639056402794037602,227299897410698060177752422,227304324917506126621852009,253896560878381844193493356,253896560878381844193558895,295012731402221048802197874,261153657138559822728282486,309521022027578026697703800,295011993460532464421454202,178940503226575527728791934,215210638998255837792584066,222468621639056406016049541,2139341748600753815682359771529,261155132806010540784632205,2139339328978659500904604516753,261148049256180663871881621,1584749446704686358186202907033,280502668286327467560157597,89161457982718273548535276255307956977545302000032,24352170440183073259938,2792522048093438372,1676988604602991792820275881153107396805031,155969288980203687767851434,261158970233207414619783597,1328608592659095868902732495505557891367344,252571250087309975635224767052653674930,295012731600467404611928500,2416724939404651450613618491830,227305210361248067991781817,261149820359863701973778877,14929438187508089520926071361913280,1203318877138182205433531314993798633636290,2535596211121753634608466641349,49214831799970741807173110032020754182888533428128218194526664,6007669897457365943258436201907654163388944430233494372810,17525249891035613208661366871572941,1290497625118739086163687938620973845889487,267204928253599367701545426,32470161141624292917716,1393942805972002060325963785051956774322652,287757109908769475543450079,2535598631334360073257549316577,2535603468218824695829374124514,20771663611648611601989458031821284,37767555988346975265449198011197774360229762331552644558111211,193440528647535644902179312,170161468177813165923924059079623655924,288967954964510066754929141,2367204931050850553443844571638,35273904049691459273207,269604626044585372315238904,86603829975777224531653655314947952606622786667005,2139382853702871122813974757887]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 102221829282682664192354710895963277233349320579207832022096469544191790101647361347921711201555904622613144140072872086940322825217922814712957738755717809372419455942068418010484919762223578548450978252056826083673498379180863532195854567515551310058342880543631881185562459321627665848817792838121564863821983944254283912554368133482617229322099604858767344382190997304458596728143995636762415371226961368117497466401150809222879940327186449501985918658822215077566976250397543035717544159714220780879918790933360548646852880142402085355315876246714259527937310545612460939814541882340987476219826601259228297143163616238357391692658266638592507946006516575557179691473326898631664230802701805049702773366495707581576779229594628380596290086984082011782128711082263325340054523717494050822579364070656661868808502411876247842449726215076549629031715628405535418872217513304436078616630697065487285014640125193033519396413362861132004046272544170514563222379494328942310343106600622965755695560531932432708549253671786340056841481096936953805771146229947769021819921323369598947393846110003571140996554820976745719981213071535940942436450418903013385888354722491272439271006200346151184499142908863498542939531085719577196423682542145396820749198239828152163595400113051982973266979430084873749225956694026246150720801997546374057287830636666631761360232865435328651231708832445223161824923811477747484314306138965185860741362026078215190838665294466506924321372142328421227314529783121774288145113681409663837817487676658202917240562926720002464834998316213860436514567859380059011046199925409684314376380283353772448301417610606636306793610070890227048817042456956233582262839074289655957305218632008464904916140354510753408374177338634429132491568337448496253331789598112555356533964625671541944721440606321961939473375381365874524947624988775408206388642695958963793570070397404736173885650590361340342198746378164565273353281309568435587998009703593322728725348807337572563960614433887986609192577632310678285510505982834189233740012685929335709379057055363006513522267986233554841304786847224442102204083739895438589258083019724919080978069747105688007539225869736589976063144046489058004322316876340447404551476932961739142271174540997574786656113730730743008705998533491953542030523232448613464453878590315522074601870153777329502396847742825333759378795716548960275269250696265008254653904638587591418937440705485243263257676984701200150629020114153496623252632197704035683704640178654514941379815678288985537312969148552951280157588846823972998144827787661430867380970458321252918551215906748971206773222438394645102800156026322354347721110028679173888491220559588547795579522301008389703514087451389629037194433189626410833613707770665045642605549916084994368174990230532298743770500976500683852491755884070800191470739957235287284595425505021689526193761078654171831340007855032636353337044079540050406288984276812485858477134061043069860910791644596138504202935897596887228531565474193726738045358448413237874391833126503319783897291274387275939011892290381500830455321488172069258605087890131631266780271432672434494508617463402393563912096441560569704061045877596725570389792968558727902601223939835587619417784106196666892182733485528792144503688844805977211461217146512833831246066900398833063359814657463714076533348545817817013372045315923279915232832185214079734286974612936720884645108656413026748154848940710281845619415426885045040647721918508200456010079424731303831177151744456331233608388541899329946838952730410584911389736271485396411432147103285425598452159993224177832769930828809961138973357908856286493183842926698068705476483412249976989064703308633644612102525365985363784869363145466481192643029266194625044459556580)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2139382852079269301783479730689,2476109802223452991498623009284,309517774391616823043768839,2079954477524385385892320920074,766339125169244630901430385335035037676800418352251404,34536322565486465270286,34536232504485276041744,11419342826653051267887532238575831983011676697,297429992673586770173772316,5811872652083314830362024350791573508345744706206689804842,2347304792507642404501835006512,34977260795473318560306,1290433157317732867077861960576318361453108,2178967919116730649118830903864,4522067079435600441,34684058707055683256893,2139382852079341359376980787776,4017487970315485762,265991427100947724402311747,2792522048093438533,2535567196014765604528758211145,2178953410826303723212551111245,2157001440928145272657589002969924384440422353598042122560783817785937,4449939106989621842,298632867258570470497600085,2047284944861694322636779961655707525071447,20771623995146403237001125813043802,20771663582629964478425108410548828,309521021757291681923482205,2535603467923172352289665991263,295005055701117575633977959,20771604179638571621174652308570730,2535523666421370264075031691886,284125609867331494414271089,309521907543375366842172018,309517479982480116350468723,4269801719767417460,35273453658931121898102,309516888839801699788669561,421292557091222127177825273423424453233742470681598478056293548668,5296591966495593512980163181309910702189849477540302963327,2416657242362676021826424554112,24351954225629182444161,2069015164136825738992925721650736446194306,15253837913429559394656975781249668,261155133094205713235591815,43390416993380386153162688742723958162089079402033039049638541,33945288105411483812495,5296591966495593512980163181309910702189849477540302963346,631590128705792749011187330243502580276436506295550611,332092513108628,83085188219319142924822189584050438814,287123064924724094276169424281807766177,28558900509164714133691707377107635,233958488471912458624851263858265604790,29856974723800044570442618959872695,1268719560208201002377528875830565267096344,281706577618392367849554713,10385831768338971542009828029907740,2535598631332954807236491756370,35274372424055123100569,10393350637225582611476721568930923243157472201,85142328420151972834653991744937277227119485535213,28272869511444731174512361165152744933757691492354266889491402214439928824,788460149614481826698658999844872002436697267270689657041452396982988516949982064781034818617379072918526,1393953440688434010150113293844964116448255]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 20735224616532194430015377552549097879369296190619489888697441975231110436483676414679881494095306285114615522783578043522802018060037155014987424774677090104426743380530927130423528686029494011251672542994738156069260208393798640641885437031045907513849143325760368170104206111902543654932539420184291099229761922822287364596777357906732943450979220901548595021175196609634913442757472462758948703861120446890515938843383164260011474935226054313637336243832687061702483743194556430146453759228234626807790577076057090407010850944939724843340651288463044977991244632211260786822314004286388922759227918100550073295039379356466247983355943286633932768761752367585714381167312605245776552408885201167395837239468351412353676039039740463644067828663322002645370272699367619247670069213488904998529690280633361847443565290602245383690262009032564749507744689704087578340852747707403520698762684093429880389729325299191339302398306982272189871461787658788700418637294740619522111365848259177614335286071321274788366249148003541222233113343341524152478178210133328659946350193462127143596807796540917498756814243554048774944676357462247678719860051000897953026898323217522407896718521047768803350449636242923066458974062061977425803108520095007940527988527007557104645446038705708550571737461003356452037246406697254616762766672295118115718237818112455941332988480907228711503490184515093064881800734956241558785239109324734373661136766732842541147869363511706637911107455833156793846049865895845808166742013081472365205751886026275979209226561170166315283247674582818015632085770332075827287139179865510264225335671880036892192959744760620517074313407772248987339782552659220528570887759753675028849762039248997936214035562096755289648592674976935617661510707371182184513686955670939525218345703425817328927797628821883995842216345212123771999853158111633901051194219092114608874203628734415030304582533530980469431440566550040860094195941483813396937685758721367555273862931621966870907391641942891259831418988064105767482276709709335701404737104909189136826961631578373446927563169429929360671081935140544280853981616525211212071590693405026914630649432994285337431173045682900405138605998342154280932536582337887403529964244030284272442537122016136764509171741021295314125029900776771619783617255725953298080639647153182720736853857391898138350223977089525445680207265311812563646943533926886261667969177989149153044041633701136748726834249044714413346604816198995642275498618544892523647250187918867177700285401211850223882675483051054321584813649057054123618819375025431944897620327177536235337876070331235558518615976053517271675708731526325535403668228861045377591300539617275052461324266344986836536046109209686820143910436555020506081812635370892677575402933269260700340214368843236368671397687695054399567733394307890438018493303027348419099842074250254927321686645881035785416189592663387486137659991139581892093074240266082088329143304918483428174582760323437985868516870035174900623886336799132964024291242382460608361)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [2416744296533735573023362302978,3141197484412541467730380673558898081202775400966209473151606118827235,2079954476638653215677201794276,27747554584446157073186385884923109,28558900509164714133691718383453414,36454964027177931064552,413474916154993170077893865,1916587937562055419905010845448511697208555,124961711658218516564607702924557567216,2254113484646101083546334440602290145608958,28558900489821163078019504096724223,28558900489821163078004110933935360,2535528504486714880682568467713,227302996751809671010338051,397755486299115418749257046,218870989779210725575832571328053391767884011384350575024813524417,309517479045548845933938115,2535530924107241687664913040856,218871592552640770709243937209739113222521058431190597539373139452,6302184441560334128437130513579296100448993232844481775103]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 35160399346071706924939340502350986633143753990263365989825378422191903379109994527364379101686607434954744260990940192183089114322409151028709182894890702131966688372204364462362207373413683650903307532030270761208741734636145429360568464033318010922251686996739769602528715550017321902798228432715315445916668441744579476022504015803337112930902233635987504034272040258420301174392526716646690456613046573864881180922651601512130950335496854720481191952142396329199828583742498234156286381335375385686696936458793473204864180759777859439184539733742202516511893760053726978352437794960567907930749484158588942130719219565040944444697410711984968255494425019598364960845562690348111543431330403735816517547512592339257283390402252847412797228434522500196905183962878083173198218677594358121167470734283082363359690770752229142449218345013802987588130452748280340330083280652958509382952013788255491001285157656855859000138039570630773631975191548516126944388980746520230182964538332807635634545081633428372960168665092059980625894655214495137528395070261275839321831683771876534554397944719075591338253893531495456749711401206531672437458754991053778836619357539258246209778001947612307742760874000023610655763062832388629919455865623904155201754487399246555489236276965022988597420795316254348543595028994378063754490815318171717503380142241352893042957604799724409685072446891497272890630952299704482567760588461768386341831952057970753258739081207622157634123721091833176587202653973095532321368616717329176728254182392890779309563307030502738140511132326401677028249638615905872040393542664671303522254680870071811528769406164226527852031958177304291636666063152105326601540042262982374884034884959122854429487251963618736647908110080333315196007188462325765095707262205462749317802693294619975834233591282771494010056972313382132260032280833615980883447521196695764770049929404272583030216774457402352106023897992524418380887129411532084069516873610918232682192297996491663351599537393530711490621946710193662872655986555765292085639401237914057339355966838692610844683763306324468991996038702189877463805763427780887295454777831291255836223373007308950754626345556990683263323238789814632965514470159869641145479208311395507908036960023261691010871165985243505029365375583474615875927265611412549433656242688159810920518125452511177889963309658503440912633859004758261980936118127804715608736336475747827903051891896917701715307529985898336102420049887731471617336312481038707910596551728606203430938110099394742231820851488553223048867931306013818148631901164805567677266499509455258909524913480596616208147946956071231496787644683086481801710197078942152287955631090221414315464711104451984537844889694434576355675498829308773817742768187661900207147032797812408406701169392096865903951428562260670710677767816)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393950118429958826380440399029102621771276,26717650119532558872974759027031291528538215396498281766995532,1257898213499792208667982186126,19285561664834728848593184349953414491873026550252864903727020,10304702164991035805320445764061105,1862040760769246302469631133619,20762933619158691363577859461126673396464549842629704525410764915774474166,19148912316904749350100104012777399,295012730825764712262682555,12488896484581893238355989401732150437699798972,253228318989209752806616308317693298626,28123720908259175364073975857829808805745143016058225497884615,1862077027363117149589393524682,227304325025605711818475468,68697178672112576322855961288889438056367640954836,696982703574217560394462159528968575797211,2535528504486444589916928034780,2535528504485831964019036932061,20089030686964223986364165396123995793134128047144261321377762,421112480374219956981128206574643406313858695012638451216539188451084044654910868001750271111842161117183]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1247070570929972611628530878569708504070687211886243359705088046084647878473342256849759845023398489076597961500089399903738171436461393045731497509798160588955318793198578821623945209984864908490521102201618653166174122580232485194493550983784125956120965662262730205874263126642599019064774692010033993625261163753485533853264359977994560169155987924058870665690334420880621490958693338835932323043714574502161980403185253495592896458669231251007754301867695453039399482185439202992963956831914247941012458454564779356189517823330220811516855140392952735004323503759669007750140497648046017618272373433750782198476760285447712011481140454272950120720022431892387687791701296037866841158202124026052028430446416626654218184937420974039164873444622142086186738989902604500845991738466229239640221368144050192591945550246243129938812918233904647293566601628514642039653716218334008652701594294256333965132423165630527364089779203940106020765467932425616054836600208967687044294129055164354492473215978651056649759974216307420020138256806670661623906807652250462288116682220605900986792455394439057257276860639243446834146173641490165230021919834181658990216682052518095280804553643273432246809105507698902360273193934537485436106175281581424617417813793730023770875373971776455842215641361597033798164325798023265287845691934813451999095789112152217407543497472756987252286168389831729470017929711677953908098907534775002742018491702113458942745495894910238963700991147369662928326054095144087520489289127351193891028990516424363859344446533020816198934313074866389293236708233856689636133004286170980027499975221336117183127989521735516421012570597352189376536281191351191664516035489678258883920656605913475801879540669727999697121823784368072892686445128022650889353350884731525461041356425781302735784051360574128317197114937924582434244584008693197615483459612792518094479659094885205071501983275236404666590845321520690757908521639751717404434770790843173547398419938174667938176142265186483794705160600183270674412366052616134416999634467213695875966079141801602154287494431401389693334765172111125496449218196084328031722060822348740854329507472142861657629996943212693636298048239734712298877958490276344789997683797979124615315844716851838544300375158186012895750803910122735414848633801222588497104453816064885088432156136721588401548088306232537289554789249484478627954561814713128973789559718268431792275572690070033645713439402485969176443907081756811845182689962708479605715968321006461692291142654143987915629709452840725466002750819096307865926322689701132930865179400960889878889512787685895226343824530059068833845393918882695177328490746296273885367075649835678150375205943331174733936395672093509865945877388765743342471733858455764576770102838368533631615572788865484041979514750561406972258244049836330205119184)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1465880603761299216141966264331,2179001770810855669714056529932,2179001769039679858728206485517,2305133726845542089639241859463261606590624859350880110613,267203747914057069894879255,85080734153315734698410127704976279731,227304325025605710206945558,210649694122770387937141226207473335197308605241315693468347156878,3723878399124258546697969093058,218877820197701017577187608900584183821536744656801388070657214921,230396352098949459872272393178485637356415895716236447114097478092,210649694049189646964388854006771269110340642892993327824793389533,62868275123024976572205537,2076126543064648453836324550527291755939219028665192982139609555290613,3763492480381300654491941325303,68698829199509748281981413359992043205261718768123,124962361220263192044477194211811543551]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 977831525269338418085093043907054034325551623687981256251572766548309851545064582664207978494508556662512117635817824582253475523793517392796050466308944603844642656852489165510036632706445656976885237065281506137564849308640460171533070678060662682065057072789187278261166128195310687379940394933075944326532803437146998334474340371333413999871810109224164608946965564424722173093252968639948388661108411063043948833807347575628793756070169805787766112150785562882284316263562176799293880861661715445133678338799585978823065033590513680206055348928551157394910180870470291571348845956921408488674555768935992510685618287194644931335390593050534500343065673039825583459687662350935480032813539168621705356767587294277888848179315180529541793069611479158345883544650450650395377868560582662841901167251425515637329438695230988889211010524330125001518856601617598511861429369892308620945279758279717746843566185792807887687897164252745073457883973604065576532505630541843321049081954782040082472535182079191596618989090700854387362942162706095590060045739003343634438292312561645500482667073203668610949820573939217796600015913374196877265487302772095023996095859136122917979097210573365547856249410151906800020001170308499214000762039048856295053389458674505977996744002230866462405301724509749181204508667673957266492779694782515270220527816115778508690821342783023389196620424780989637796690885622000750611395868671741872578589554422796357788757537716529036353743892383393887437850464514580231793368841087410830385649982685137105182467452981695943769631915854212913848648316891115040685193599054777262858328711980914310760056198680486532728985866241930953371118305523505844599253398130742171987237619428394434820890485968214356879876986368088680887732269203400297528460000064735968135094034061427235777373331177586476640860079594465565806149085507223386015824517885289655449685247813177144682545499740382581212467261082551632727594144335945134671197726372220069372471246897391623950066532860448579007102437929602961902216866798943879973896784726716413955227662140460814738994612199813375863493505162705505177018425474219333699437612246706665863819727674304438737732115350452586174225797198852910797057435876594543793567681525574151979203658723746307746642429708362169598937751047846662947060192534550518838988011078964569367928635278151562900157598669416819326134243088534775096683646228383681255118403115726698649174077806241117521217363483450388248635531420453358033252698964022119599143802828950779353094335152711308473854081971216853328846947190042087142532909101011611255888388681506376882456824987368827111796970291543851258731347629789611108104291723384579937199547343558617690770812435177017195981031917133820617044580554814535568770440446265852284232426278328367421588437176355034402954791288513)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [227304324917462142935255606,227304325313897660352907925,2750158121240803327994916378770996144866262459427932929801148096989908,295000774993570393043651437,2149291208982562845188321856368,20771524945431133092949891904719729,3065272470126168036226979108057192519279634741559927393179,128623563351684304423847698988058668094094846774210,253436027347407765898619269558823465856237924980270243923898813428,2416686253778423729694073834487,11463280014083619186708474530286310331066665978,15254972987513483053308414391003070317294013436,16771521666317243342086617160355342122007415807]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 799185114622778515933128198920939250971901619811299542282271350011739031340790674938289102912266986211530341856869640440548284373991928524499273704267040481309391044179695839444171860397227294937704109772468506067378570866852056798633840584846979665861587938758738118181526876672545967756184905516059863583963181274068663273826504539157989957154539179727873272850198349607940313654344527484511769150380226478279255109606955112900948339402276222519825412767394092131875044239542332548926066747280480149584524199989796978052804472398695569225708570820808192899083859765305882032099598601302656399597076389140575841133451240113053019944785006704690044739779888595459256344811066602816827204189239597620724384623206273927193072310837369192366228797899999359048629420090414928594885462916652727734528260640236810036499462349141319359211172551196641097479046605487533950475121543802144176286940348086481620374017481792928239028814271966683627820761881223614192164132277971123213585780527182880543093947441083763000745979606510955623079893344972084544696517283426598436143122299541012564421415556372423455936702493681419494036769331710249898423041343222281338225154647856223363486152079391674104311072246855178275875870226685723882823977830434457315859246569475596110870098363590871252069644367376221018251793302929774633470331232166002819669906605188554504514786476799720605200450181345851750728695698757662676648067673020341236149999592817015176493788813649042972826206295066035986991432665946145677632348171477817432075857098759719372322812230282197311493789749870415637161352238532261089941285228351345187356450520479619324347155566663317354887667911386822632135959766176014687388992030472676372973825789541292908239115919518670130271635756426571923399658465506159023115875956657594524500590911300119641674697620321710958292912703533329995389949769285190796827257016550946557843122957911252170433666994914971966596164275459095901728883674154828355098247902925074475012375389432800009544726377448608409352515107083779834022288755187298951096869029281548717876407848842572264051737985321334364719221083856573685966083776747641982746989838166946497207291893370603679732785848102305121300813492871709072324563227591898119065559941158423491319349963949435087359901525708522356575992835659357563165018957344200337186640704902332377973895283312790108384784803281845864644734645201864022648903808759013404756187091141275429986143616933162078038351776919843829474601332881961984250639221935743925791751731188779394320624962130458019121498025035564577706815976197775027901556486701856702462702930184510921032349226899478847588436310312792452114107729418229906418407223530715755298135004964395419197925246275060723083999471441582338928836519785193038645124083465781783235217847984706560202484799121350067844491072659430190803710)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [4209121874843481996410426248388,20771663611648758941677901268864197,6130718568842627382186591825248397695566911414311221873866,3525789856442185996880531573986,114633657571,281388394390319510285053756574152042156497192723041548,85080409446566175342656931329540640013,143571390723706983691033610798794296592,2476107376105762890976389385537,1862021415593724234675228921154,166173459780890634394043350048433982792,303463109778391991545777509,15253649722360938671041627298876777,309521907561303985727098258,288967364398536516628860307,278081128271184132114959764,2979278173592496580004005798316516179416402196277394103921363852086757,85080409585234804917150802399112744423,1862084285050123526472914128364,227305210865712783876410861,421122324204088272201864281722247922363424573919699723711855786528213089511147835929124097212782322929151]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 45726039234320021214233155049876062697102883178140076893625541783561043102977797810138309134902279433706159081935728292640276891320071982254309175750541739319031596249993348644771707984906709648867665596947880073362600461956791003946005701221960464499006954215335951750472511753402260361206447748511812452458356461456910003445047812284773146128158564207797982190496654524071663881777904373190945733435536530458142047575953049628011551653216449682408757158675802505110128797313850541479639613315162042460008166614829245957839792652816902658177960489914627186177209534466376195504527003304610412364164742767036324000848582068024364503894044437349776734961314618287468978046533897687616175901501195503469282616206084852530851118240803540915141619437988161715532135883390030894539096625539388012129035431609045372698947618134374063172880782000790055308862364229616635410996333294964879349056491969688321896744440829933778559398646032828499533783098138495156151629928004024687182944312425860450533552164969843400982935804664767171026452488355239434395061172290415672286289733541116990192087283745357084585717409032877855386392055514935694444595869272672863709346637356150905061958102719271182452667539213071304026246582109629056710295638044811313859321202563539944848241584980589110402038203505576848805234062748056022914590454706964886964337794832879888649962910821880953526827660760185453803094709626251984009429692422113921230878858517538863047133024148573804572923012925940828066209263668880118277617055369726180539469773913414536068477920975733535636082585815830568831000362991380292544729984533066238575263887397690424563004859778877992199683502680990845644631688551995061668590702629580086006192602491624749781962332740726604970943909788509034646883344970030876463161377506025750498100127358660929821016802094424976434031623903013991909221058207448354448959032104659139200871140527456053839291515129865758531789247736984389955438025680025922256157593246667432622995604679846393437020927079089925310986592354264511894274121893743473806143873719413436506819059879746548909410324805314191835511133380603074175670854639901945411852647089493628733803043687283075279245595739161683041124998474903412929386784438625716782347686414120630406655692421750525295521961684322181747614547663346693870051772190769166682405332033230919851064497430024537896484613707782083794473981600322776033688799923129127424026021105970755834586409617438690463682126799933559865557459589446035260628392599162993123726065708585599924432492653729826844985332468598440398362720664816299869976287543577180370648813767986680448033789159381102014796957296348251275604949823396224198549085956662040774092424375030017687583235453629536801424288198274500988378712554455358677847037834143934582234739836018644380016484936025014508480287310322606130090402451448922357)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [16876549540894263308899413710622271,2535598632218290407782499503681,3397062224620361103849827094095,822207279377142396121518358537334644297299,28383270479878857533172858814747569297879726816997431880714279043795275354,295012731618618142563159643,3496097430124626995241842921205,261155131941134673973366520,2535528504485741876639500750587,20771524928510009045533165497110268,309521906696472113339322109,26122913731888301887231,302263924560206647998697217,3040752541472313814489257709346432136087611276953219387144,2416724941175538743136236752655,227297536119247087384547089,253228318989209753544558128860113293100,137390788555235932468236178149551065898082968031078,1624356273226471383263620124520,2139353838155034767613926068074,3261512717109613670624038092615347569149842057197577719659,2535530924109241540995827781484,22700305008885083184119849808332108666796453788402647908372445,15416493375809273989673173392969694,1862006906713001397262152912863,246852401248300438882118352138641760762583481806309839132287979518,20771049508752954603208355236237311]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 45592767011654871617907351744206620240506137334476181168883195194768747874888229761513200865158340171446583788480211354649772628445754774763969313588682724714321883298263897874646354893299419748987832143484864563989994065548399071409530669081255707324846572731085772264058648576293321980015515941555888687465874305180666982741013135086551848061533482198572847910378524371533845780520707996885771765618301880044008347174489238139130643461050477096269279420082167089736977705636540789748155323462821845138773250255695791202495142232852629587626900310576612481911236916618681928166685478311578988886286802836283117935636423222555918990512164933967095452826783707172604848385760718959700343391004839686202868104000949666257236460737654924843971993299747308232007197739906126238604471520654764291688803330041126110644268009020557076688716167041105422339508084375977428816393188610644175139128918618742443243695439252435981291164036685144802328413262735893149480529626755333636515022129201803395478644908411444737533172461245889622406756556782186351014898946079505199979503218414096974771275676826492303069802260029631154029605151870493139350030525662083617043093389497372734817498091526961781429697498684683379051283514605313696990001523694083675112130872577299179787736284635794168348123335041305557335530072718214274028424987762135329045069480914567434183054722155938414533171552206820660755696489796910884813159599063386183720471326162565581460621608178671096675688827200015771554659308466450729332128648330218776454121261006489430499957226906466182954122653379642229243662388348110368620242814189803712647489495034839632045018600809251088768258431867051231994845480098148925574514818515032127499433566158893387252974465173360314925295758214415802926223334557735909514057152805350418345581477570429654115335342972178751022601445237125370013806207910682904350518737141258806759708859979252915902041504660822439764384711748760952463599618854000024314923648332488244554349412375464123065811105127712856070600767224177382719975653288216284561350240073898383642378593067996776747944542073274602014336772537596071088758005882067429409600888595333220556330969251713620362695535477611545013756928686066753180829919302318042974346665234102546552607029516171856130019895186004825539492413385910245696515281955637107853983907984006477772423443691686901979937983438545760212758402966924842216288687308285018536576280975069988815287782079413953885654613656943223293859480755516637230347706828029816649713029835220930659531057251715158252565229460899740457404472306788842526080713029749856398426585160235682386396144678780730981740032440965564574916034042074445741582488352609265746563365108651963626745530222724902514671486702817701282643715558034085572676625733362283929145830585255277783222390390324325338520520954962091277934163617200987623784695387634013821318339576)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2305133726845542089635254013186906170336501220699109740633,278641280482355994191693969355611420651545841578766974242993285712980457181286,2354194539164618700520288079398204239766087887953080766644,1881855053772030354344215728384,207357680647330385330054863278663863943435618902187144296395854141,295009779274655323624329534,309516889110017677432475967,261155132914114527249060160,212295199244049953017943306162248887110729129385554821050466980185,302799355967505011953180794094969459923687981901659821809510535524,27155877354625513443688,281388394390319506297207480218715788032858540952670686,14136461674526597389924447649911051036616527181509276768774677564819132905,33913100087572523981766689873875435,85080733846266708632088552369308717556,14136461674526597389924447649911040145586943717801072131431529157815849465,1862084287410189730055487115771,1053654997554320152888446146889379649863185217956401663]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 102706545119330379900711814052172309895328318800853870350831930963505705727521860956813391571688242771779027549024502184883152368975066573805642957361428491561124743312047810469817191695030390935016311488617342110331280734670329967297424733044142589860499164653263948050775121085048358634250168396443704013384023572818503037130057599310950707760503034739188394196026285406166932899187786102330906131851679336383769651621126625786150951168052060904874970857842808612743737732379072767926059829713572621964420593141674280602233243330186892295239071567550032452310200877383381007738225229247766493340005435685064596871846957412880013062573529196066732291223333022126872418796241900712724122198670108804256505834753413535453808720140947897784031712547344005106237577735597268335617338818366888234388313174403364181920082123317439467875898854373908047139797068980034584874906179129590150352666271100677820449402266904785338225601626541956079726893536914933004905849533580700603916710106404090452347453803817910963400970575778315059881701339318219075426720863816116444059418967546269551192394715285836966537899809276909710191769267809321845388843563901673436457733559768358194793726179487123573731964912789237037872432274618028219076415481267938172588927080342764037079177138284917265938933989893125488952338562628098636916790329446143838414566068292433126656058758075349407209725346139092479789314871645716654685886353447006154700343706450973501717544768430529980388853641256696740309917284901781865799685785471918048728075223459128705220416312232234666203911581340594487778965886073709687066368227406298019221230710399476956083675694698162846699795195874638091759947861201868898895711229198597521610247214930618647886561118994641561382593808708423826363569503192336398022352267108144246205800459119011736051288155794109100276429718807430222951048430944631418279135519466667498281572062182626630815350487295132669516732022190004081294305398006460699396423500899417792289709462381324254769747805956632353059349869747340299474264379336020248790980515328461026079999624868147449532124342336895580704036383573158333977985530182925803930070883692635074165302423966173286285407160395324849032606056336315035974431398755601913256415270434231800764736421456527162253018487915998866520112062215055135121618555398560994267667492899850019611198159647711492199319064761863214650396225116898342189429427967862625157607485673184625240116527017503945030765638706089824566708068018863949914009805085127631763890112205492233656248035840548365629879391338533717036473734063326446319059824659413167642028715711968714442381435904299408726613042324702860591098909591054026100876658222529278965283807552719030076519503272160906327254182175723942221507666043060060160597139095613222082722397280002032677083148237386202768903852946614893644942716703243931361017900628340)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1725642294253735032949761676014531266636008967078365769737872200585895,667553304714545822323079241463141412516270189512020651,17850540996659252407963183596753581,146231631844632595875175642670782010045,76370374483976447219179033404750027076398519735026,282921554708838226303341299,19229903306032594525466783772103459,1110764067502189262417539580393220599239496,80427056746302973590760540080161870671,13694358984168412094171285956073661285154470604659656059542161215132423076,1393954106276344124163386473274206493561768,1023675710514405512932405553099498145338289,1007320886982410251457752455051406848185271,1756518963796183682438739883651960771694088074344208508085207515792421816042148858,27747218061667197408251,83565388491088184920878483310678645337168220751609445958177791]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3152707434647802941904132471362953302864511297677813927905167563156832591310476504685969223873234165337993356957454458708369527617574638348536359152677217928723326860488659714178155208055565050327223705584028174262872887915947811435519896860727142703744682137052406753907532258431689027012457197216948523818825912806598095720274531884080858614529431223423477701713793810405229300480721927468125177427059923999179952048497180036864559278612223949124624563186978361344723585020642841251425521253496591826836910585527139937690284925492504125028855696770499830149145796532028194249287292270924905766094954362311995201616466323684298615775818239544307453298517249767696972188698499680425035057922486033180462310446925361532514832456164735766561163701903899194484456160685081361869740639418235081965707122184699782526433959925849795262808184639238874837763555578214547217028265073689274869145942754673355162705237571381264110600481854334578252404559880461726656693376600169150449038298097689692898297595273370485682578218454378897260889740748365837490138495424386862982548257503728698544227269436772716386831558507508041003219765714795163548643109546256042241482261124721894421814281412579970464245982365700002697350751001094164460994985539711478685175064392703329909960388105666275669081412082504076751861332089979116271873321886074426684747367230418068850382930795736450759181942308220879256337880111506883614233691141007769519652375923888533265490520209046202074325141320436485408197049835522524793909805654456202012102106786001569266938836410423369451266847359893113063817823621776699847663926015321018013757465537358674154506916625495975366104064333703593373884026391746099239583053640531998053077262453220644351671861925635906848601118859506052940564995328173876927839793258036117317195232644211448799362265846133080510396886436385913980732749179954043536630224601099834013444429587099891647755413183927476618954710544325714721014326754658779330839148641193176926329694273375224279801101011613711923008855800506705292328681969536177112285038187983861103181248347132348610275535874637827803498204556344437455071798628178632766348086479879646099473389919196954464100032780315173564904145071594848208905997558909703030949047176845644252689634453203819683819286901736928462615171786569027414185834394060571753236290793883412839785525341876593752402035020842164018547319148957587120604264122848896351832286649350218751852730264607102454308266209421419380812287005415651585609249272212368935113537965355461196675545060559559143675466682801155358880118423640019278197235355658311019225946175796646245365751965731049777086731617297891948087163363038534726597433355617978226468658616000576997782280034787227631893101071284662843303890766625319573349237721116859093761593629723873554461724897802328533947958906106312285952671328712661989)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [309519841453954113463637005,20770772142470139824442782507390013,20771009875323865203289465878893631,288959394504172196780889152,2367161405736433252528250475585,30506011840789780536712614140761184,30506011840789780536692823468725345,309521317247553995839919216,1393963412008169172878099115097922611336308,658863765047480833564429114803056401863798,29856974733472189069180194777519247,204716121522546432317279392719275906256,225986365603534355321372511958850000083,236611995357477056886263443175060723007,236621487644028318372981568469512672578,162184964378315542895138662998074643780,170160007675944926353579140730567710027,5689177227842784199685588382431713594089719588830697117045,1294232135933539900730325316042787491470403873609134099713155114620365,154870071730134526129472186684343244247,227305210901653616742782425,222460799715027451334514140,83085918415786321121067889502779397601,1726804726171706060620534172544652543611080665762379035299307676679605188886156790,9318339221375714932650580287039584468044633695983068141055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 17073615561562374917836396915995239136145774105201231652268729863493634447423569062387765934610127414850433640379880813111165689519680323842008972233435386857505936259665340741015864512090755937064448455383609450364549464603328278751814297512617831987167423193714575101081364055763329780115328907261610681776683918070499439485824984377237184211799442209767002215015892450818277435699896482465211327807769278390528339859742507900370338699659699937863450287995477706509256513535384281070294268001861221958590716358874949106413777038322621739013630221464751486603494092299585665241941294426000139147515545315279811696960224271432115410574079029726595811174347694572965586199850231442336044066832799638772997218511755300507252650972060068478843989833190320834054784250106576610853934744347055416343736632011775998347134147336820455835950871369307759230731608780944989432624322136822415993961298242649434197024509025441563854137819288723619121556702044067525700921681646500537962492707844740885722033989235258899801464090112031994532623278925810153979162506688688345256585146205806108881641607904661674480624167038754236754961586775466401933972332723069783200566303504804295480608690101160929215651561978700225000133474386497640517373277574152371462891693015962139837909566202871961441990607602176678457221907194792578014272334421339417438747629362411900551369861686679982223281919760927445907736390887708885577216672012921668993633215171556676502038511100121784085148793515170858798429736622557251219870567639566566518581734726670232786202288436287985392513893631624407009392204911617775068671425618023333223989688398991193922694562391806173545623758780057594734036529556601606423293836578941366759392337251884539552252696540223372207146628229413425024996809243207036055348182281102251566542498098112397632704516260675949885801948181411314573547031135914420446131922113458110022939958830934834404643822116328484615089656738261169101596537706070593116788413574538975979227602967795221673832073314563599495865955688315605414707561403533314857705663144077931326347771797970416097172405713470315244353478873613575884002676958753299457608169854995550651129047207431437409645053622407934134126140872355587824045462532925365946557369252695019725718484323130376820457704340703700288569989424366869103082459687726328328217966265765048414685118701521044938357923202721059103072376962830206259248327223626793601984591202527216182545486003504995019263560404415852620097354321220405195599547503124524703249624254906160793169454629161659514826859022627791866302158044369139546220190085509038641038479802754581392875058304387191684271877474318872134270898630604908808160004306854114668384251018417517290054314351096298408665147664677999969410781997923229899657596473525007542380894509661815915582695377620846816672055710200139118153515806838366076)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309521317193286483294443064,28558900489821163023976308568282681,46604268633812018665398804252161818891845031354331957474121347,694479276606012826700619238425359129444619960326084239,93546988576486449170098155017567604727325492303549,93547256490364370028560340112661419275569932850892,34643504541972847946087474830399221,1617751495939347578266329497087023059554049606679620969486398437611351,275159607076763946997125635692680599395,30587141450186330066371033696884585,10381466806295669006663553556825271915961727774545193369435734675697063829,2198774960039219646396269221783,85080896432399607344208680686349735833,232499185638605219292895281891313149101143084031765334559017555347804348635061,4305823912199509942,15542299820594083971418030687181694345964507107693581198038930314324611320705433360383]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 51402788216506170766205267693091815801466835525217297992653960928605231298669807873491271171357827404449181608043883343314463336394174177489514872100669780818304476529983839595511396936023685735133433902968023177304672677337694611994377530077593647473873565329071018390631233510603886506118442995535006121242416528274635381932751568219037324437322933016521622355946520107784438825351426464212076758411304582100921375864610396262770589154435139024303731321559565960571263735600261462355097091339683725801240387453330884166594028190034162271111940694466072919578830778278443806800338446172118398429635697880025631168439948945900759654266151759456437330128471552937734494181034161492481410316704675319813717605710807478544492062951744329066331714758126191334603895119414058648081413103393251927071194027407139514143322171245285867468062876829747345838262971235922367225776014325448871840282153272572737693212363163712216537471481209933862002334509985660082049038267555281283692356018915813792047682716902747635960297427778438796847007687358992785650013898535368917317809869291935839633824278852645836174839015003294986654862835504490569652918910701619759718027104309569056488441007094703295062093009720426940652452817936246957841279216544083299694992791661406884643777024433577576215535199263411800789303839928329449606267278037415767182714980550445233863589916179144013318588049081534258241464208997500216926346969615955456957233326455313851692706065395772382374245237419447396109563583029481393543451164740152384945911818479508866320256979955493950601068799445015876079558456145134785707660325261682497113669081890779632254188042461723917213802322468004860100979935758001805069555988860456116990417451903571264198286072396745192552417425361805446922729725386048063877950197690331383552518363252417452097875087246223166739164417691859932297111034521238750790854070617488691440172455682400194129100251103087872017475419687613757804231128843606697189114647105387848215306037276225569258728224501900064575727861943714446782416974326987063233565617784623979864157203668284360219800445568980232913899221719140170032620078237294322163344366758739993011284521862269451254355482072450333815758654390598817276733103435718505194988205595479553819023004951407300287978022280887071855620451769320863425692742574273183446906460318523099625879062562490878848851479310535787711095431538772941732900750518382954453025110616648845277148168119852923143353778756560244739266795494317954712564146061285006522107222459944238716220936240605157675400748298755320005329795308617490223931732250207136269180620957093762330322557854617758796664546312331874108048089306365143373608245132139620009885595036393585054983140276325295526792186932399403944737226974220401021887750128387673029316974088900528932298047235492087322807377680242561581027384128268751094)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [170161467454786049934808116672653580297,34536322565486463113296,170159196122080137613480484889288038495,30830530401702795198805484865247331,1862147413749195516107245573085619169286245,74902001798,3496093804527903871868522485971,579254767758266057798389185682928710758785347885564539486448703716,154695910309190586308591865845219135820941327186620620181822658851,2416739460829466498525267515697,3050424500902124420003460176192,93546988843340275389030909641097106570318193416518,20320453361197609571500151796627247561978113399280614679020826864193264092,3383863328471047095686003908619083282472429040658350543462211714079231]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 9063735063581401004218009022457109824047471408326741793295342394462822414188020013584932237194700771944048106326317678641306699231087903190938715718959037133387720624280417929269335479247613985703171780240174776776202700159407313574702170402633018697745884747372824316474211582292118920736224810485664183364977980605432354562503482419956201106600944831936860266855392793343213364556414137488698412375231817709995781852590884501716253473986274939041855004430653679650712272144741399710030832670853209394911933789512050582260792088738714202748656520049076522734860007270260720147709005406926567851819937728294872896181476672747063147789125852903302580016503193272033795160021187277033218362387380264166453466760219189925933137946593004021326228425172870360790657836773448198511969702959374790748485902439785241404290260660811160687574695261535343796370513924628622106797091189524083621207021259626588898494409082498637407754110268302065013359497744985013706043996641658293749077830389992787938878422787052320002767304421279246496999079487416315231844713456677818543502360482047198327184366183852198909872120346899055836902452426329322147368697300918496380300665435703064345338454796802453869337024985566270295335227546083601328146265768026188836335591230943236907739019892260309364981772362323920375875471625383557800619476746608785580136071139001891512925080240110259974996731325543069246404536498546952814888788689879273972096005124544536060600558159687919624727554985109019440260746585933494730165456014650069606372111388022084162148018715583468450496438521651175130642472593212150819127200921755244577807607018774795695011205847027289124056251192261615995649225336526412270140163070240488983855275831900317375910195383278985894894528012571179848256498444179634555163396439665488990485333949130439553075401139825586187763360950317893274381545497992246660157550815834438614520403251311265006796062177495860678109729710170665379718645540092852656352452044134138073270996683524696574336362296172853155728908931166128713665499075281353103382341642605994006890358984832225090573842725162346682758853587362347854461511193957829175301435123665456578002404634284325121562241922946619835693352301330161260530338005434419977456647744724573877679194702773272803445021973463265901873499754350458217649620086773628018434257980154917313206119702225827711177335700108856726973286866878577590723720782754165023237067064218731213277665556939587148277630138910520517271028435205541236568305085735829082722412702041008441957504002589702953391567543947223170829681397689435360893527402943577735282845248884046150648149773838636973522848119901127821362788962652906914380316230569174181146251703310339283717368208166969379516941199129990711415229396365575933104334451548931114363680108591931792485156705750018008664345355681957703002185428)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1712116246189781292230538083684629962048585210996660622355549328136780,696978715322273232442685178436080498793038,309512756895317926462085711,17850105091843567815125831564974684,309512756606876443808946782,1712111308269989482064074623943559060848619772999381981657032372148834,680631866995914133150873128832839021386351,265987294922151439010519676,691536856232048346562072438830242864880255,30830520495764186554722439661017737,170160332115212391907878313500628933432,28964152526570973050110250131807033,1712154092794599679969507647975828781110199813921570194692406346144642,2476148492572930182280358288259,1756449307396565088249706230359369480647815721996433118937688760039784034433391538,2535567196015630330859840887731,2179035620733156281831045225396,1897352010651476072591101307982443582300786366257055242875693495947290801653472197,35625024361148727936904846320730281424628671445475087336657899640442868777790936415341248823082529840170755316735]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 298691933134808971686862328988968909086002661958436162807000174055198785307169374868266979884438999504035578315677518404915773517153721353757389390093272098077969414492441497749215879225220184286331026221477020495743403848655732298744379592148186192057969466721482054877300078281458094580233524549377214569928982369756666652506048762169162583853007001728880872559229271736491501845102367660620599067908122409645053636501149417753137364248611680264297869509491271754805123447818157709374995533274303319838675704610009540674452547057681181140643731176782347237489467370471964214433611660737183842391142715726225924216416126470382384747916873120061044407624524712876197050165380200481750206047178343208742274819932646343397530289107048511378884470462407132825510445690139461750490398710940547645590928373076000673622645941191263478669487068043064657781907599599495778027879632084283865088104911111274968669623596652381553664309964555185743917365750295041448658486155704499707081046376899749556105561535468659032837083677933216079688564587432422722380669619034517147287020035190346514871918598074083663636618716413741818677465853058730601760077754292040331597533896410674210633019190085327588007318818738281922425650670377590877192469024453691829056122370249894560794261064692625176673809633936194532259705998717721242409457334159998406047569169392631823658817461916711197962086942707935326422477223151060593802262019578711987449721384535815125679845872838780128838502592599582485609683734571795710704450243986347853201778201131324604709832049602983354861082119178738900073356211861736733820556948965947172073084446662994201079676623759247960643537488458252123991651093514220640623235250965314152919517665597828745866155677686956473123383883459324125048924906570203539861754928337278330161487917445294300826871651056351950813500043438942858277199432198354623069989592285001288397241227766815807847415942926218840005819895419582542419275517225982272216206167197678321882635256873155224216948989550360805868039195545853297671470874414932875900903825735057202406096755242866388929877284123063106600451060235304336814073464911232375924039300645192949038508315037607852804592432485055449381367407177140900944838060641678543254742205985498736700815117034483506927485681852369992059298932930423233820323608116451963696377035595728148398630638991643612176676270206549464517273868513282504695723806103916726570989305746997364856004260566915670338219164319802380892268937232244353394993145890776600370991591106641077924448533620918820899696772800820366789837764899549553976706473408147918763739405132326391525537160246697798659684031316370562786404985417977705990492650480397130787876217350979975621148991767636988337642223619412402167014218524948307320168462393248488123902247760307178776398817138271869478018272987138543811521972732813)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3763491271455481086040643918857,3050430553942991833956418378894,29074608980639240215731,1393962748367875472442148667154574142266633,866419994680586,284130922385447976535481723,34388009956583444471165,5174360963117194666684139023187884317865041279,20771623995141681014752196869381504,18883655508283093593648175351273643214786367812558725262237143,10142403245063541571758180453604825,28272869465364173046263319623482348702120854393043382287009858129200569825,1823230599086309361424943079080684281630145373808420054665754694345248156418203121,1307417024586530142936145747443,1197937505223938101509312914254782700903933,3486193907448872413047189724670,15700900733999219523096884889975072300896673279]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 38582851232235520263148075773582759251011092736153864796061615828938648641593084097459133933781571731934640945079157233142037453316326002786297738742241076599867441517082305960981891029703663254353899477145715997866820932722033106036009658460774340067768909884269354610971694347221250652763264402024273062619756271927738782615926984392036422681172073210405727198487964009716100535399890210814876204444217064390715097787723578425552814191153694282762387776038531907625799811441310963480283665838234461407477501304686797956264367033532273787190371727581654950074950579535275107035625227692083752056588472800532587813483009114510636800033453896616137084843366683603280322765645439701199670397866669723694511371639279771545792015603456843674089745717252691152369095095183550632861859969029422575734278414314024540795198701359026809559467495320972625879754245874350197236083230973308186317203468737004058451557062961383867733199724723759762685431648789063851230549524930416200813837429278992705534310814589345672300011919148337865564704379027828114777261184733552766829560243069856145239937126841387637185441328304065418025987611029423804298370290615775722438456721740280626672400509063444093825121497451675513765614372991959031143754531987999730653333428624046696346765675294252403887628174346939401019690517325970382185963844202458582715558227965569566299129236071235097286284972180218424552959122120257694311591824525707244163461466702815622102568133834291951190187770275780272490389762574632474414061739248242805667919075574207988481651539044941251357364071658110342666111058171818567107024646938654773996391044385663395019038824047167543697243935456186684952858525441359383544017457131194731344202272347183180193704817992624936076538485051065316196894864422782841942596765029539656363179583765733690721134574043936829975144353117643426263093595361902259196892358325998727822086365048329709037351556163482846735133642045446070009600472934585065299577276833712587044313122369300832782032569185687355893670622933871308149248267915023791156279381715534385826089781737620604138053358640512785614992364147145752064824850012411469377632442256339790411588609139352164568434894002158497847096865596195518817231298520759026373350277272510706567757802020488945834369511783974555248150827697049440213692555021593754525567755363572707372062943178392470668287359508518861406644574178588655132133827795586758556248429995444329148288816877891336632379783634785011061980529524525752481428520420049856787868850743598357193209380362344778793711070666092685803972755599037288499542789118381279305692209913751945450773752469015419497126649666307651204299475143943801655768150849833890653858817828817500424307651853636920664145596699119876840883177523492368104771955551274494396561252944633545302222036116888988474354533826425191837009788887743087160)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1600825644087295803222150729981532301739090641781752861660323529279820155515461138,261155132914114519732608534,19482031696802539789847,36961880151685449425629238779384161441710686636005873437269528,44195406245097551784503981980278586305124935856544844846620375,253901430926938898808397529,2535523668783436422144662134490,170160088815503791401106830765908254431,2535586541190810320817108836139,23070378921980217128874164734918367173165497181951054681905687845524758984025568337759,13174835145267856079723850892802972950008166462250099606050475699492883440705139269535,208698694233674632574857093867522318240,2254111490804156874202529509173364601479076,2305133726845542089635254094316544584943182903293706919865,83086648750906403705342397664388898752,9367750238351931961673881515684724932446988650798666112964,1257898213499503969488221265862,109916449682189463258993384460907767554429962526317670169341610356328418139486856654512096,2535569614457565370476894117857,5665069925586703216749051504324589887200714736,2179025949326851566374631727090,2535562359131760282412054962163,2157012965084991782925866021195369472227103358513743010312923271159806,20771366402055180257596522304659455]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 48943453353413745450928259052723897799564128630607693407130577563956042179154169605711316476019647316867800382551167598098801350878375951995118247095195007949112739143834616403026851832076996968649612494072661122932231607577484629686774165351963059404268183446408292312736811657802021699953384744700372248858980714698278937232464824115043257037305221670305316854117555327119036434172635169876397184137929610083916558402189237113124330024596197675203116588518314649465682761125365727856371466007504477260805353800349639758163699331834900017037110644428770663289111674877110908243941192960456031217902310063993206816862430265215443906650892392710882414093196889332867156772733062126129215985106862559799987950750223509479063850938092349962668469174032981475743745411241945931388479921737359355628889115738258623846308467319602048483762638036521574699374785062283042275013956970199230372850191646013630805423280210074607385297605948386056514019051394259879351031967909993839913597219130016036648584367564205769799981104908195944657421666626406614685732471674713276949708849323229490099616344128712176913609944877726021703729754768422489078570588507804188731449814072135723375499027284787987968831331356628348887713288662947733790074828918799874811470251603924022065565759361202134880510934645449975555151617577226588155772884208598854164911713632499012465215585282971982354762404615194131178535656676056769139361560483376736626833598896412516133661525957911951691513658171392081594788735562277437751887804366700660068846122753313117908060931818302838592397630589747817670210871803102571938544230683625703177857447559437307187208408363279581610982753203798839901000006613164521347636038511124791367814815194259109369506088918008534895376744585074179165253730277030449264424925093118285996128963712741356460889640444651973799605141921791297570147710250041523124858361916169815199763154634307428722212043774062534884695056031183501947513391982257479487585167916322996520567547340675239654927149892904299156282868358978466949650310733434286413649414720271953740217359316265679897592041901200538980511297109580650708754369927139452340911340817680220525752422148103856687504291756888409565612894800873083155331265707038606090484677962803020428850336593554809945236596524016323544970900108415598882249243116585702758432167980649069792228564714905633534960523167880119506976337501752143948626062117371214473269730438322460988926968636590555831089473067502938979059535147230648290916177808957590823933496516929244812119656814227530401421654274488923138452028438202219717470562121588273569979096516540257956252022042637919492965703528514569546809864128206152251008034785627799119133027321259007991037699530660576198402168774593874184750106349669807670761911130949407837348850061009052880664159926530118998233688114857095424407390493030618982450637654841108779313295290156484593)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2967198744379531667589823434739053132204437761992125734962,2816208364499538223739522062367962550208704267254848778238731225230805647916949660,1685195791632006343416469992556268393179687731715087124508062704099604,2967192756241858867000269533099019543881360939022547050773,205709966501137510857417496692418820936466475124895675021030220102,205710569102904107978770824928203448872442420951018343568343458141,113091575234456092088469694268647043847827196162273066769711897405301922619810,28271238232246384053106224903713941999207751844168060473596449574705324464,127322520093273171422522858640136368810835971550619284303601624562132264846137481842811326,28272033557259904040397768720105511694819049647667035492000309963108016597,2816230980031539453735002107779365083168118921419296231790324058682872394999292386,343772343110249229241843934912288136809023133490090117227029658433390496604650,83086648750906403705342395465365643755,6275113843141528838387834317579288760906686855459530088887740042178496483000531543430049296441842,1897358341705034665881692722774362329140428278568296527440102646877354865933705727]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 767981107927623093133209196353765111638905985924409982076001277505922359713730117376574790689724209469796966154880370211016518059506182379816409521534625694784074523738283939680146861939669154551391743474908918529987318180131642898663678370570879973111753265489226201826317729260467146676292147134104087103290470995394576185005920478939326519087051479518343510264156581656313718689939503085154299275012514915289076262603330995810220912929123212519268137053878349958080396646062883887370506113343817126510638990660311059053028033897243693616660589123579487267004840386237773735447450817329945978137875587559612353784011333061726464223327838680106781296189998287252157308128581763518370521164316010862286784727149624598587962470537468980052300364840953162592191252477872176901432471199821834421624395080267573088872928271353713063397554357111121411540889768544489370845991716494431540437379213481745145185579889233542288847089523739793929373357074928623211934124608493693044641139413229451878527004623759738162405437780300940513963450151675002165562881328649105908675255143863788546646271607377060608997215564012449724050232982296170799187578621195030798019864688418646596504843971665956218603916910649075711512878357701438184225932373256393891838993626608720097386309820814602695872011365489708157775302363804921095002384215399714830048636753213589069415781842586618014521248039887753788876562942999370780372837751359900131324596714912506306366482139776684771285542132355074537717629997108056355153744938420906578840960286166159488505720134294321275370287199080870652790084592478146569712212552387810995893232465283686173938065598131021693831127786766921692843109338368436826701494994627040895337734264792120446659261388580192533616154974931873717357677913075313757836762334589374828242435378601021045200860099264744025210969553294113718009552511792610126877032535408933265386053571492862427277728396695060381282597473551242132570459220904269345865520089128334274525644827350650797041307874671452004081512519795814240464907639004126476954071078524268691412466984747538443479220301379156128532082184165681724356182367085472133621894681738982607662786378831905757674153680085002817109695265641466730271391792460271251909393906725772498685477832912696897395211745108441064018458839670690947065998727215621934703767839324976919243764020272332924410706030717534701667641988960612507036943230397356604482649008735817482138739742003967578197984008761039690160793752548616742917712627002748213819405548540433763245653479347105003077932027111976330809638779628742517924731820096793856003994940937252784373616340971849588790690555259290389227596117446962696979436884080870054399708639505158894428549041933994510203604049673240399346637761874360867305959903287795631312882024324676999471765972187767105115741515858914584919808)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2967192756241858899678011960728775311712757445459907338883,25110712075273568597432796934690138829536326685757688124695260,285335421148453955318244062,1132582019070772789593884838958237592609504,83968790560857883665128205353010952274606923972343530946847470,124961793134527297363079825343017149237,2942678815725588226541742147607035796151466185866290029366,8631457921384097467909012363574717858623612795849787597671,28272869465352924479953506691553554967474466254825726866053378579353461647,42075580208581774841495838254746642189745958195939470409014959045555151765,42075580182253701924356541580267135268828350116215696558877681231977407482,3367337155829680722554127016955,1916641115200578097579841433713563987371007]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 107333055929086235174545453767688054234166408160709150841786423451060827511635019993019096994867823161850908304077172117972304793596345934771063538397136731205302479275520890661931577335947853018932159309894308848215428412526957626727042258821711053619919075076189764559787704117628543087411402444089501824403163896705430420558366532203294534824794495847349150187350526540321913752667469334097345599206489943524026454696560108650947085572501801398300588718930384202262557094241985285498816467257573149541903500441504564180141254766600356907982773430155308144864427395816094586032258008273769667140560784766015032639792934966194078191561927800714865389658953295620262067642450612720942397709916579823207648178756142715023078612414339158236729298746830995403197063016384544966859695726824501027941731286691309507627773500433586360336483404066098406978376882307656053356872309325061620645317759655659033160840390687011431717239028167126562720859247111381427185082222301851993045951703875593100168868314316054176447192061432777256969805466971746576577493436503237614099829153266660416677134259442588780855314475072431452902617954290127798854476884702432623845840959445409497137484256487382797192475222646636942642495927626393872333334277613194371921501636459771324606233144768971518112274618042751970113064629301151906896514842465899378228114796383169586542784615860987140425011112662031187013886935857460173053760081725463455003575267160601559020060420563832624554808298948581793317459763445913305635862614126469966982348729577125685182189588980145509261409124797458812219584224252314128002567417638836015792719509513769138590507802190407933346927754765498388629103399544717639345690377637130549642023199898192013629770380088911948105334155514963930130159143030597491795338814752800509649640794263019972559092215673148011107491009841075219106375114314963499719749953411019794898930186849961987879454875498616509944815053244588976449142420753263781892573005721823512791459239281881312665562019390619383008952195277596915706724413620947182369001148123420828523656849333315984235908494213632555218631967012989691413689304360610859570654375099140779404399669318205971082277409206690851860625622608103473323938119227295859446247566792138681095291437246393561430389683018801075627040273574564335604400100133417721767365648661100468884708231058645121524389876035885959025731317369279936297060998642720467926042133342945136712373766349870937949513197213012420446616316691057270076597060135147736943462819455973518663724629074262035187200939529480412074927449543011191558639655709522861420425216091962079780120065918509943470764540382357856824682216229432388665628715881892734453987623296226594806952572459656700811958167140271589354720208075838478462736134493938621306434778499331100874157578445743619409657)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [344676195757896795797544372145323850490909218788959225524433946278991711331628,344690661858679588217195382999775120304569968973375288548574421132044690154867,1685194146127571645806613531988664297846895995354913663488102397797849,1685194149743231285246649360401546472719380660923746199151296152495606,1630465707926474696866448641731796676115876212758645618099902819254443576226113023]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 42265569888782696349029220340276380493662773137346996917092542604923122075221620845528142305480297966425049727648370912392292678770378329274114457772408713322445702357480549340875224147272665256048885856470574426480360866324093826558193345390423300832177087256275292601148873266964765757702643668136419897060980462126708521080581063289467040713070884446306236654360197134348589000420817615315026970499249069206601282874026160648436988215397857222333998580701008035555778720744100864907055722656642024182602984511564920207541268794349933331233375109889024943309807328146472969005027714731304856910959633922463066214490059089715590979118727241072154916731321852806287623148994665072661270168204847693714597739225270999727593845999696304780293123697969364308153306086839986814845263500760117671312687396610036245293488013419778695368392501291033804155901964945533869559328201113406508961202249719022086808855078850059234272609127436061949383610044857290298267908340482002598865777026577725462067481479846970406009840232950380003443202294366100147392125591457444236504276911669788622140024111138541291278145470198354275717196584922773004214603343372485631043867478779894382585759021016309049099654722673731769312114819531942110768497709313032479337826021144678603690546515992015657300130357056871205275670474830742384022080863597711612074091679973767142220813537213882302005183804060340338214433774580558386309809396464916361087902249816466330853818276029710367959445638964526580780983531862324194265681779736605096786265360388376573157786597523742072178193750066639655655662556854091610961453221686566182984378810944670948283476681516385196738569386614366429663590035056836758875104666001107312526209413267573701941331189843408516111715289916618993385561631814377523736632072516983621167265177191597114134894960539685854775344819899921866541741831866963395183018647826566557176458268750002367466249252863463956257033501845562505236061101355846543846179842151799380114698093931147587894666445891716262177404741560803159496961355280269527090605203668812252452572828824736407864376417582653992480609944043585152496541622873702291577593780829286123797168861933594660642904236673018232367403106031004520211425589648555749055676068130050443474328890068706422712154901756031811116330114310335100501051924191170321023655122610175050253629775102456848677029259107643219931074815820968517271151602820279123701071156178430959569312586441971048423288888010085953927754767474859248330958563058859924601636688739485584896580334205383926972882953481249489311064493532289955752030195592617312353971989344322374323798758407820925794952691604305918623613996114711288929102883704281463015522047947096949662886475607197252067513392463495861358488336863059373982531897109950138553109465372520769820693249224496794365)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2535598623364970281461831853574,295012731672595384574830178,1034580697397532608596266224913880321648329,3065272470126168041678807732778928492308882441498953672396,19797929626853561205993386574243534,1822441188097977417226865108687,265995558306801545015486162,261158970233154638063101652,138854074704104950524659403341556377037163889878745,5174360963117194696409209141979780315047683804,83085918346450797260202215567088707296,2139382853850444818098602665699,309521022045592426819380964,309521316328595364503643878,3763491271455481050865130694375,3763488851832612105955277465321,309519841453951931620288242,18596551996449538074359,5174322840856977451371709639765039052998993688,84415795537805400529972387965500188448,2337467770493036663659427948321,2179001756641630293380972439333,10223562592826918151480454874163004,93546988228017366454985144823503167770186163742531,24795396738501280458564,1862084285050087471287615645509,2282660126985163966531761875089893496280702883964350023108046550811527152366937971,357111451480912423434716932486942429362420398068626972261063223208,34536232504480978462634,2535567194687464722361937258412,85080409535697858171204295729114802094,32468539656637070862257,20771663601974991489778396503762866,2178924385389571278280120100804,357098796181754855221087974430833579138781958067675696638355204040,61873392536116809459034134994838447927348720311234271426144218,287123064924724095604334960205500671994,1941288267277288304173486991355,2305133728673088164110655050633849692063405784705001482237,357098796181754855221489393296235755067162053711548024885296130047]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 143310060794961121487510022330224997877476765301034716783211805795926690811879912712314978791553643454727887682946722964599049375726656624867529857635024069657424212823308311566943179228214499602108537114785983528558822948439982910299789945962469468291622609672523607665337093435288479442899258734165744446022220419465920493038907277403637557804588297365003616076379835642428332280756836293439120372123238298646265434010093403969170747964564277398047553645173731679956495485096210004223331228986911835317887928027870426375585208317482851935568947405465800396672039202725313156324960391381915979748517376289377509457744536521580799341998163594577093005014307478313979273453183411703663366577771194843581554754956935474138177415818365217415820523764745251843410383099301743927636001539712315759448433569271255924568836232974585145501668316530835510077931751190016678662792609814811916924050761610085496589600463947595116604703861253187496282685094114869551618033714864503374977515076046333526533113769395686042281938618294382018076403685385683583000169384477559013900732755136813133502171654832482795660583725043110581422181656914895768232607574069502612817606456963236328613455850127496093997862510589064529861698568944048244586101022012841005795620230638817171061561770342865789056714986874875560119142330447230967266460992608784183613199808577166689944540809752232987652210161474342601251686238161018348848484782511852869395224841819030093292083250012411990263825460827778147018136438872121057759403709458112574009713049701005583992810524855987450461312143834145946326122066628722355666868578373236442750566387235742219284831187225497260902555814641173605754313732012408160272901384546394570684518516882768650032571118698569344741006582353678461122743280710548246952157337143537964402056393936248157999160367441967611190289401283706029075362346781463270233802950778492892162357266903558440279945985361480801035626149450997174581485736196252222839790879203404102591401085009324659876717990209445693718464540307300494570671483234388646894634853161534696728491655589523550154873272075372212834447053806981467814610322100377222948122766770124217876052780834347390923175911306104268386494591338584866040441783589463334781320538516330886602409143727247720195043297239929510304432804124038165690220565495669616252341714429894522752544761052008261500138337410880463634449244594730169715689717404730167624185173595035964787283296461759395334336587025123506181025887300276434233126552259398881909279980595917646229869676811653848994059407010426107179155788570677037687431492173975508339851774530135735587800653215399453501654682657823919187565289798824762189823706038593145473716175640045495695206572621840013165052282637773231508639201502331687623033126728215573135128792582236378256152974262022773970813100354705999857884851943553879008174760277202991013495674429082490984852867408461505727738040224488295759172353671100806273775443850615068392)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [5983572038788865088123161797606243761160524830465726408956,43591161643280621975230465628277076902119313489495934860683587,1198462580962195445604309559621,1862084279737208899713297312088,170161468306633891232992272972762736985,25312241389834607590940646827896352298429254435216666359130538,20771505123888708074341511910156715,2535528504486444453575875586476,261151591103100416586181043,309521022099644417903323573,17525824338742845138919611322624439,24307292113956392313183577181372265548179430068453547396196817,43390956515619120837171359716299263689692426972597806841358802,149923331067964112010504663,691534195747597913528442092900127217445350,16771488976614928004260572665512819691804584432,620379525353147821965883043640009659936019696569048474774132648447]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1528811963770337050689924396237053844819385423969679735751293327114536791399813980451304630044537064125780556568124658252430993041388185488993535460237841506285126709193309320126434635816935748270287883439002957531333307278763102287998053325246673119102481972026782687639217852143837069757517473024618182464642534335685256757516175975589209879858542591627932915330495467659416675409493835934594131978054990637322021875849829240655411811283974301543465637449754507154392573871531989420315554964333771807005567316317053885760891173316279779167214256509951873300685079456083083812465518620571611466359282570834672550733661953038747520822111022894929501965206821744346938667139126523153264163373880400453573621480576109815668084909077712359384651295201834518701363834465125784366346181149148199487446250874243671340220980929387110887535471121357746045362675887464563790628361383573316146687042228081517064388264413174322975931446654580393301061906974232334431739192222934719830456234204100551881370127342688442503105460199225503711304158432555729646638858369038314645031748258802978661953462166919689583560115416963179462615044558425780214505231990462264026912506523465952619353543504744341889148652211478138162698136974153159739180536367350665247269598183881011956474356367209451018353394439551497317718587531076677910791308418065794152877188300694839605454876572619258099096795986342214887772545012330835238436925797098017229681883600968660590157831651925067635930171924313714234933016353036965257784003466344698793811733492606595296537278191846286447478726018774029955337306056778917295637812856142535866976856636125770279128166455222712870192581321688566980415811251152270730666271037376008641450358610869965891030368762718634529391739851374554689424168030698298607287134972630893089543797369762118519984526076079442584551593343552811996231846846221642506660754128593512205632820488713664931755421642222263092938800248533336931116568351066671338386085093241672319861717059998944853775517811732816397065246587903326649046013508204746246362970855934514420128813234217345274494871125912939177215742623118279759286214478233975247540645209145895730016842228721643316552527700439678764403291407836141011554287538765148266857359194885737083867312299940547241201493600742259612324841362226720235264610123605557141864981057687417725921171425100237352966949596038304032577964750305588412400546322689095715411703297144726026614721448254259766771625856004188622200507712968289927581140738110822094478966338419510299354725456226685791577784710546789183097217577424249006761761851554234518859177044614736604699307008344050641858949318515629733681773366078526426922406506436773664094617266060714917880810779812479324578107881462384372213157844399557807814125848200836183512079920695154438660283005415335174315250)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5296675774845484616277104653412957984723328627336047389200,20284588605422479766244762825157145,309521022099644417903717003,302264220284781501362629280,1393962747394171297345124245850389884725923,34536322565478410054308,170161143213603510025399855116448656173,281388394390324962113678478310125071404197131749321691,454574999820965605759806428,613532320295901,2367151726802740031521340156897,2198733852134998954810327854055,4278475532591551850779761470440,28041825482103433358315,2535603468216824822681478065133,3763491271455481086040912358382,3763491271455571158033459768303,309521021829217316310248432,223678138060596423231859697,80427705743798627776626941007800331250,85080409565402373894641550811883793396,35049202243182610560976807781362679,225986365603516221433988216122044476409,27747594198527414205355182656908282,236630168396481928782963299904695987199]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 9727541722339416096388653336229880411238586802452841635123619894270089213470467124221724732091171572310695924731798759384553842299882738578684518275858068383518035882860386801115594157437582272011034801000677151146863245277255652097699254353047614033699781026202106034225490234918458972500416520472654172999208465014780153951348799798832137518663601681849921685222126489846768002172289833385642144095386652764042905341798046026305329842432860384952884238774014465745427583571928707841602127703384493761395734137399004771398673467121076170400691097148685697854536132856349427559622836258549925540264951864897667815543550238900688277611651697591874446606132546043022661978879398346192325425290337421069519829216063304683724949074744638481218509137482333473431337856252624623731978178274255982323158171428086894593798143971132063559024720053889239970477737796105845550544932165428048874031270191029533092714355868027237550216408243418896892586166109914751049620916029440281135298182672877156313558733951980347348373508405520701937640696280283122964943463090307632206154042288293881479091110370831217999491427794951961399066012652261061570328522062724507102359502912364816616017543680966769318914720058378349872859950625721368283633617993053568524445622509442139406497874412156241262912204940049969750351847974021292403143075440975184298455233039728792830339057338464833102947940102190554054041817776235010436825641116063753594679815906581934760044893528137591224104172622388578213716959134388041154605508880408364098426940923123678348603425579381199810114949068306783967245282756860251332240961033489741623717639104408862825828430260101468747853643641421758696747946107956236337151334039236117973106640837733846177195230594418925619549073754085731088525798783792326756127753921262732097386826049791246180133495108227186412578188147385672208904220135725934466552741321165397690150595148762443743229119809670245187640805772993655813789464340802321649444315216761716129904267579785869473272248422751065313071591403994873602754937665987567222903195265968852484911044482039671477179324624140259096077798090179769530422427197969175732508834155522614010350794510510748234983113311753074359134223786508244588821847517032323000941475966206304940917387046262054578661117386214551241180037239716541866292112820519005465913449391910419063510582654377121111626132810371576556629584138041141370767424485631876971291614736171365147477626101203721768778512292288009736100028646656685889628668433773740171696724270176064233558381885577624305615991645814725049452454433205824442728783018762432756561449374852786420589719142508959996260883917565406848660429669539279908590648976108718230741971951878850339154494164099730940852641674609472628121113980586964237297730864100144513326433194641974196497093055101047941024168827011077885205226732765554625)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [11419342834629717435670828586998769538481220612,2305133726845497477264461354742098430195538491721459592197,2305133726845497477260473670754743682576827070540618558471,2305133726845497411921606842780045697710725541854615596040,2771033326279917375420182636860559302529764161709448260617,281388394390319508291211772800298547083828801495526410,4340533249336066357441879196421884240671579758343080799243,4340551208268185879576938083301108658357325290442168888332,565740710934184354570038462956691615795671316079733773,281388394390324962114165266044133025777414064973179918,281388394390324962113678438682745335072329039637277711,4340362639480930897158819771069252272656997203401743952912,4340308760126587571832952459328358353343341509868922235921,4305962470803565586,4305953665045818387,25914941236146344361161262064604721282198509819039849602247700,2972677039846910997,37783165745836175879191,27156814112127991049240,31878297830102413667355,34241048387993196063772,311025472045783215535841985032470005392114339775364083034974481437,406477995644531160528862879108851840229422472645962036626577320990,34682941583427567250463,5394665692242542195503914574515694066366321948599880150048,37782895303323702422561,37783165730425295498274,454573966497074688226552867,5122600516452842411091112658592578637359464206492328556038891453443108,454573966370951908428540965,454574557099107831360842790,454574852319145377717316647,411052636774753270959336489,3451235228192005741592443975248849570198757051274891828952596679388205,413470488450011326329351214,411049685295701477432814639,265991426614281858456251440,261150114426746624975334449,29731787003933715487293092916265435163955662573731733464837170,51426333300902690839569860511871889651677481638001715408170035,50220050795064149258280130329234716656435312200327126875008053,268403669200385184256388150,5122595577528665301369885363485152892586467734713675565321292404124727,5122598870948775545328830050696830555658533375767583921339601936084024,5122598870948652945685560779588161887896361351032894422209827247909945,309521315283707463119891514,372367009952535209028414523,3723985993964926137250409638972,2139341748600771847676545264701,2416732202847041974098887896126,27747505070472248560534815502560319,2535598628087192530390775524416,3723878398533908750318340205633,1267801729533547841065360976962,2547946995473879415484533171040295631753499705863427036846913493298247,27586226269962689858565980462705736,4278467070700948196155867688009,3451278010906652832102696733475966893507122141450933424634516281125962,27586226269960476249266131072347211,28559781940609966855596449542990925,17930848520775196220440383373339726,28884458940920835214720812751187023,318447792873869867814945444756024309532923352107066599146616960062548426779729,113090691810923703699798468628769567603799967878227773012987795868220131535954,84415795379345448428746885105810304083,80427462463834197409725178481660718166,126291588978356365786490441421923314776,5620462990671771225562761703377081559423970393,3065272470126168047123326820468423647137384639441515211867,2354194539164618700526270984632620309558358758428734811228,36963498541809141746592813473226424226185381557166403016092767,263311665033878680980687421534627786500681137800911079545420016739,295005646213179884780285033,855424878406765,111947934830,873017064451183,32468593693245193645169,32765308862096431934579,30937186582814727619324324957006110713444551876875937810377845,40979396928775554384333634159350999706120507710953939775155319,355471169668394488342014337672137581577323507759329739025921764475,50222208548785688429792698881848944291765847385011161386871933,222464193483615634893597823,1238086335987229891461845380225,3763566225299019050816625339525,2535582907033158461037272198279,1267796893830773849479407365257,23964548511849875718769066740746209496566888033336478966622500304560745611,20771366446786321243175550312148109,115805894374732738091279814123673144810158975893082803222156457359412912352399,9168718846787098684572162750737553,343774109943819223144644278167786140495784028284529858117525996157964644412563,30507794482909274384905731513838741,114901268596706113376613319667567642755669910984077558219488797395226422570135,196320342201961191510652810968999451684229495897361002281434844468976378080409,295005056259649692946295963,28558900509164714133658722028547228,2416681417779997295628741405860,2535528504485291532071268740261,2535528504485832034396907990182,223678138060719571755396263,84416120086069619899548297712387517609,33945450215193973845162,49618552503081048514284751832653636904369255424289929318001836,691536855745082326217099636845479807741101,525619979152559,20771663611648759716404789316119728,28640030157249989430477396732701876,295010369642523277441133750,309521022099574049157311672,559522975822507974100159328433941140901595751688101692879669980354,85080733895791564791943529023392476356,15165138365542693555903529611171308303022189767,295012731402225464567688393,253896265442083553451732170,295010368489570968790265035,2198847497065253061516075756748,65286421910163812320963789,1699049144763160177383719199348800829500136760979006275407348051415202556154047603076891831507,1822429098544362923278727670996,85080734133484514815473901388221541591,2198811232538048215144958815448,1393962748367885430362649093452349230247129,170158709265010602108694607722730974429,261155133310233358740516062,9857610022910541487107167203874683846180793585,49016146818088561048464672373556754037514222753643599661002105,3289322491354813353406668118919889411240895209990152209523456635727278,2476109800747425235229465275823,1525301725203140587904637496754,1203321535999821967338310531106654355516853,2816230075516270220524757837558185917538663959450182784735094272166869728449686969,24990275915937265271761032919575995,14929319348884749020521912286866878,1363706971561114028668503634366783260119445342803313860261271073400712378273918418,3289468941260414940744419911177137015435838673482193598131294661930470,63888010207283334207685234173616343779638867681013301643381940860743390117274984406704474355098842860100570476031]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 104474313482436273832107079226008848169017379051131374271917376637800575163367615039828511218085477999371782936473199224105977008812670870986530374637508466398041644992616231453599288733583866916222431188135723415726873606959847352433310237655806399388480135072433403729338717433936256083204010700635707832745283938079781664944893638551005937496819366343708616931516524173340725503803270795478450097617254662264184160970631898108904313732123096023346310117337149445915918970941793063426056807045989277568210040950630038346907029985355643720041865618657459184670003799113950645489544204169448253588977938369217697544617468348844935367751915683106248705793179094515468615217773315892635829359194755242198623819300395083747681399175879395958235657798444222476829872232868891411375019630999981616388203403905060323685175538766812650703745153960633652073340609692143251444671792766300818727445597221608114179253871316734848277025170067639189013128636032197144798280999767579606016792079360520297684335048787781460524263055887337251413608136960773111648357241398024474268394769150266806611879506711831828726039943735674600707540902456550063982018427311190252309200538951622767412460943955374746955782504750573761481953376878695872051287849059952354488580053681719983669376735816718933663066464262017196492645653350021629417127569148985963335807006650145156473868331248389083269951321112119056781251716532540067876186984407218675730762384423571787525548470313209499756534041526480917121408962426272717140733231546733939369961919849579521165482516289077645239903147838550702051761824194532282773615873547454587107640310747747204551137585895854452952908721594534753271978595356270157041079327686218285444840525668562732507959506309681378669016941646039747000799201194656770469365756673148170940037021974538952752065705666607882899504381705998880072884407699186263294770675783207630787702895166611718179774013051559189105068203891370113496873557124332753764394189215314018190776694761308547697838893031669853183331893910983075526674033149012532288348491753211553041126607930448735745329514852237406290571187954726697644695733537991782050390778570853831168365916715604877234712406225394031470583826508872205942677243023041915360497568809145604936233702510134443299519961705134880896887367544256824858474165531419996427335539608541895330345620807742031312259547126327457633263614647342205699913079404102274986743997081621355402946498348610982227013354552988052659658746126567877170784603264232766423040845244086068402627105480889186481697142082257168814797417906321155755014795239714666439958815547428583561826794661592087512607522167066643848245967706454743480335907888224570461517704389414447220203510271447328268465491898783286649426947920827261493832980744339718967880893633508391169515999916595256049556082983862814033902499959880985391879307229593299462781236709244176127178827604517810726338864858904846281695287152267843482646800812833352522148114050369114357148903790539796977832262414197615355594463272779390913854527457855017353003357098476636649661763584795009839285133553728308353989367333830846795276694264840046467919335267826974977226358002692867539231429877967271602145555068363580014794562704040915258682435650726011299057800936670964281999980792484638381281027245514109354899251878985671998668178490703892542556081127304604376632525334920497398)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [5983143979935043517118836744924552456367532999759504764486,2535598631334360073257547165448,696962762638935159077170974856112061312795,49013915483627876492199398989326788614654932378012901680771007,2831047837484235374932551917600408456988212434680353548418833050660832,65654317391296636764905682443516700017872730198963681944507856545101082162407747388338151,7376457714106957089084926525763213552598239698837015345373221739740480229627015259393239780847615]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 431034035775299265932792525672020716515779038653092487991295096397812908835064926716899131639597225739090457997313095659064227842578950387728795445476133029948274885942928974566546661396105942663854196649556840410975264103983041162049626606685702595939318643202765537649604973173921496315796010830709335826966394693096782727477217268444180555959811269522574114819627815414311119689742426855998433265504939667299980933017097639685550242363131211139174754625560937525549841574481340838176588027602650202609543310209102611679814598487432627480490639149227998018183856407637330585318793668106737633248929321358232199759973544520421780996186831605613174332988857405124116788310667307652228156633792238088899760571621399385692048009482625726164785844159337764713742998859870283771309963052941687991005043820100922084202092248239688951739534169378114507330352181862693639579335111419892672419804416169840821689261302069945930572087153145406778919077403468578736118671066744307099304428122517054788776504783402781890062829828917322687182075909987390993575983127603409498119034819161074745659010355271764203139037223479519929704428091233750384353631880049071716928416627875059212592393297093220280059449060163609347395263608745519165299100797871889562732363531424352176102956036654628399898525095394869023802145142386639037788405731269077740456467560265442023126001346099421672703137004367550725997239892495386235272456969037178098414151159050555840373860424716759266536797027156403593809563429241082812183181788121005351941816397006693423994370934931191610677072388775844845874289024669789712386873147146039203042520660703267149021308209374944854714958918042867846017894153923321750621060797550772461043607964132439660144745207605734912724531200226432074311332514360783714847608206112526272321357400514633632048042299898344087932987065447611170222790570704801927042001466804928254338098544217397642406312258581210427175009474947644849776182419080008033048327230737208544336521862107970576246521964268219106554321370209562761744081626541956532936108699744244293877512596607099642160791360451277595944594261107560651099540368004998047990625370539571913323603896070636879284266934717369803979678129058208748765129241899594716971332477913894462841917217634322285132424299761257334768049139957103512414457245358921246962530059289858868278620513489615557115152561459786151966501723991142429119921929869402742648720993300264328184911662763889282193245092225288828973564864712484602544563916498983863935926999605308923280711526000525531487976736559194374835583743774147043645566074548815120438065307037873640672229592135920507073842950163244755994055833806270163829535518636008114320770053138083623627828407321895714630139701159445039286420744857922527697267079392184338527771303402406781)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [34349169264332773665410851480631558557688364429381,115805893997278674004951450914491359752091636249121535957927062569905547276365,113090691810923703699773924749757185568879066555300233305698502431082486591569,25110785656014541305181736478965976642423147127023913954078879,2416724943979443842336330510538,170161468306621801532326334147916165548,49013989064367021653868422602540770354940916659542957379187173,2179001769923538232430102606311,6130514991159267409703244723769093186046944804993554510327,25512520167079288874067227002051267293053697875469612162904575]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 61559136538421791311560282881136016161300700758243995356891616298170322236482102867308855844773785304760672146534187835936417984125728623028612975440956669430622561903897779798735748385437953500065257179397852183185335464757722970606429140083809307598674902881275515328203581927748762479140519629034150545020394053250152622261060401293320014641890035900091787944218992445218081405087841933047745742669370620480306631047960267119421472466163265804845509340533660769228515517110894077233286826751843133103970070642474513506628775485260395186268188800736614452192305460521821028438780973157422487657640498196736861393901996231160118893927442782499950716703800108686782374981735044503468881767073198106183707518242604856623564411235962894337514805530417818355434998035475013704707895654153534274912370569498804245847277872537210143351666522035910257594962439039719358493775681163828241862270173588209519916050695680278322632153680505942533919882141764928140849553409617178741097493109328923364346709127771636310830489148123389221510096978908717962072177038994455647611690402829000942090269118677551862292467363494269789115328573498928454586635306629206445794452521499117507414989687761590275851006722867058137535552024783515028396541648146135982320521244931850481605464086578305984997374400414336656976510069539682148615756871278989193137350553415007363913928009798839136112416914155026162575418148611341126616128067549727664751865601262571957085826583140513913967146909858525961773764514765841093081177584576678235024058012360068075375366275841084591268682162503604028062210299398501200663614695918112781230737300492636648429809053393397988177705679926997004071568883105527943606996350549502043575192236706070129723295076126808517335992754942545640120964026211589733303681787353334791980733824914150106540143399166640942456263786273218499928927084800656528315831358094846292876940296080942312716022038689917461628536433887090599288722421975704813719452151641040104319950720193200212725438000690394736036650304433466018030501768371137432835121256049910839433416203644139214260933011070769633638478822023705546084337046389704411931788905049831414019933330974032341720356724004586672363494113935404433287816822028717096045773080859428170898284184441769759721903463507145875079979757672916333262511142661036350448122076836691380198823340795781356104218315276916307998296166635123637137210781807183837071675093208912259137307882456110299504613812772034127159176868355029161628431738240529292239559394793211641713249155249365895013779985434196060666883034151911356177651809453743433438280353767873413097739940125059490722259364186379173221493974046474460948932762890008395205783014038104214102393437189646458991722426476380411386471056469145159945682125939873007079929402654619140975192314767491227757731626064101413129488544213)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2378714467818249838578786135310978013725349167775902495240,27155769131878906229442,1393960087801413921185279660305341567792008,25111349614373579952281612350671967956202718823020877519680400,25513206725081596792275771541519430631567959070596350416679896,152332475609761617923699677,3060342537476386415040594244576,25110712075273568642034287996365343377685963351092048188044281,25316589846709061715613021299533643421488326081279188715248429845407656706967190270975]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 5273954134040157987871951818480220484970344581848758970960496781325812584469911381154089529363496504838389453638546116408147852390574773151651192162005415927043756587676348036720486245186800515545824938082079549082229008281616138700453676415502627457803571804330805133515950029124292794093761172419034787535729837291621369703314920029331127460276489434290914584246740377708732396774008206016990038715312338860153285864762565981023172435737894333387550260344346096665456086507989556266939387347493517765923556560978452541234512684637924879705113424080895385661340121008916020754615331021695834634555308008886056887937175531506691640724912738367940881293095062616239994816643225762714209459787850634758895481189303866336646217884465916629804128459081338608795661127574065663391325161674942234120396934725626082981029583236372120839953767276994574100468974767467083574169456301734330071708890636062792513083909067471981040694590279701130974684815110720087252435721569993486875145503404473418734167645516523940365670601445774416379569880147984046878867511216477665818248918634612331195233063123872448613933280452101932809250974707952314222072962674417465648517571230828622117935172071918755514658119262944055304149675764649554311920432022122516108254552686917580916819514073518609225011593979811955448247050900339932721960531094934702989455284288063270262581003858396089033096941959376853805834296391408825711946966140472816659554226707104328175010248831946949826464428195247532062351483361841564189657436059799946292140327561957643530587846679924416525090492006866133018324084651599329170148472028863788717707573652857825027025214394742039151066844687213747255679986742921776505483818101286646579742241007336517417898234775437885525743740138676950611582422284023147818397384109742375081761405540509488546654584565282577768254727908454136142820132887196818966438324011177086441595669154509491592433132006136614595291895377124516621356578991514164106600421339438539300552804333964762328464726696496234471221772539648163857480539790239825611991129625297065475074436683546154696286235677315185951601100680123091876058825881746476916265042099181335237340690577613205042882634549719331917251172760121266265135462574553936452411465225188179212692944350604348640245452771938985625398135396311985007798269665173780486777062521809840754185518750802714633259896462552056926519988554310278147574583311949854507604177116536007872634622317458978604228570929866949874891665251730942988654048889276068326000571994974418107367902905032847204633442745859948452875380598054695511940190051236575596958116859502880121714891024171621093211962313628859172732923299703434786478279344451490945508383166462999082334409263446487104932134562883270504138014705429481425813096413)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [13805123956315790727538206571371527898944537504609794109114102615304729608,2178967915869959563756218250313,281388394390330406631549173698160749066050146951918711,374178768325948246609251833286496667187688890297382255,4745314295639631980349436253629191344552199076195375366002407880422787,421286934009735286693325977615675507830977373639712148933446890885,210648689786492726068219012483824077932528001188203369649489999291,24406287237990335482782558480775378569604725128875460144514689288810689982,3464563796824714495067396148793723196438822863504579386751407137912308,15543085436461108874058692237097197123829143920964126846158438325350746105204213183999]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 836549378738288721408627577664011005323275909967097159602827150956777473425701309863658176842648121401281038359990920346552784331504570019887056140956567251021213112977759444741900636600865506322140883810030421653113066141033240633022750696095976326398318824476992048547641828377817755734210739866501633578814288209618147925370210228877463468755185495413015943450378024329241372229923637179158893661087616526510230226419683270654222960884440539974972356780817022613568519808594033588927255075743412398164399545705320906197816389647636668282122487102467125635847194623583521919366671264783555264861949610658222325215134508893755234663199525584096119022762482993142889765129245116486535306541453729036438127834636002953015787400786030477111194806415093904351547183883086299142178320600389827726734652337547338245187712057382521780121848079849192942729444098456092187139726795868796448976362678444750355625940131915513177350086736237264848386301083921538398876247478137938048429102071477798651745242481008313594693581655077572254631471963645293198119869715579835607220037415189587658639346919833162594411370618993395818034695894859324213513411035384913261799384145137117401148466164020989295887747406950413294921885339697482185305556448187572306842587814204428915264892925886597137406966155344358495423589047641007323549683277475569570349361535432004519726007947455819780447620472053112454793125513695166361769524860030537576689697476363535675655357263053359618829259237940576160493243390308086346960406144467008838464456721823928684897616803902785039647928086214929954498688121806721247052497066691003257446337942969552440884739108982766331357465369380221134981281299004263311552748035192895401522462929658881728179487269463342848560615666011924206016498408802756957336146174605047228726694454736846056325083467688110242922024891698142927725966203538049759997146736832511910796657476776188565581288900884909583523047116594877988074444055748697751096720673954350235472812338539827841624757560772205883169935584310895427297896515638893401616750031535558698638711454088218902995362461824836245764433218607847277000570128592245620166266646465460255915446509962120292817915889918968116391401235656991913604378716029053209117601271864218731986093708625937067869348396777775591142242962856727447511994186229358372503335215515185752934965147467462459044279913928482735458568409321244221042324070043816932531629842527126298529749617355876866184101772898764110739556355260191574504478961989404949596419036135816372685367491952882142901732667098390523842374885968613642049086003308775126484734465012652856882841255464861249885957090543432577153451854532608333912555905402256284024561884252290486879191903111645205650906121443060020601122161255530450817556330824185668623133374639039830960339448632701)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [34349169237099549108516111128214155770159295526573,5394947051403509712086109099634231208705477470623302317745,374179864764430244344038309818219919600974947273570209,2911986912434992051784551015640137211629568131915217806181047273158574,279811905220483191107787495941193791411,562786665028710890801260504190203982831108161346385583795807090618,562786665028710890801260504190203982831108161346385588193853601726,13784300659857159169203062243817220669290382972081095188157437065102503633718730023599715565860863]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 6359547534890657725410373728542749570218308329703337542190015687058052429569345263122655561966091430262401106262427163275982267336253183132429357434426686635492669175974291895844050038093293957610090107341465331691182377117010484116058926283724894302724933942337412090346792609959622992509663954110440358700030294761290790128656922927509099857393947241781394565365870436065533023141691476078121734927862974216763586165662582251599484473784969015046165467314590437987235293225530590442641424420931338302503513519833132528693428014306210588416850115113379129511795785833185368051992920817073153779120862413953136502993447497438964349630369512187945358988924554694412316923327915462120289406685577741446633455283071705191288719532105514013710061102087225187301426823528281536700683311288972100709489094032561723759853782991424639047646899769971958245512127499780383641291139513933556895889486930780055234161336884878888192717650460286880937517168461099943181116744550723774234757519565186625408559849450545833155012881846325234920813369276086680792966767021371478455486147775895228291834238025268490432152441671685687530404129210488611554163846997177626841128585969950428276393210812241529249928425016158488051638019356993973142259441797479262476609570913311080311498604112596839656460596063584805217115079317043745494995974555207613489467704681597568471329614860817541776163481984460871672594736080951854312917637606255204451218802439986318641729419720913397719657949981377642622159605857593029944752030310749733657384212676843912843570463516805280053763756820059791623501743028143145978013472425383852005979596227510129359947100615450202551931007881607344559058858635652863673603730272404562639232798712782257260086199275201633668848311487722652919811197869020268859212308042600429799868305328198132117508248547501426671775086863572691510007936003675277494436051003572734858193996702947888973606999854595111444418588650609830614870232394448467648541423312236583373883629726397505787856457151409291665656581199048699369744152707624731206535114879965620761850434878826384368792581373963336874841284505846713952551044812763718619185557080955157556825618388874071305673953540246727766425940631327996939455174336282538865088935241242688304747878062966277988782989241339987389721375224529185715417496849535675483846301323983560667284198597423414670221466630503917306778079634066382400805719347360611074303388203695488070720304669135079878831181548241190467978200362687033413218237357326886994898489109445810255172844034234040565405146895119890352298571652504067916602245083848756504747256985711113840535644142979865015783235068692774400914499108245006645880616973161322122162333182934543783477304459600044122301534970154923077254482424073696733668308014976204960)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [362206147002180037475618839489626409165205190872299734,45676119180413604322418436680480550193807799515585,948656554106186234530813232577065739653802927382901347590047575936786799274392004,166173297293792934250501606971559344583,2057927404781438768797363421894012389771586135696924018215647015142616097615923453336888250601261303741173191321281788415]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 40470504793058193791147991997959710774307527475698236886293423433245721842467938365826659044032813919121841206452224582413778958221531093351382397294793487559546570325798024736410008579675848941505224614801909990868450535087720504712092720527484568820853643933729229419801326049373890702647845107104832874912619350963872290438102389684523641376689051162400305230924155022936605229778329033506237603032587863781812769417802215609954651217002617461036039443075742277086577146238951729329364421119563021457450543766457050033991926604719320020170029118725415207962851632685712039210079019886384185932223666901595831827972885373082516123093916723209361712926900507469349307243192793946014016741976258830740815267486402709160542365113882555963879155069563262086123205233864248297727011137079335564977325762689161353756237148448157493695975144701430318355884467176120715163627812436652211931347746332486679901742337398013913916088693448303643948088421839310296925556898169094339482148871830377109286972791569382245508054835283050204715668257115850874768842629275066252251837960272984166671598230825818598430124359319569350410865972701850532142952982835034203330835460327857181666711302074997968093825251998920678321555078136343469745130743600489196051194452588069536340221893456106682358225037070952036466031593153581220704137881609012867735773714493847811716717299283737748269560409680304587679677406618240681319138615420428685026513442370955132846483288102283268459409331870133915481090645925471553724343485581085326952538796690944852047122180489381933426564428833048408347370594381280245234745294820448295364164448204504478483533695190618802839750850142889319568357118826649996039740037456420214977074688035435464950924380603085726475885248151988150990119142590050511086349609405157174278652855857296521800038907841504811886842457212611529992628926242813796060972093517422598443899654940300796388389782234983489528070176934529550595490705009968057995620535116753875898948388955951445137973710939165447187831146620070734776979844126927875470356312550079151114829515566939344451419470384201685595924853399557302252255904335349645091466650649428035777618610184321488392512402367772278486870759597687752366934494655067868307601844696402874515194910575482171734292427172374714134170631888095943080932059660563324039116839585759973458122212722194763434078017695007209089249778470822064289738721649689572201779298598832181921311116339632218077773104484032043328057992339594930413942769293123597557553464943665756443431806019262049423817749178885572154428187560275209534739180082915444631519962381945748115513399673456394602632529580911020413323550052485461480898621035206516171481855320436329727936807940322289549842718095285382749302942921858830564305163111496292221)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [7910348536274818296265930966437120435517431170248588769170462537820272164444461346293583213394491,7771513075003341715946689796260943392221762393080077426203694574183553989055504087632,1110787995878109743920830162261934053554904,9635065410110130610344713068551730943549536997,8544950486745013246904519429700710573165799190726177213178926306074527540207823874989459943619319,421299389201806003944487975604000249121587078439358807898888043269,93547256348826185686661161265708273141832624143189,3776428225685109826795694488955961112663026387816770862033,3114390152031045839984888573227027545339731087033454722005,530878566675068129445586927117801565011291606790161285344390872227729409353235267118080365072890443496425,47610885555201439841828586127265995789584955567070095751281650,5983425371983901651820005700552225578344287424642089253887]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1100976395785826127389560155975089349631665685538718016557258994679023979897293640056984763054032385333100399744501726960204598627958352644001663842713029963577055223165183350710745670119397899791406628410103868086403016078636041043659338340739160871342770835016409065715823892037816807963891429196544429935855132751835867048271292821185147129678365054915664774557873270544228725303857115005672861743908709120281306746358397400063222814695062712767831994223513717517812058311524547470856063573710420257704391361083752204143489874413432669415697467033162338626320480277049753074262673791061485140247585898439681777661024908154999781982986370568268624180274030557247941677486012181872602616755515260083429107432958909628299968236813725877304438194689803246389598732443543659008429363452960954497846609134519391351293330088135342745276465840724438138986218004212731968020527052493934939324196761515326705801574315401214196272267464335341163062412372801074602369225944471392250040269488353200705593740359730745815137640994667699312810592023591553602506845401630800407474248563701612362966651420847365071375067041682692739894009998322125219452025794637181634759898620279373621349771628435681542214662952515892210214484722609747478489483166774439547994608884586844463865757887813670985450846764934717288116729010768983615061259093018836156007796596702626259570801046817349538201536324130900441641511482117033458258660611746819495754216755145343502996494393864029626562327879397879109045139242082706781387960924675478740954326224979709818324065737430908833888414119008104128659630281516466620941096166680767285815936304287806650558401166927008588531714675135313145834193686083111666347803450597735314715757358075797808813465179573491412843400733593405695163491004745066667926554204518290433242639082545163484379878589073989247190733020836447289091454923000456830905655024127371522680201520029000105614914764405838938647596850792559854996987949437095465921110590618085765616714670884810417222095323287148276436309027743940264388368739046608235834957172082462889010176564746839927824753935031995560410582893359862593537369192262229820105555323161966359138364448541278876253990009575798746000352349286222647313071094489219576717180881381630538279409668261751880904075453942270094948470104447697976285817714254239462516373595709964799121665204279591344184925392210800552497166135686946606013093469090809052464518660781050892320537538157599810516947080767344455157025121431609977289631691887608694728602500633023821117019607918222064451823757055089262104373498470393898479584183764649788188105488173595982971216676806461917941951099907167917546621192695367738568306236179520597329996225608664544150904067290506422493917855505022433311498426564864058445114448036488)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [4193013822888128553285658096705829559907548556]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 397 s54 31744 (Replay.Compact.unpack 397 31744 312333742851562665716459906212480114664125233244927433031715939911409552589681321036900584023361440431701712567216211132838898893919265333646742982891965393235275850352188543971522030951453024821049924765928993651932162873027163135379374579919810668315239717414315207193548843174589380911355998654901391926876357385815420852348972844282345183668389496787262973782067100626419553814208195754218120203296803912170258887565123913328974829339846310719219691960986322688691117015601867479988858792252095876276388617326881936826601601643168225595920595380927268880332708485114883598092962252554646783819771723870778005681226758741767843080424881670541455210592538815732362517524738352644572636247730057430580211829271428304226656675411270125433676814090186609623489701247427639295237013773064767267167305420273530424578199596216281956312868952257044128617023588469727188620988017287835830487540945596785188403770946291678740886344011992441587232026245045071130194395509675012556519273957905845387235142984060722240568854119780110240391122735915076876709096109102898070004940072693551997703952618176630239888516928502899316244585473348019949363931480386719797577156011477816840182990572605107676322200391464309933877761999524257242372733012378917623796378839965601621766307774869069708173752473449959357194444202699776815880593459071888862541280686480893373048032677251783531820991348793102415330474540038683658505902708524818679271674464123667421984299565776699859220638353426408486887828712990997166378210232108881933146276108175431416046672729235653563896139157603759810447258543301351854332861826373950356253429296516620944620782126660907093767270243093451890528984499768702414294462951109795612225293795688325428300169828134036331455406611043388599112165245435491572038545347045851210090069700968968276628251794934839232877804057131795556563839474308495419432067154792423047789962951543819476215779805126092670861375572095787181942545754557267815515612959640221200772560507411571874953379904949803636039267303425173405644809553869241582476715140399746326106038500357202602143983162101199193481026739698602261517910152420725558227323433057)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19962387605610008853367488528 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32140
  rw [show get s55 32140 = 19962387605610008853367488528 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have bit8 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 43 = true := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (19962387605610008853367488528 : Nat).testBit i → i=4 ∨ i=18 ∨ i=26 ∨ i=28 ∨ i=30 ∨ i=41 ∨ i=46 ∨ i=63 ∨ i=79 ∨ i=87 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19962387605610008853367488528 : Nat) < 2^k := lt_of_lt_of_le (show (19962387605610008853367488528 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19962387605610008853367488528 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=26 ∨ i.val=28 ∨ i.val=30 ∨ i.val=41 ∨ i.val=46 ∨ i.val=63 ∨ i.val=79 ∨ i.val=87 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
