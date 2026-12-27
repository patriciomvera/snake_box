import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,464035519238164,14765297685,46981746710,49129230359,62014132248,49129426969,62014591002,278079800105610851337310235,90169885888540,230908448903197,107763145674782,230908447985695,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,402469310664758,420062570450999,55572860984,58794086457,58794151994,63089119291,63089512508,282920816622902522117689405,178141555494974,169343313154111,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,208928955142217,244117085327434,459651433074763,490438295785548,525622667874381,459651431239758,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,525622128906324,490441517404245,486042933760086,552014168559703,486042931925080,490440978436185,512434434576474,525629111111771,543221297156188,512434433658973,525628574109790,525628573192287,525630184984672,521231601340513,521231599505506,525629647851619,525629646016612,516831405510757,33021399143,31409672296,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,26577834096,26576785521,22281818226,3664450022650534889795930886259,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,56645750914,302267762492004626020765827,266113224183940,266113223659653,266113222611078,257312835670151,257312834621576,257308539654281,556419732115594,556418657849483,556418657325196,556418656276621,538822176313486,538822175264911,538817880297616,279308438048913,266113760596114,279307900129427,560817778692244,560817241297045,560817240772758,560817239724183,543220759761048,543216463745177,279308972953754,270508584964251,560818852565148,556420268658845,556420268134558,556420267085983,560818315169952,560818314645665,560818313597090,3723878398533908750322635640996,295011697808224143180173485,398064284766387,398065358508217,19797929666750622442888318721102013,25962752079892577304330685226324159,305892473645230301950415042,468440545136840,30506893365331175986269552153202892,25962752079897299832967334202347725,454574999821002989960433871,468433028944085,3723878398533656513549465063639,36011917996005155180763,345287726633185,111413072098,113023029475,86176993509,696956778759917285346620280948422588240103,113558720744,99063206121,468434102685935,111412809968,101212262642,3733781917667420008022474756339,696978715322273238487904338121409338806517,32470161148251430588663,295005647095979992025796856,3525793483219698919142050631929,1938453072505124126963317885607733932200186,250568889313218673551303019961871634686,3723878398533872666546276143359,3723878398533872686337485443328,3723947308338698502104853221633,101210689794,16771336546733791791863159814881778714424381707,2828570663971066124,101211738382,3733781915305948501027127824655,3477198968457203984,110875087127,32470107067667943395609,3909597323735077146,249912470448704741061580556596462391585,111412285739,1911606726309908463647973577005,3723878398533818623346989601070,2228558062140731386156382589232,309521907741522755330183473,309521907741311623594217779,2972668251002507573,2468265072334999864,3855294611787321657,3098725050708693310,114097164607,2828570663970148672,20527977483187829758926809174151490,25963990111823803076141878122156362,379621450422038109478523215,3369037809532735824,757359659332627147585088861204090417555875201383469475,2416686261009979831326678323622,20528274656503745408824135058690477,2416686261009979831332317598126,2179001770663443881926211047856,295012731510465797989470641,2179001770368223919152820294068,3410844678953214617664881234545491364733341372768442570397679335772642,3410844678550891532517217721436780120599307516070178403165014193607154,620404235262535158089569053137761277751508162592587625055993106943]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2046754713575535863837511516067363781746425280855189983655473882900431083306540028441709767910889873843538722330703833614819054901954581598189835571256059961404817702544872647463229475105656742741256628807781240911244992501495475163327792089321126802056563220336826428177996496407008728142609995232378263823597952278956837284920461514098074299555610572316138706221564302161226735045037572382200075474548754626389990768449267921205602313749653190237450341849374419238441631282011964018859131531703742732462610146873016394954662572416222958193753868895232648514680688520490869606007567648938515362752549124614676444671232662487053016073544736684103260540689151674007082584545806232386348722821503576104097076959305707580403850273319343791689774570717294928912513496994095131036452393316057572021549223142661660921671302793461098693816030984542923463381063043639232266570404648908578484085252702509794603868800226943524170189621404385395410827399804344698734152933415710640041518651779397523619737774567510750424350069730344536618708097216346345957323879748280381116373106621204378530710020057885989609461009504437483533938447003806990586374929267423576910899495182426176935539463195910015764533026876933961913134591142201746877801679365010193195186779838096484432584625619361341314042520602869799454511172768973876415007416160567639633907260491261850133171534356293765567472452463608556083123281378293580790749839182829724686814530664705522303934754181179399377521144338447257960400097877509112706470325195082305390041452853959583379984163003680031452462535288972222285393039509522380065943940561118591507768163079162259562002825102111541685169405212790324470766858044468314720568294763906221975759906451535099417327810792116358699798580400395147151175095412563155122185678714355718641776435096864338060466801016561463878348054012733947238509720961074584469224885889271160743885957965766046369419819516374965033567550817501844520878183673965506428875843403154154332098506992949036290784555983974925066063837610966789041223743510425137685707651790201900080396753510665508974859203124759522096710022010482090081968978809626114833256613897946321136416146282321361667082402676711290775224947477924087524610768869415590180857375010979938862707846186964558158438245374214981805263589545343733930405159118270186399011835457970593981526402527854362515655165649121971891449765931254055550110875764513322292641355129650709087134223658579749944003085067075191720862774701227896448259963535383982127324090820581849467421484543760455687587031418511953738422631139757691709791065773669479570065606985417560738332813590012492757300953501471450590658844433290351880618506209625170905280198176275957805705154600347024506060400832901852040829694975200970343612952258584011698765100233047385988935424812405990367995036601077650780674655109434577123438400702876111899258531816978078855462207966802454306593637820039054436197518234954227143563004504472248231430385360554819885038164469128009188439677170445656744835298096104133462259063051344836385029234052187407116565932170641068439013637943076884117412319533081861012303199264464709884275889016080853933163373461033148423697664676954796352321950116682057454842933178275357013957477248424210572843940471770742000899772871322075575105953500239208239545988801153368637900184462808204411090375311896968049062778310839129430343970173155163083069825633241146587002411138937415538249991784590755300621651068024813368237265231571196731284888682603348025119037695745795102247796385856927274376475825425939382149631525596096405417666045286041734321305348830756886547041433430429442803350482094829258592880354022814491226836542947330)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [20528215269236653302680787537269363,4107722697297138293,25962752096817538851023880478265974,295005647204097169408266871,249912470448734965240178669050699420337,567352831906485,39195906745,29517817253581004346042,29517817271173190390459,29517817271175069602492,324003336069786156507730621,30107896891158669955774,30108185121534821667519,30108185147923100734144,3711348761659151042,3711348765417247428,336094070185633119124132549,26861305980577678693062,31584104822205691007687,27451601799733551108808,32173968282603196322505,32174472690159777059530,32174472690159508329163,33650104160455031427788,33649960036470056161997,33650104151658132017870,4143711926126645968,43978947499132458472146,3351060798986621652,4215751927441756886,4215778316257694424,120960507810521,129756600832730,402469848453851,411265941476060,398071264023261,411266478346974,402469310534367,411265403556576,391706724319651455163306721,33650680691584670012130,31289353326164871090915,33650536567599693697764,33650680691583862575845,4143764709665116903,4143782303461774057,4215848693592888043,191337842971372,472847183614701,481643276636910,468448598135535,481643813507824,472846644646641,481642737668850,508035851195123,516831944217332,516832481088245,4215875087778288375,20771713134087215073809799312282362,2047375332365407694500056957029581749097212,295012731618618168333964029,2476177509891185314930331718404,2535609505025602480425011155718,111411237639,609134273762058,101557443197612856434627339,25962752021863400093065536457970444,19798018802064361204413032713818895,37635699906033354150673,2416692306082340262381890442002,3050424501049752422387882791699,3169357424292756897252252848916,393640733709078,2416744296976998177242364416793,30506893365320402961618717065876250,3981650504696468251,295005647258146966304592668,2476113429001218344078231376670,251482546378110312668205855,113023685408,468448596136737,2416716486811801317281138250532,2416686261453242209024809800485,2846466286233031462,309522645467146318597034794,23762234893601007637294,1388496958548881500465190639003944322732850,101553901350693110162789171,3723878398533872666537954480948,3405101791461774133,4233764126655845179,4630230433353634620,141578684515252014187319259965611119423,297428516934245611226207040,295010370129103360006689625,9813487694620111212987514078930773672830243693,20771713134087215127826616226354030,309521907705489559727772527,101210493809,110874170226,2535609509748563508814213518200,696979375635865440794415236090391373353849,2337513710559841927693408277395,114634298260,309522350427347328759075740,20284846161032871924516318848422818,115168023472,101209379761,114632463285,4228957926297193634582754235318,309517775202462680950510519,2178983636923723615076924396473,5983584022372655354785360526678087036428298782759136859134,538817878430719]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 179550391703708349945811887732277536488314159707355326669165711032315550689588061466985670938765541661551246820271350849128787867831961829377289075688728398847516506569511104219209355302396645709104179711956582868462041055060344065751090932004430396606500598114689230380950416581117810313795563573876418530840527221765429801883606584088334141305284837936796313971092653691629222421688706650437121235810384481022252484853518270820845668599837039042835388859209952784771872564293507531240578804909574375615350980684615667330967743207415716703415132829472098423479617150044754835867186599360259145383570858629861714610978422295015105036283389557817481061527986870236813712180076542227105020637624959921456187411921649524752151674859126283355435773882539239101654947384694195850335320136878193225996752994830269703970328579983581767996493045099415312390355845994530519878804803515845654471078105504676658083053648081199083132503241886173473713539019829546618144955392226116004241737568918985678100792159180651429611325284312839639250964969370440983759970733507961034447863590246820173916857502910181139987648414016408091969973013921136870601712653425504714716935275965023754403268156672544482618223554732151202661034195402382444954922563661847767964082613849906766119998947959058184186572693453644318738377041934731764115469898861728780308501581154170256469847615318970338623209099837537525920099052689168596243994376072471158355650300056150230092958427951093354182362157710438578696949858044271279608404042498434754577753875724841894030752586985459336207939015904664763073644322758321666847004811621384447349083628809328735701458618430089923903058851680133798615926853465369556849478729918826848143140744138552526343324686778158172704363952508504135149616917684033435978114149389166267626105010439031784435917890551247233664023354057163459387950398780999885873189053888073852951548627056837231480244117801564385499249925364950748882746659250131103935852283502146521703165121042468302653872795206056978463779897919713033174964061374067800035336213396241207847132526921128902507932356688266442859780417929302616063384861024283726003747596327093792113195374428148659491980384614176276967334298782847788273308820206904280428535467125419285036627610693747375276681699586752112465224389057959848535467895588541772433062273045137531517134120456121668421666942712781067438935908016543331256627348610230703387371330894180954552591236941110134482426271835503868862743761244119825830549427148529944983473800107255061863681112154566260338103933944834299239711870034997165662148498684509688575950474336780934956652706280741866444591760971259144105497084819043500252298952024668351144497758394213901593261881979268723390829055529295698572071713868337257420523898009310856784167152060856675449842372295925083906430824915622814301462673199403732460976909456865057682222122054081416249345015375728202769821367088977453847681744986570694942167202669641950622570242439386874839600716361964100348294121320602749153050647947123794594423359546547177976854634257640046086729360071984385967789470813274955199328288022867908855130115818058651128402147467798678411608500938106449759949835578929856739071289340192105642989732997)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [37783526058004213339145,114095854602,85080409416844732296273599627350250510,115169596438,169494257635361510844028435956245074969,3535711512562530955135843832871,20771693319789193640304440762831919,25962752021863400147132920974054453,2535609512109782783455913776182,261155133526665655663465527,95841588281,2535592583753909079911220319290,113021457467,309522350427347328489657404,2047375331797450693488095628601432407675966,2416724951801295813707712205889,111949288514,696978713942792046971073328147257774085247,2900663432448316710,37339615071783410505002,17282168011522036652636458841871665,30992789678531565876407676505527602,298635670749404501880968499,17525992690126003298043480203367735,302259202013680962824377656,2139414292858685480646556489033,5983515176145553587961698303743831407216922363413180421459,1911588588438081488895001269589,5983545108794543243370106984864851152330869188456476382555,2139403405146746744934171710813,233350873179539882181104991,27585552831790244359244673040815462,295011697808224134318658919,110876398952,82955900265,1911591006289756746950906418538,113022506347,91545834860,309522645737434884141356397,3909566521305732462,3441099793833661807,86177125744,3333000191993845108,4558164037853517173,2535607095586705378292838962550,20528274693979708235415442967008632,86177912185,115169990010,91546621307,111948764542,101211346303,309521021829358088429114752,2900667845796959617,111946929539,279293744178296237845058949,2505885650621626557101383456135,111947715976,115708040585,116243076490,3441099793833465228,543216461878669,268413411801764561581708686,268413411711560621195203983,305890702523649436389348752,315973437284818377859200063130678216446097655083647828496986576296,538817878431145,261158970233207417037526444,538809288496557,222469064901398922994292143,3367343204000553657863777162673,2179007815440115920856705537459,4053725690921358772,101210297781,2139419128709628192471013135800,658863766751302283940482779332308317640123,30506001937269466253670415752500668,2828601454055200189,2079929089491877701312470160832,26043881727981985266321210938627529,278081423725371495029708236,3060342529211794655077980968397,393664624465358,3367337155829644656380692010447,372358007887384040822150609,411048357058066173695497683,2047372673909416101696358834950747172672982,3477168178373072343,3477168178370844120,4630195248981480924,149553809368458242150920731951897679325,2525703573944166763373861180894,308313424607778891958719968,94767060449,27585225974511820179247453560247778,115170383331,3981650504697386468,3723869932510838033847187838438,84567299559,3060335275214119078536250463720,116241896937,4053699299419362794,305885389230775280165590508,2386991418316611182935186609646,3367337155239348846021986358767,33588541916203553834712629387073011,9655298583894582734454872869574134,30505942512520507894589773817058807,305894982708713084797326840,30505942512520507606339600282031609,4053730104537191930,229723652836768019916854781,388074043542374220093330942,2525703575124884535462131930623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1897254577415795905547711907348654956547956266021801018062454679204883939812254941204851604857398632241222718832254648934825379124738999559551254599081415883557413478937089670339404932310373862933954298179951152688322396789018440510460910774961874349921854038924265666778685569737787483691326493173828237701257001430958478438210813819355823364159317943520012472150211380514786514766060555101745398325391421138791073595115920018310321184278336935646587975581624372526282703056571889132923603957678738792334647147504208645600539463121254736818980728844897187760315041347397301483350105254442066618436698440652948378850576014058322465182273020301262228560539749320285437716678736727771004167783938771912404138915645383304047113109070264004137739560650138058931392933037403491819424774207704679228012518165613836753835095504173039302766819053916957303739749416178739790614462139083333109072135641496880649371087255377260372999740218421085309006754531598185138552192630084320871657424394731721568978772900579438613635554235770751310269630997296415628569774100282968930669935852065409396975639086737186424469006222653903321646118425812742936525748907930802456641689802174467203686404374326347378105256441367884510839115225238687147904863226802275384540932346655119840678986480195943318859177914051720589045046961254787881032728466774462016952225579942137793980323266316528968850976936532534794232387536791626667723497252754975087989450358172742248087655785412408337181556933641363495076542107195660646651606923287797168696435747668878261373476630913341215577757139696821706426851788180127232916363129717621902189191663092740440132426037879478219100167976885441595085051784325612016834030829707897306669225882540036938675921727891143905448208255582914646173171369848668065786983010762369173593459148289203561739056436410673195460460553405547217792445275966222434801278274937486674358219938582379249075174392142623277055186680867659181427815217437222036494854036835260880491643477517795645024661613445596399085078084335921955620294184382387511905394297923374643225405233076769170913821204440599194680110459691600849115405187712910140265906479432988727774367590714186984402191212710436449080820507990809466985805537457780634183794786007115355307826273270761616938555093640806244836261038482108908156644449394541944653103735566855049899878866061997855269057582977033113832783539707059008977885452688706555494618517818081297236179804777744996725147837114044061988430083966159561493339050723726044135846249529058955446943377759508140490901421702088873273795622468715020121109479039021008204591479365542768149836520754065105101475723531580227667737734913423197343079878630520523498152843158229621243075730972259433784363018815166253636177594985355123549923849271436711640647877878266198424865699411025443395933686641571464131810938961038774077040870232390466619265601762569669271615873976042359205346161343597434742781173377786502165842080627983326984772960154632452389064445031056893665406750574166654586064675488339621875735944404402347962782112509933879900776080017960653414115377131134670297333025794447375917405738247730859502067602105011597182723303995435927229609827606913230721017)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [36601799413621196592641,261159709220025824889738754,295009779743183624014009859,309521021829358072054552070,116241765896,37340551996459176793612,233350872098610000376436237,4269795122701571599,308309292032646041167402513,393664624662034,85075865770813903167380887598541706774,696978714916476474264982386933970236347930,268405146561409287078221341,327668424644127,3377255187534002279944459916835,111409927716,91545703973,80425352865410924354663676568450766377,309522350427347328490182186,305885979526554850129712683,24989127021736596126433122361939501,80427462354874916752865515037598029363,309522350427347330101253684,116242683445,2822658046391908618701372397110,162181475298689872972451223760360478278,20528274693979708235415436524557896,1911572871959650584550588716617,3350812277410797130,229719520333741153487623755,308313424553731295431005773,18256308063624137442081596189480536,25962752021863252519082159650936409,115168155226,3496097431305398779741196785244,3733733552221550857218802980445,696978715159736631650144885105955707688542,295010370147111160102131295,25963356247833783017090301526054496,35569466286038946715234,2188929472002876404135522211428,114094937701,3050430546416612128104173409895,4323598591941187177,20771544739177414800245473228101229,2505862676308218940559023150703,25962752096817538851017276697515633,4125695326173927028,3367302095947641991225313728117,1822462948467150080284780566135,2846554257901983352,128285431239443295781565647435931096702,2228553229389580524162193987200,3723878398533872664338930374273,22717170371062338806881139238246018,4017683700299798147,15659783232876965890143153113962121,3260977809439725196,658865094681134689894542967947734140196495,455778612383807453159626384,2139420337929586730020476229265,1911591006289756746950906517138,261158970269176840963724947,2060181287704392399250813884054,25962752021863252519130538699429527,25962752096817538833002884093712024,2535573240645719407059767662233,2822658049934151910196073207450,696959437215928667055878524734971201328795,2228553230421985696149980944032,111947454113,2060143812922481758209747195554,76513318563,85080409288095339661887417726945334948,2505848169197843091267099694758,538817876072103,3405119383649785512,15659604969511309263837104999995051,85080409288097755299539031581388314287,85080409288097756185361073678207030962,1677039787589145502864971329698090472576698,551988664080060,3387186512698874105117072889535,305886717450398385488664257,170161874024146978508079233787874285258,3405132584231769803,34399838300349620723728113476441807,3367340786149004507199608329936,2047364698541441415170712255066095569475281,205376111140952779020607747143664015063,35274390528624593082075,3723878398533872664343494792927,3723869935315049426208776001249,2228553220534314627284531320550,2139414284150435169169881077479,464033369691880,3405119387944752873,32470161110855148246762,3367343204000643734258934486764,3525793482629348993020049102573,253902021312825652406753007,464033369757424,261150115777978264850503410,227301668694507496554764019,305890112173789270858405620,253902021276796855387789045,2178967920740494672309856376566,2268178188764236724556874553085,25962742186043669650287302456284926,2228553227175755047148752344832,308309292032635029942900481,2505885651211994240328923125511,261159413819881673613481737,3098619496518031114,168165922382542031209002784850960848662,2268139497825436973744201439003,213350911158652800849216742856032130852,631625224633317973171051116414000811087654,23041728506157336133355975471404839,3377240671420984715371491235625,29517763210385475901226,4179382293777139200836807956267,696959437215908858806324121021546741765934,4120019211105230444888230467398,4630230441943570247,2525669720921750189614031705928,3733767407458171298338079643465,1377625204962054981138424988636404317820754,3981527350535788371,1203342803891381152320007879662613844203356,268414002115584923433703261,94768240478,5709649634588562268607797672161985380414723939,80757600544266084901756893431337685036722810918763,277818063068330149456789276096889231214,305894244658814945802491760,3733767402735228284338795321202,241813648884704646470440820,276875892503018377040205686,2900654636356605816,696978714916545807370400921198742957758331,3723878398533908695342758238076,308313424697861878548535165,309522645521213707139389311,2535607095586705494855033198470,20690444804067686752259172877506468,27585275527173273435013798521608101,3369037809536079782,2179001774795568617424693630887,9817686608908242480069699531577260,20528274693987530789730627412203440,295011108088938316237150130,309518217924320462598313908,1709682968385013881637836440909524742510519,170161711527160271948743985524848072634,3909592909584799675,37340479921228655138750,4125765703511381951,85080409446555291025315261403993479105,3050430545678742395942117087172,32470161148255189768134,37783490024808610928584,33208156686498232375244,4053593749522487245,212694735088851355949498863666473899987,2535607091159018465829089351639,295011108088938300935804893,25477232093217512236695174521886689,33798488866542830000103,10884026937243248534600095947478644943449495533,2387020436816935488611519829999,291385068013400438760282096,199393368086580535796344335724540631027,308309292032646041163241460,2535573241531163122596215527413,2535609509748473419240485951478,3367337155829698741366789117943,2535609509748473419229479868409,37635573774458804377595,188765467079070609449203194660930492415]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 147447353268227294547802970807875490980996609162203248127143607598211450861524796813227978442938898368751333834456254082249432528286743401292750878822340273084086299382898576006098145360516384293846896748114677369364923040566331890183056345619816283270471655551497987224903422592491452951923463649711372814101978763291255502438365153424530890296508240584533572727187894496183362326820491671492757073285719678295658370236071611462513582424312497389355894857265162436114060166486425490925384430417089555637466922165033026631185520698886500460605715604702022044395554592737524485027247568234781869447626279221161282530264446975607492249869667495532416992842336670180838664972302092677863698862125651427763781529025712587261425235019213674212972554480601088746621246065391519611103115734524761792214805635444132934948303902119061939835776645782394844007958006253058471542335872112105064466064802240222415195849910402202069304972336490014333038573031422528867494954194772182620988500864492627306515473980488215735659348341334010614609245895031602842888454925868610051791569260390982397347619745176997293137369589223093804545585907916485293703474186184883758196561071587484747967568676371448371996796504193478390651707203948156791175678962682440744605420858833378552463690888412452084657141684770077998405287749179500393133310988020528358494309431900305865498495283583657559150356077348223360135996693982475107507588342194397502322721071129886123949376246908748897208946570445659635686240522965086900859600428496621979071282114727376470364863817256141910438682929601639597647376394443206951651853116510160107348934157881031726067674943945063082260081575421091127952887634187291087291384321106263952961569955957004015903969596563160195869239215510028988394085316038663575573923607954634702984180970787496747986671359451053589615220586605556574553767087369178679164597203146401033111750356451808388164471134031960633125442018517684462171182103211753206416031889127778829854323363097683777336737416350067214269343503491607763718775199243824545192572491769729696843057678534105509909307264273871957295393000545433212874846097441250962350244986662678298311044309124371554466194101317193437996692182759808063872405233802813848072057648897354733381053559963246562664361998186489247905364429002141582951457903198694475711431313689824048435148542383000397647640435405833480269659106876887421303954138327177207093325683064305042032808960838415123580264299855746067814232165996751071092465606779525676340112973749560460696057144439456134906814416322423166979548016581162286078033987426897065734353751889285130475753563382120236249153756663883978847058056422530697179416911253319242916149759953583607335362556002489387774702662339082055613077961599351326679734005010568321953029060572307893624408681428836185480183866969657239719891605801601593115996981974870164808037215606575522967808280248521691914623860641843252284767853817982269701794831147906049263496352404738674802578926778330457807146252586544096779561012460130167986604441783678761853879307760694759167520384423077537687816543702548234749453224755498926666212491093943753111201172839780744535490885720291091792512760428325699817463792429578525265240810289401078676381129421309543126548430467144558378540137209994559812480307005768801445192820847562028621858177058234386177913895367528873532572772491160332203812422225693762385816721432937828316728460253642612213014152841347925550331787648342793084680598932263730818028730242716024746)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [93179248923375994982606774208737742295763423631374,3437809561731836837355179819110288319258293279097932458519181069719604,11419310163534727928392218196675337698314852410,162184477164676966329528653120705009724,7700179592930818284975712998420560121403154125110058293311,763347065763900121180263931021168461154772115860035743,169492229374509466514795582789625092267,251480184870609704674924716,37635663831053085710509,20771713134087215055784415351216304,302259497341747723753035953,2476109802223597352983478245554,11374757671803687619100897984428059252314937613,2900667843649476878,37340551996411657492754,11374757678450801153648971943754203868628293995,3050424500902124420003460684140,35274444571820121528685,37340191303813672114545,82955770226,58490900147502390790198005455852804468,37634798873796911339897,93182014858312820085505501261922931932575877077436,3367345621852282965716307155389,3723869934872273547238477404607,696975387951878086046353748768245974440384,1388479008128673354995547464300653812783562,1030859576113053143373237031137512982413782706310677535619164135837613974607249678121969523193,51227354424142515178311473838067174634850651862530762245544447]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 256927928930671226948981180968036551890395181687351003009617556543984597150501227297957625595885804004992451621788852409708270940571273822636532628253777953151094352476421617388717900273249475576346290153647515476680304916318593034156706923059442983894228025286153897254080848271118540144686335064898582367352944945184438072340756715975244185793758050297243659013435278851319200709571543348207642566434073167998717758777438442242707577120537048313446056898971000127691225565539629918008521886378337833384932051099313055080391342338082613490510374015004714637881172651714054012665161628768484365239868519883098273004342387864510370963593002804396530820593171727354774235653838326253664179076809400929483342752554310150765625581869023978708353660930988685435532253108682923875369288956921801782367240266992834065513265424821513937057598324851899550169638766604316028714239645453695504529508958277667371240526815510611837024217233297914881196269961289410497360281078720990075813242932301134698573317018881589454950464741646309047976809439743884283370155064004153975741143157015270878240370885900407971373976110481463489719912171317187411577638890447344287524953356083601919686054125961152873813619971142178813731814290771809826215938964203816668597065764448401842424126908570156102110893870219825109567148412723808547277854150056022270109013574696400109396513041253811756090815596785808334478202339847415974876727608072388474570589602736205841392006197025937765854740300703570506901299894369431439167163734524932680956356471900308323562974688105962514472923394406078144521450243461347331970940661616630697241695125886873592824208043691038592524259688380605505708744280832700420813824410246459686926117168898582838761516497457546889596264492219961660045295274407025502274034249729304229154567123286758762980385815867883480205121358461430906557372712470823502195820965464741502596365846967891267717859439732904189030304666060266846133564377329660051534641973303247979257553872213406272412202628803383640122892146599941056836371062261275112700096839569163323801437475619996437516686422916985743422822448707233011308546492013621980882477443604414377346863056828990030516353617908946097424786830862459329948623321929626176497281882191627775913174041337007547247003385199098764121199049625775678397667721478560999595420100801407884185771302223748802541959608349141834708112264020111493881620890287562602930806698376447957289437052233477041612771955353501566532340949423167518075804348862627077484464456796581830854639372703089008851963909840699091489579619136147982421751120525325897799287809801813943731435058881322038153041452462786754357686328888169527489143022313257801905681179470857357208326253499123969151907772811796808728083418584727697561905603976638357106480147549786054683724671356056)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1388520223608808888814756775638651152177791,8609127665863885164719243376446236039901223557,3367308141019678125708655860358,114096773767,5174360963117194696409208404110017364249680521,2436534410725430145578361461390,1911610344231813123082378910351,92450550317770448442128604820011189468747425127125,11419342835955294181759889818527403534814976736,864220971408103,92450550317743193913143820661681667284934954130238,153466013242434407724474746911874893864217864706884,3729330174547204933,84370377874528668656304212582391276400402824279871123429661511,472846642584392,225993748123297664182642430146966592331,4269801720039971661,15700775518727850061902820836693508930701106002,4558164054496516947,23041728506159402222755218484403028,23041728497696921485452814261459797,3477168185886120790,2476109802223759482598521215831,302259497341730100159814488,68502011986650289497560377673401462662250445606306218737539944,3410823282572517779086989105881762406823430384668066346465530875616129,500954137036009880975372828121846432439178,6204251408000413807707860677526222633900552372845051452383,2773168248785530329362929949664,22717170354137377332263135310552033,22717170354137377278219939782106082,186110175648617515027247286822346824678,30505942512520507894598569910082535,51427535019888490114639738662195161158092149158994281318980606,34388874665320729844735]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 8831316037778178093464021485766722282842751662256519289206359667481263443513139711170200343254233150001097111230999900459770331940750056622813299651783253147951387264402631577801822373718189226714566557813148138908191915666455782793667732518216133045626096987163914362471212629598344963161036143402369826634387027046140012072249705832736479867782206998079860934666159836773920259870023116008134944009385048793594872945767202105061762204428846814409945321052821571815008991988516619415552135971879617766820119992684104681391685930429723784452333442823750102268173683321419970271356406820874504791481387361201473383085744553885249654016717076792197904887988603126270447482636929356919016705124611276676052196113883243543270734035128324804827617031183196178297438428395913341621486288278885025897258790647740515212830660757321155760094531379614348301527071686270991489233276313215735413181667749758531266045293539459122287651928059012811678145424985655216339717271016022683742197742405329819578667601103574679697991834851100409941529040535641658465078338565497726002038383831754247748551042448745224296809937822369722172147822232809234727105476063429056524549438103939206174107345926102342870639911945356142697215312593694428955144320797290747298022081636651543014541865759409056420689265325435195643824915913458051032362602940840745079658516964911456715536935554670640311933051221828619936589340123182270845896348825934519980957125906813684195251443016281123180288043004873174915535867122068944359747929223010484963099812233282258244332895703357497328695652335975804152638799677891467600759019122579770619909477531264579070687828680773498244893776132945945201985307599363062530497021783874882853725137489582322226283680809347439199138350375307586626146534042356985244027272861686579339619932074483129117081408195777806728095271148238472084199759592502756033713243268625026559925428593083765211909472387058304071345373644970035579350050054659619780168146963245523539610809738482957850367863450632304510991615601076311230665272884891225484876150929656181736510162093000994508817862248308923949810968568883825175365341340068338485387447280244616703631332201493246745929195929371615519097325654227622760741464104221146500588940405639593727881080345685482424142219446969950473556242738209969643469154855911150907474469992529401450731593113488497088524198266634216739083218404856284786438593205057935188094909850627369895803067091266103144949248377632030572020632391523363203888890077980826309307402082792455395902780985494791976767291961964040293592908928046273549683418082980470880996417713905160753110374346609852625585593012268186742728124888894206811364489091367823550688819255931199930009948946616696321055682248088269310508189870356615884767381741174709504928960534604294887486287961313444167930375691362526073220240564)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [186110175490105579411574844420644281370,470613796428827,1393964741804221002479084519859043618004002,696978715322035523773821349377396588551206,1050918904524400044520506515914836222286888,3152895787706752042,84415795329816962539971963397509618855,302259497341747719458069672,11285467568083885975725563750179245167662144694,512428528082113,2228542348023862093793804721352,472846644157643,23041728512206244912102812605357262,2535609513438380744113234320592,35274372443847674567890,5040556489931438519799631004106924892566887644,33207039987321870982396,82218789905788782762706350968488053650607573998883,6204251407997335929160844533042866349341900013949715881381,1377623212498373719080254356883194757389740,5397422866262004092265109251983708565042503085,4594223630059445679,4269832506096917936,6277859095045790247399163682080411568913440032104632884657,27747218134252147842483,265991427100954327112654261,308311653612226236653706678,19797890041791246993900453969010105,16771385552043762138275692446499109145679764933,2228558057861086761056303717830,19554471415985302552983754734673354,30506972598331164416496738512936398,2079954478262363281442927648207,261155133526670056931204560,2139353838155034741221621407186,85080409416835059856608916077070032339,2535609513438380717723344641492,25475964356764217491943253638716886,3477168185889267159,658863766020897815031130392129531162435044,658863765777508899787310347042164147002853,3050428136091370625695794994662,10385792148212051807656014795906536,85080409446555289696609179166680161769,1388512247267268692208607853587410241461744,2864621454982061553,2535609509748563508813944888819,126951659389628234818737558537022479860,169494825839859850746049132513605590520,4139817788514937198574881742329,5709649635920062280552764076766525960737660414,538817878433279]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 24490068455851931844758302802089154266617233552385867901007546296824894830631082603190448675220434818940027233609177359587113113964643417872275450250836987320507051953577986123085230398755619887859699080125206365222838724922175890834431422663608967361736751046687225068040607313945758968309628519540716822001108868154084167042395295854555394815645288594552828989874404509829563541151572551077185832054980656794150685745334608587028175972657968302915590485086765253553236139508099703063708373716523242571609441507571831337700601641227978955280370043081185746587840807638658939368729773423141892235713998097638997182628694058355057953147666705328422503903813262036828523637573341950233634289448596285438264102559158072337282336424487758334939727382797511119006453616682042199351008487125978829131260344860369804498466063420865144209815655135743138751544890015244654034098603724601201555270251202426555143077080061388579358970706349125777457352638305780473307033951012041311733311667071507264150566151151666180759399735955466530662339620740260445287567838908379394512177636693875545051528813364061893117039636575779122741007375138717731160075944506396412166477088620233037921344997138454007721043719439673966871102298722426973197180005897172019860648860319838727069916027218489690016843792924562663541866282221930052500142055639780780757871332045524033955156613829272670991852737793848531689254065303972590473629474226081200232235424076387293261817531652890118522825435268146423930437779314159678375842910971112115070110256380350952197379269566700894795638594864146585796288128599759179383443992378448327662432657826671759955870078098750002493387806276942230410618048270613161062056204460527938996607121049706320796230243114277130935773329627148700355269874844635795870599501892137869736094311992350580121138752702058191827528430165312319131578950920037718035138226177930916207248836213845802610081882129990282255891963046121151118285419406234900913547353037350735295229068364565774010222621884157817238622664859183550474569979420828431861938998934432633421279407556307028325316358838079944921772661069737819065282129933157384869166849236672840430138198837266364750157793336246549802171545231532126283388191720588378737221721990865112704290340217353292863379774152349946505260656618232558482519012182319207193726681182628936537220431955381488043490878050364297221236128637867752516932612620542554257763285988985494786145049935049427074882281507366241884484185276805763410065358812530513789845752548090609193300853137827493433504343352540068332707765462090065198104614330469477523062611489924997252733494581779015605855069754416618245225972324378869489122749908400626484623890399428421335382815267982757867478053040315063041436141872898294788653132319108248876271926315374632894429930717718230280005576950355273113321495416792231733527031294959455305626246817265178144266807603238214049499579267332654512677203196247551166242984614451182305002275184)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [120903798879048162997313027,85080409327713050205361769213288128006,3733781910583041524623105072647,2535609513438380735317409570315,631625222767078766673821732650791499079183,4341964877123034640,169497097707537227839052557058704055886,265995560126508718927519568,763347065942240736582813040016462757491505497113436086,20690563683795981453724519863492540,169497097697633707674127224990917894080,149553809140630118255003601533815136209,9817547926978122354813326592876498,763347065942240739248732988062433693609682176224075752,1328619227943772035129683944087328678748142,4550847817466792396097518585583461933007817646867244729037452637608497390959895296529949004517898492486230015]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 400904276772964554333433213453425743658555600918529699888705335801268782836576011987129488921843515054132504728939045385701690941588869416548752666927181064746093874501398713130643721809807420346793698872212528088975527641152531684293957436278252050500103084090554979997770468626588889599915031780590387802053413803762164809198090026525045531101356877518600489214760351003905875049204471504465685518092799002438106007751662859636135966708863263721233995215712483250270901934026124136267563074121097292060466935100898986645425860855781161269285288575671518619670102769405265647665307710094542300658276874877556753073541270263653636937040340143999977499285689526655710643688143605271468179594939195699761276014659833002007944945478974329632538865655583064583878405223826250345200042980852310739637800995529159378614229438690390521515857892903136752445314513107872305927601113510422161769734725217368475897513382545039407570542458684023867752769471144488148463708674618075814639489208336046766531151295760651856058059629758944610599214356264003642521316449535821109328184063470094617564052819873685411805890843306497401178336042146750966926894801840659421679193731835436461539244546767355585363164846638787832841621839339796849895033989209099601372247312746203825659451754323310133041083175358773894982232152926725761410054895905286453194188401365490055835203714965336288472626421718352215383716104623369511978482448370087831761006178537954268211642534352642887923417175479818839703147019011236688231603004432789904274268288804276156783466071047187014559733248134868694646625467347917318678981439880456730930557408045990821814307253851804697721850554007963417771214896872008060452538301295375459280305752172673993532224145813789726078517850151343233430804659010427768681655653863919730283455466989994813330542377879457954160151679818147216373917252759781973045517470983529704563757393917792688559776718978864701202208839311427716831499650270680576864918615658722959816871092642423636270432593347344055474557372399449419139158647339756455611139469411440091916869927560229658107991676052434786134852111548500061799273375505438616001813578474366055238204198065931662606607219860817360679648485470641212491849296540693985662591402368455738623715252100656779784920250379836056052645940601691618278482080796539175385893438033701458206814293178446194146875379118407982994546466076748979070835845363345727718272266874837473709711714683417025175638347126454256832920512110119930988725061519529535056320791036528182692341295313585505138704791419867905578248764144244698833228894888614871566024368643611237442882136690598633528613458015921800778947310417606168707357796819546802344626545427632398562578862173373222887801217754692788684009094367104790942022381577086940382499641412469902937822)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [15209739850620408682285936955627833637412151346,44214662171801006516109967829568616420464705478714,295012731618618159744032827,19797969284462345950088678071246908,93182014885527433664894169923884613925208291352772,20690563677750319049715484291539145,93182014782075610323317969300603578652087349486066,2594321892443202035,757338099506995057076969214866090337345836514131386879]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3563994772043154388413133207720021295702817677568655894933429876068547011880423710478893318502769864423861919582326145121420225432667401117993024128862411340111380485325240128136363691736564841743545519453415023787562314870958291724660439967254476297730199633217774236722541440333512413924718332958038843050304318700578925074604680339143572462445029989559011165307744235398520185780419605145331063896840339977543718106211799622432059291745080975485393203191324090684127262493392293320518215542419373204799503639534346176372709369466809058090759671806528804065227946830498860367462367845070280608634554046952825185046182622919284021765202786887386194358986150274744861339235063511212727293941163567444580052825350337147015375892532276812170730941903116824685568815557937522779836903041924003858463397015617391892902743777325541481183145659817837174219628984985794547936536965512802795284310484196328477481840464289650686184615302277282387113741686767080758596321561735553785226178836951083517952788087948965559765394014408261835516977240227322330681809603426772826063329460053886717272618122550908938397541454766616147465389851639053964691200692613511051731997428020018593077663309591678103417446214773640118015063486521542474510048326903442861577463000941126541561951962043080555385428777809174834142219642055255109517111372159280920434907647167643332907443663676161870801977691579907929734931808854742772194031437051182280278906793729697925312171539415826478332541742088485618767264404932674307950100421564483807728213679824329232724889246631977464436221862114376159630111616254229750592315485932241173559582741627631046994390447724322475599611186652961449760240175412325444188696174692421906546974584986694166571724725183421553296237433780096194781617699299096638815377635198594917235540272086759665554294185935683138358886862923506610178502132271530346148504456210308576490446325987840911290440828427899193066428330381345634127885989021716033726939171330783253987079251225246914931895491075595252926879939014025373119731413422162308658488480671802698585907928282935831398444686316802159161741037347799583027560816796565886123056152113361156942130987321361275274873418858286651174103252375335272570236649624691653312401517827925182567125794804762467401816822564364541929816544391718630139861649780382401526321361505111799283693656807434355567412123645304968397972452130019489410897927269982219095098257818290282889924216576568159161869430838123031875102331052366488418001470689300852684324774594675665345109150778813721246762737317881185455289181410780824484836084370415761671311729664097401009221453803973517522881456006296295295882091522237519878400921109667807684392987667638742195933375848188495197849493066635798082034695460621156641502418912)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [93182014782075605130991368770400139383445666996988,2535607095586705459666366145278,20771713134086034446171294494171906,1393966071762393449945506189550689575052040,2535609513881156660471224083212,2505862679702257606171825971988,421299991607526943895124726005189853482412434996755617660091147060,2582563900855975152227270717717385290520328346726796099783205901318764163850654856666356043271541985766659440438649103254,230707494080027137297596172755224388613945778365767097980609906310607994168313,5715976068158485530618683516410782314637715064528882889020461529048063]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 901852714224418295024044806599185786663599876525018818291060133252038583577621337355258561866783985470883328355228609589204330150649014662452178502856918432705162637584575266181250141566024284653309697787365658555544568601854037750998490993779691185274363373852415740552672545605258990501992532926006303933295964337496884499908551256922390004101321867683701193969918557929687037639426722828808969969293828522593484947912431388938090886529829181125191187689704733867033542543146084981728434082304629539897144869444882182896461740308401823026198656918583211166972012216328377676642167305038469367944080373985710028451391127334962723774143670890803946393470526459574969768374306905317139448787662183763503679448925884426927664231394172635628011843869792100031745400626569336076780351918820160997349344486330288656179144760202286681176123057823913458661070184335006343505771545686010373465329437000139568681506536193915363789419229656427065533190568877554102041988230837641596685046659014817687468243687005203870969400572510657225927912983887460036080992550199096641551940356063419667639675297538901593173812377143177635103801887471840362543325726131634107718417340582103798627953537404467927178310018055540569654171000426780595710071004630266436532688244495103947598864000077472505820397436084363483942029869431220764315676579534785749590689000159554555592427611395217287598592087726819342701587909411638843449438739074154982387823939417810640272834706542317126500652030490090573942248009375814641732510585618640507569350636337134769472512520092397102128374042607926659450986103721016512136857625721491725489229812991019703099548632494030160200762948196962648862033901964144463325427654795991122879563536934365048646613684508920683994958245517716542510678284881620543068397048683394191753826144846943090203103418189278856821325242422933331210066617773410313795140226449684389337411076516171079464242100651264316273611121625776715536152218792739560809872583087639553085887352430700859973921057080508381440217345678126185457894663915205074999523286793059345642923558475187374651787739637309511061717680773515090488249970045462236427683796552692492737690919978278162406379384430525075567379089879699108062745756730043541466722635820233384829225007141641704259392982393771278517401911726876270887461494757431012228425321442319709025921844139669814238087738711135975715822027637838683049068951623474182366927468642422330154824992010051303134601723888766825716791441725158596475126691852401565107881896243717438032459565643127941310637334239112845859349064196315343005961627665473068128693025756377850869546462191663122432695017807291079352018024584282315832897085000568957085763295210131831639031456290667199620800277549179280663967273099844928098750047014895796)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [35274444560822589334639,763347065094763380494814865629264359338808981563712761,631625224633337783838457141342288332072187,20690563677750319049711083023443199,419654487050187769420197371668641995392340448661840708849245496634,3437809560928367797257617239500616215317381823376810912257536447096229,35340379105128614959463205802366312532889553389976635167797575285651678648,28162535923125188995119411265062636256259706587185195953776735672569308621,3723878398533872664346716022225,5983425371983990952780851251877195226846735028251647616467,309520579431803472500270549,3179141250915274771736566310358,15482517857567725676532288277750412427073314491294655148227144943932222823201289414124,1499407691096264246122884915884482232681419791429672603869748399482428988701908348687283463673,6277865081355515494779488685972276565127457975391704327679]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23853373144681452958065788540491433439892813143417303177501562425713302609887900193562080593923800017308229611448215528477046697848981074782500506068017275558111914222383218815533624411245753797289101962523273713284218754989312700872527732886241198500660719992508019421443181882896650769747965636645705483768721359032129139802498793954267393468185993489903212579737231656883878706626141741984887556369554062007972528244692007392785924282225115847859445383660914940008708525276848669446240600943089232224148515548053846906396179757485378810021990206976552340790341573000643987695204390497454228291368777579586953773647863210716959928894135618426557208071919463876742628993458428568375095305487821100838854721834991882791454776237416667735772399509988325526604692105504245067983053078825088928088257166498678101163497225690440309609687893988758811002434941451050883046160244663932112741858220849911422301884744771520518971949806243661337771254793847587024415529346415512819134850173677365307608386655232725879686800743620434416567105524773447648415079529328744758038895368108546377746187452698304409634260955024912935930813210486932475675646214892584318995310698765071470429338848650401545588630791019557772333354160711429880967994545119328131828295502630372754309611123346162175584709508342634259111561515683015730249712036776464459387640794322238474120753848589386885254553728114272725067673148141436531845487214292316700795402158500448626139979792588761808706768133709231805805708696129989706222066864137278287629929622260679357859187205351510803058221019200059240992245093551239222215075570060510082327401521941053119923155252422040445707364507078954274602024514546129505478199288342454932829640838920193129421611961010822064318042449214624527591045712140562200816232349415634709210791195262453882658537860351155534522243000600344201236795937899319634268798345395013038216596186920164831968078639824826682136325219291350589083386186511272278243458020979105459411454382920055894479313617618478501835330188660498500584044692596849337289996704054585051477280293086723743194467594608716250648861437110017842151463425490665320173078578953797949198508801838590503703343171197502464973481268907339251156223314835815591397690032626103155826223975390544374356295989206441541988064335757519041169371910188583838362136182392540483531846945182786722256049052027462529435976260453938020366829295139999759717373887863363431364972482481617220980659605307102521127934817386622673097876259931466370164670948503433274017910736672252168445836444331399289356895454226596211967268271073118737254931249732321599462189291472042374144220926442361774981559087748097478490068540176460959907771655670906656324443789320718400571195475207061455638599736545027446277143307454162589452444)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [51227354376243624107250005037468718519986921679342044006459011,37635916076618324092551,169497097677846010301360746454853232293,37635916048028336596661,51227354376243623973445533846284979670772612043451874970576764,51227354376243624196452985831591211086129794769935490030380958,3437809562334438585967788982668124141978898895345084901249679601313748,20690563683795981453698122456213469,6253339164199549846890240426525329149799934236361690327014,1165259756954558396973323659695728058050538,2505885650621626493338565355508,117296881153468779634924773829483834389281853941759]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 41464823452994446941837274300732691864905963983926243143685635426907269767874351478716880982393795929991361414103952082506820452518729708195755628432680862589758594036222788295017957085386299102193245999363406221454073940546740792375072129693870123221262927988262322884023315741710879938185285805980178975814473340323692226460533371513289239062343163107454816613805797603566431345639733761938592085632134956236957913236018909359033606987440061499541095602845180586848884608903125222789556979995220645830404399954622284859119185924276711426784994655713147928996858442706477331739349815732284579889157485888270564365790884710220759013662118562212426797964269059926472937775637390466349059225859744310458490850722889919900525764748220828987331178116100257411744812746527117960354994253739793387938275852360804729045575684684602285591687349397622424639405702702227881296990472433045575591568215160071174105728807928212726810142013026598486392098453250735821465930002017696644597107737063294186556757663667288235826370523484281377880113589788187285493450688220821491109994350788382369433822741339396879252615009853706242017091718401897808696696716461735149758392128856644588975682253937152986613899026305854584135027028713603365677358823091743161722903399788318044754212005676699313065522074213765163577515569418606113728849562732235628915078810169214202296301877728085575261710156888363659490787262767198972717161199489245694116494051780844347880200532181121982961110685356815009022099953622485655908635290296421579009703849838471592287936039037455420269564619904735128753734432497910020251117949500886119799356079746757461340248458928181246503214267837954155272277141133551601742707235247340026148413028732063814936436725263565118040789585049246889446135459954237496588789847651652391487282303771317418118430288356409153470674075260512730530336715767289535343331885577258135968915136008963137875356972231433235675759966206869560477884688812578827101268390335208522311252256269359131241929969080989392028896983876914762958097813604182311220122824617361625836057955929550004292662154663022426509871849663661219328561997376996302737151901521887761004959264412440980518300876007849170188503182757419551079100041417523826107007452289084819150450073519200908022819162624176528299191520618324265167935371267335657256638289639632446469344461377103812103827046625269070149706710567707033577246463914348829720137265174470549622779083879522774067328200443932855099405140201978117990961351783381954369850537489201206032254076356015224479177964604983666014149828469641987129987677434666416066225534001022927597755044369522149239333971004221750950102335134424218184217997754745849502613813026477112587451115023578220209053536144482084166285550819012)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3260969004756773034,295005056854177621121870002,37635663806857926158543,1393966071762452872272037522319671197083965,20771713134083672740419935598291263,1393966071762383533127007692584784856623427,763347065094763357233081292967116908721413796187482489,25475914770253874358691797645732219,2228553225847193157073919125885,25962752021863695313028309580294527,11374605215990840502853080362509074617657338244,16771837385879624552580341709830894660703005061,1529994602086104729265390968916284338383243,25800472935574821026614766023420300,10883988816977765184322752827542183007948188047,1203320871386012233303569283566956671019408,2525686645587860679074663115156,3693384937730353557,35569538438201992587673,4594197233455868317,295011108016880720856885666,2476175089826243235139169102243,295010370147117771401079204,170161873717110042143486514976281897395,3405132584229153204,3333061792829811125,93180765891282681848027771781622677809412909967798,37635699906023689300408,3387244546008696476932430703033,93180765891282681848027771781622677809412909967802,22717160465124173262914251028998588,28883300214535773545686455465159101,3367337157157936372267916503486,149555675637340237342242142183125494208,295012141214655439283825089,295012731618552189046368706,308309292032646025866488263,21842746550680366229964,3621195402294602189,327668424518095,261151591571659518334740944,538787542870484,116242426325,20690543876752105810274801710049751,36602664210315654474201,3050424501049752422387882273243,299847991454552811915323868,265987294813891301225671133,2047343430893508856515712272018072604027360,34831632655246777526754,3405101791461583331,25962752021863400093072132722436580,25962752079892577376412467714370021,332092512807398,433248119990759,272040188702045547884980712,10385792154261403776670171677895146,19797969280835569518417393873234413,93180765891282681848027771781622677809412909967854,3723878398533872701730648795632,25477232093217512236695173716584947,2416724952245188607386301278719]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 354049861955077540117341183169089716774812455364044239215122232877693229712849325581224701003116667126541924893971565295639687956947741123165443740411046046004515209807673828838225336636539016777490593778552572404357656894849353726773557400430790914193962252586291238199849461061671310982925142684671025515997580676686050245510462150677196181194729073590569144337122383341728258951914405569441857281996799840135193718487563878240679194484799611742021797657876294988242599159447776936359305596140509545997074557965542253965996971949147007957072814373288732113292812368817139460054774809650991634826277108213083868638869641522246711279701141867148844470965638589444408263409934016823098581891098872064851952165391912244314328724695659666635479899191813962287604246163370996710475208958341109131943022477432134143831431827166192967453975219591279231254211298578323530457525547334491948500639640764989623092712388408227900726249456762677542294918056560519541674460152935095193984898561846724793966911426748841750934581493487515767564127360732060479991728531151586778893197505730144628099892310173850875704534522842947711360454652653619072173659070727207729892288120147463746322031699937262728153315111340000816015806542005970761575002774178375964235667200229968321606968235095109285769872619067766058822760755765411564096679504480577417080010159450488059589820356246548204384692431475991817118110179731408189025890177214925281355633193458428042364292155876932380958122966914335601895242385568233822700158269538032961893735227620915039479824853910167814290052708454068782914982969116257508635616721727964588933913327891245244456491565916772131753250644207283166539548275225031013380297882677662764189985754351248006005799538723823953039505374811406733626265609348824080828725115784194279058242138670965579156636268351132430598506095653083435150788029101396651514299217945881469216458842452262431596041105245232225312648615309672519732171931467741766194156796369932968284614614390010743169735404643046639671738342897757999155070757360269303638964750405745947890890727970186098255410960925577682095687425374253875021918419395740617638746521942636218799384131400986313565205519301051814590679155901506975436460353782871769459711323504798817550714116271662747047121204749114101971780956925123956705988364763310960541297583992980880035354016706822665979776584547298134624978313151242758695794685709718510896154683052686407724620025620930054595621876074675408522224330462701434516348923585345347943821578266942078902539778623423215055579970431803528306792703876395555870343981986829134514585590487376268257132536232862463322061289243974220141980801258570810775555459963496016960623129593892347024540270180024057292096622439693968642575690254135950511140869944427080636217574263893905141671457496443477733418240789370018788468913015008272380529630513575824645576220231347055838018677244267925666836040715045787379318498931944067650733902560039349928975299811759598338378958373977)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [35569466310229545757184,30506893262560675186602127021320705,30506893262560675186564740404750851,2476177490852416044204969437701,19797870205722820133627166364707335,464029343230472,464016995133961,3801475731665136138,36011575443127452576269,3909313615108516368,3909335605877942803,3909313611885718038,295010368921859365391837721,481642735675930,3909335605878336029,4017487970317314591,4017421996933458466,2720464469087758885,3909313615106943527,3909335605876369962,3549128999011887660,3693384937729829421,3549129003306854959,30108635455094245337649,30108635386924524415540,3549129003307248182,3693384928871459384,327677014583866,10791470091955704975021992164796989,538787543919167,464029343164992,309521022117658833593444929,32469800785501563267650,295010370038993982719666755,295010370147111172987038276,261158675986180504375536197,538793986894407,3549056431244454474,4269685152475916877,4269863279803902543,4269929250501569105,4269685155698977364,4197601170159839831,19797929617176841428231210399312474,253900693057180352771140187,3404994012745968222,3404994012746492513,551988125051491,309521021829217316309445222,309521021829358071515523687,393660598135400,2792522055609625194,2792522055609690733,3404848873453005423,3404862071351159410,3404994012746754676,26861179837974454250103,340889142700664,2792563859868559993,2720464469087955579,2720363298985618046,280499716879306876570184322,297428516934245598341311107,3188794843964254853,3404994014356581000,4629973125887437451,3404994014357367438,2900529283439930001,2900529283439536788,2900529283439995543,4630107279459363480,2900458905568946843,2900458905568553629,1584749446703605406305039690401,2900458905031944868,3332804475701963429,3404862067592538791,3188689285478361769,3404862069740022444,3333066162691517102,2416674169685748197033971165873,3333066162690599603,5983425369789195901484376785018558846301966965383954770617,3441027209422121658,3404862071350635197,3404994014357564096,3404862071351421635,2900529274313124550,2900384138241256137,2900458905568815819,2900529274312993486,4017487970315479761,2792522048093432532,3441091004450417365,4017551756753840854,2720464454055373529,3296967015181265627,2792359320372521694,1862040760768021310176846818018,3441027207811508963,3440890868369664742,4629977527156746985,4629977527155174124,4629977527156222703,4629977523933948657,4629977523934997235,4017487967631125237,543192569817846,551988661922552,543220756851449,4630243639841204986,3441027209423039229,222465965343991384744143614,261155133346521670568651519,261155133526670053709982464,295005647204031185825704705,295005647204097173703240450,27747218096864454388483,295005056800169633320151812,229723652944902799149247237,20771604159083880686265386021038856,309517479982482315373718281,309521907705524752689801994,309521907705524744099867403,309517775202462693835418380,309517775202445088764472077,309517775130387494726544142,37783219778036588030735,309521317301597208548682512,309521907741557939702278929,20771663611648759644268030440975123,309521907741557948292213524,309513052187373504032680725,309513052259448690256653078,309513052259448694551620375,309513052259431098070608664,309512757039468324679854873,3404994008987872028,4269898481625082653,4630186451814722334,3404994011135355680,3404994011135879970,25963356212774343754119191192185635,3405128185109556004,3405128180814588709,3441165773926574886,3404835679313472297,3404848875601013547,3441165776610732844,265987294922175630145366829,265991427100947726281354030,212794558642941571084331823,265991427100947728428837680,251482546378114711788464945,268409573888082164520528690,268409573888073368427506483,262354761052225871796808504,17525487604537522976166258582235962,34831632582670418062139,19797929663126354065530604550761277,30108635455098540698431,267204780931648221076171586,30108635455098540305220,552017923550021,552013628582726,4630252431102323527,552017923615560,285334240503034159461444425,4269929250501962570,4269929250499734348,4269929247280343886,516831403191119,4305958048057797457,4233759698275674962,4630221644776745811,4269863279804296021,4269685155697142615,4269845698623712088,4269863279802067802,4269911669321378651,4269788524017232732,4269924866682530653,4269788517574781790,4269775323435248479,286549955228758911361657698,4269801711714315107,4305962459794516836,3188794838594628455,2540322667446676328,2540322671741643626,3188794843963337580,2179001769039697793960267754351,2468265085219908465,3765255598414244724,3765220414042155894,2900529273775860600,2900529274312731515,3765255604856695678,2139341748600321390945778543490,3693261764239567748,2900384138240994183,2900458905031682954,24794892168196845513613,24794892297952102755215,24794892297952102493073,24795396701117885361043,24795396701117885098901,24795396632935279274904,214005550966207424289483675,223678138114762767283825566,223678138114762767284743073,281713661005989285024934820,281713661005989281802791847,280502669871779273676958632,309520136601859309996354473,251482546053851139497536426,251482546378114710714723243,20284846138062690803795623184706476,280502669871783671723469741,2540322671742036910,3693261768534928304,30107626648762680126386,30107626648766975486900,3981522957050457013,3981536151189990326,2540126954376932281,30107626648766975093691,223678138114762764062600126,27303361114260523232194,280502669691635288582138819,280501489100014571170835396,268413411711666180753927109,297427631382417280946875334,297428516934219210062244807,297428516826132819005352904,481642737183689,3981663682461051851,3981663689977637837,3981663682459216847,3981663689977244625,3981663689975409619,3945494130235157461,3945494157615639511,3945494157615573977,481642735610842,3945494137751350236,3945494157616557022,3945494137751415776,4017692487531310050,4017692479480081380,4017692479478246374,4017692487533145064,2535564777426914143719394913257,268409573888082166668012522,285334240503047360043428843,227304030166014491901701100,281713661005989285024017391,4143764709392559088,4215875087505730545,34386910944130993794037,4143764709393017846,214005550966207418919857145,3134881389465742331,230931693140413786476227582,307095348158138830275193855]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 354182589305495085338646855348123847373944487381223335618612451628153479117490278803122811102325212432705479077621094601235989476416972584330496439323060707861799688755643351675408377073214388716721272678761098530249980884692894354854643306517312604412400899485935925045329911586447405826072018176977845689499541400062364604421631592426490082656651186604045764101937720312749063816180495576105551753392737854656875164270170814660858246205724111733858195516821769659667796248065434292827723934724546910101860746192847283461053812033786239491957504231766025810662547138489267289977226428603394169467864764214108438621678485281588266637279775659344881997109810207927637733788527352224520848983339162258094386692716029197737196749297341591137836370565627450247124453421653953832117384632397382980802667513611755084268092424986759551557164037681296334164396536205709709912762969958850952787985258031121334326455932859828965491311492570504399873816497875814223672434345281037491646834167956798982904997878536213136248540592430987419531717352288747437045806440954192843398477275575984863100913750111270132087510178746670547281611920993747662618034830299205495989521835073560883176424331431038849361444769178993211779186288136228768926578348524519240127736744821594405691182070487244456431581179879300683530465513552077627167640898968501500237303760330549301630977745963443984610336345904018437893905961505913682071154925565517209062802166081728514919732239888910307590681554734220102512246754411205695267757690564696345234328224008653120705369893343722402871019147873580161576721071867144568998920964835434479064200062895281382176468349994783451292658001376891763650395585311717865776139356439361773748582235620006520521290127952121119750757291965624356148022274296568578675484656209298594568805670228945767735999092171886768991288381744734100603944669758488529646094736767812829924279279942705959744865704216344714559452864630370713095870007762222641895862292806656237184791920847967044510668006444612318573397170103409788642062138762650499440781004573813091024230698528313322365856841622843279959999964828583223229117951057660075890729844417221453245064617041264026564658474872518613845537232608019242786626448217565538371998515554234788575736198428499510174671411050286771147888546133385063180701900299689847431320737716966074163564181056150383352943228956649024280745660233433784638131364240882782614514852046842140068599265618771138005302663889125352962079261796626697678209868267905569749588910250200203235544219067087877803885429801055822635910528927599996440562432018753047299178618846782678376811183572886637540383558992222305600161196369140043753590740880174061445172210816071553006801863326057690666999982588045760516837587962278190940229710127526714153700376678852839327757830870476237542862124490739807553763867604652562417854273191777850035437416452188379537946050829198453353465015595548128964057025848422662775727126297259491965845477843622299933658109202467076725509819397823563880873032122810430460636432623333598570465382530688871883294199664383361853807418877121809625633430323945412508879120155464998072535847880916998536806575782625125806082153818297623653690134201262910290632144498040557364617614274610814341894909364696185854251777714674969787719336655989644549072653797237945613733027657057064973841492964782407507257690488175095770781188053756521278075432184274442101552098334990401795148785795182149191171968577256186001441237401409705297446975935566603282389797350894991485757372028841115993682419228377416638663863150102361754025839195945775767648618789909642056244165773757108823412487167563112144223806841220745550253377594203650754847947686415103266185722358443299855941804547183708214320992723320389610385756573170438250058338521843791358683366800404943991244316037312668096765390951309250)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [230931693140550125918071809,3711348761387052034,288967807336567059718843395,4215751927169657860,269622632606906276981484551,269622632606972247679151114,309520136673969689182350347,309520136673916904034282508,302267762383909433500445709,3711348761386593294,2576369085911149583,4017551754606357520,3441091002302934033,2900659047018474514,3152834207538490388,3729294959841913877,3441082206209911830,2416686261009979831313793166360,2416695927988831702742238637081,23761586234516103375898,32173914188796843174941,32173914026069122264096,228496573277049315358845989,194651372802356177241943082,32173914188804359367726,249912469606897051128644631163157883952,262354761052225875018034229,538793986370614,3981454772028714040,3981632903649831994,4630239236962790459,3981454775249939516,3981454775251774527,538793985322048,262354761052225875019607109,262354761052221473750297674,262354760872077488655477839,538783247903824,249912469606897051128860797345250061393,327677015370835,327677014453333,327661982067799,393665163963480,340888605830233,3981659298641620058,464033908141147,3981632903651667037,3981393199377558623,3981659301863238752,3981641709677194337,4630186459329997922,3981632903652060260,4017696910007610469,4017696907860126822,4017696894975224935,3981632896135474281,3981659311526521962,3909309213839207533,3909584115639266414,3909335605341072497,3909562118963473522,464035518753907,3981659314748140660,4629946733313404023,4629973121592470649,4629977519638981756,4629973125888486527,3909335605339499649,3909335602118274179,4630177648204590212,4630177661089492101,3765255604858530952,3765464512067808394,3765460114021297292,3765460118317051022,3765460114019462288,32173914188804359433363,4197862857149394069,4197862853927251095,4197726517707549849,4197726514485406875,4197832096861138076,4197792495115185309,4197814485347740830,4630212836872170655,4197862857148476577,4305962474826902690,4197788104585784483,4197814501453868196,543207871949989,543220755541158,543207870639271,194651372802360576362458284,194651372802360576362196145,393666774576306,3981536154948086963,310712679712929322119507128,3909531332636323001,3909531339078773946,3333017807532862651,3441165780369026236,3333035376365022398,3333035376365939904,3405128181887937729,3909531336394419394,4630107283754331331,4630120480041348292,265991427100934532141821125,265991426992848141084929222,285334240503047353600978119,285334240394947768404552904,2476107382894164710101504371916,2900529273776123085,2900529283439799502,2900379739120741585,2900529272702119124,2900384137167252695,2900458903957941466,194651372802360575288454367,3441156977833553120,4017564951967116513,3909478559836286178,3296967002833038564,3296966987800653030,2468265085220170983,2468130931916418282,3693384924576099564,3693384928871066862,393660597939439,3224940212033039600,402469310049521,3333057393710476530,402469307428083,402469307624692,309520136673969680592415989,309519841453954130643528950,4089701713528892663,508035310169336,3765460118314429690,302267467199971058545208571,37783183744840985619708,2972668238117612797,3044796200899718398,2972668251002776832,3044796222643252481,3044796213784882435,2972595670350179589,2337513710559445538330243378439,4215751927169199368,288967807336567059718384905,3333066159469374731,3333035373143797004,252695900208841591641124111,3044734633616616721,3044734649992752402,3188920201175379220,3044734620731452694,3188920188288904472,3188920182920195354,3188920188289821980,3765464516362775838,3765464505623522592,3765442532841106721,3765464516363562275,3765464512065973541,3765323785583471910,3765446946993745191,3765464516360940841,4269872090124397866,4017688111767104811,4305962468384451884,4017666091199180078,4017666091201015088,4017688109082422577,4017648513778920754,4017666099254078772,4017666099254406454,4017666088514825528,4017666099252243770,4017630922664783163,3585298547746286908,3188858635233537341,144901349133823219849134191889670352193,3188933395314912579,4630120477893864772,3441156982128520517,3188933382428437831,3188933382429355337,3441165778221542730,3441152570391801164,3441152553748606286,3441152570390687056,3441152553747688786,3441152552137076052,3729418120178445654,4161763684406013272,4161781306925722969,35274102256442300443994,3441134978205756764,3441134978204642654,3441134961561644384,4305931677227494753,3441126189897166178,3441134978205560164,3441134959951031654,4305949251964775784,4305958076243979625,4305958076243520874,4305958061211135339,4305826106662464876,4305896488559979885,4305896475406642543,4305949273708047728,1584749446704686377977412201842,2079920626715704056644019039604,1584734937823747352389596228984,33945288105411482234234,34979170574622059408764,278081128469113808173673855,309521021829217316309970306,309521021829217317921041797,2139411874859382312565744086407,2188929472002606168336065113481,227302258882196275537259916,279293744088092273029688718,162177823979665749500597372245935533456,20284826289905448847676945359842706,222468621639056402794032533,1881862307326966142293371596190,253896560878381844193488289,253896560878381844193553828,295012731402221048802192807,170155463524823686767427400600671006123,222468621639056406016044462,214000090081355298722164145,1584749446704686358186202901941,261150115507762287208279478,2139339328387931393361793920443,24352170440183073254845,2060181287704068120257170517439,261158971134057100184595904,1676993925733795361833787259364575265041859,2139411868069683368788626517445,1277704045202394574237790514632,261158970233207414619778507,1328608592659095868902732495505557891362254,1733309505859761724858858745297,2139414284445529079530338069970,2416724939404651450613618486740,261149820359863701973773784,261156904197888751336828379,122301957632066269799175081478668692958,1393962747637560196879402538445858148462049,538793986371042,295009779653006064391695844,78926708878859429354303764633357113747311027170791,2188940354106518711008780496363,1290497625119006490885941320943008995913197,267204928253599367701540336,164177588377520222639748260990042156531,124239058543170007789865910820529218105856899034614,5068930766128640890719583575734294590100065148503415585712284673650175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 639339995996750364120816645329555594225545570964916267267053821091840093356522457088097506624668938550793238339628124808469480723570809803471211209479524673499897362891358835622847916542478201490796217897404805385777002652909063547561683416606425795448947853272879020873066231734456532694009787481419236515932909356297811597784354696424506468556708504969290267776716846664009767841306067360721620065792100015432510927998467608519819197991693291990843999511769481644153005500580993804688661827425701242658410502578707826348439936959850848457710163905818421483127013682707376007754225424048450606319198290966133564514580499643005511329154099808476427419217485635134354425868425990915159932750868537764753371280424827637763682480512702528848001665155824496282217447873152786795697592978331532543541737267442855105171213076605715483190618106093110869160511709714272074246171645229507902303410067887081513207287227558247699241883115254669696703406600646044215919105334586907709437542041219043646178079947964099391268228652877902520895672744014378314577077884744105024316509718470153666217381099563515152323857919334684661167648234210403769515716212970940639431172159660679027091266217557692549671333626411533637233866427530031993526521742642524919705764335610247835374459877743265093120618449631523966712849240438154515078694426087943542069890217182114569786752682318258859437255597069514837749377870764841119606507412643548763924397237357206124481552249541720121608343414037169369500191987197074767732518969225481295010424995276395702229110581781478804503118862578402874815266138490103918334603822050460760211869929657126062147233012241487759371959453704136185811131382790606122968661052374513832907225157841598792332783383367666572045324784403964238988293400834294534089655045284548029269586754500152823340376578749601622015992382589095261588742057853986921804726099756065446078735240068966675665610127470633663818270024397504264620316008132880610826543889551437179948056613252478560127454204357751046760604657898439287796404952023432756722029528224516686248483735151292202332209593699330006700424804734283965339581341886045692673111021974344986374409083938189653833614565689350617802465195080423659768151749259397520364778157496426151588015559531151918918037249096746165918962268840850384525423994462131156720628223083927659903403355158240072887647607481683721706768959450182856630773081645480134253984930426794541417820556965845853688701313718309667576438594200492760067609095505242653541772750086226913503238696482678867775142795978516616230473560479721909253389620286584245629427767682439317130172138081346912153848944334986437762124856391600691264086288069482856771144964189081829345850927215642138099283443262546654443321043949052060626981239146509866963235278049845402341966669699771501646492324513943619841359442704867564063221844124316160231299563007659109688146360926554443699025718409339241251944695185063991262288443642222396271546302499308726871980650583545863332236044117118452434928416887716588364846916243227890524640426931168112514198165852545455407291540652459440845680115850875816117693001572811401540641032457506100804926379873314689048827767147692879623357319142051673651503055416021917709778061557927555145513893934833780537483374367467020011905725381612423198426527795775982227041051946465131277771246247085558539383583438222867490427385900017042815630915721759184373375373621672149383840739854776956635484871879645295219173404043056665108197642834549715019436679388661384353971750244612877472910867306278542214172683438871037301809818625292229903269757300713481243587664385654391001703777229522046491301321234159786183907647264275295415969448328486138289915169557709154795359233417798367425183257360303357693033565231310458745164310164294572479631039606967294201251196619456616)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [6277724370165843471061116714369653680199899152738939448846,261146278386880552751476241,148219307371725043275922517547767442963,32470161141624292912661,295010370038774063212277272,170159033932141251440337205470414122523,28041321078955369508383,162183503628755323419111549355014139429,287757109908769475543445032,2535603468218824695829374119465,20771663611648611601989458031816235,1023691658735068714587745246447386953068082,295010368723722972020092469,32468071220708540952121,1393954106114065040293544507804626042170941,2367204931050850553443844566590,35273904049691459268159,295005056259511152869813824,107012671297777031340534128894431637058,25476598186909184560250470242528836,295010370146974803480030790,20771544684763355480449786313715278,30506893262560675186591131905044048,1125555037457071106449464483798167323864047216430296679,32910720952708175343208,86603829975777224531653655314947952606622786661997,2139382852079269301783479725681,15497038643653373337892325105282677,2476109802223452991498623004280,309517774391616823043763835,2079954477524385385892320915070,766339125169244630901430652739757291059122453502275200,2535603468218752640433017269889,34536322565486465265283,34536232504485276036741,11419342826653051267887532238575831983011671694,709457110850014017378176800633736704932205871294459550,2347304792507642404501835001508,34977260795473318555302,709458572217830526255767138414774053244047350494277287,1290433157317732867077861960576318361448105,34977260769088261107371,153464585847739051800945634347147414584708857212588,4522067079435595437,34684058707055683251889,1040019231064632088873974843197756942200498,265991427100947724402306739,12982049528298380028404998834237115,19960030464274294592935722260115137,186104982232517322365671068917446618819,1709681637290838336725945496087432048488133,15700601272223643342651373571021609548832059078,23761694406671751458504,12008414639160290399770765643230930,2178953410826303723212551106262,1393962748205616195613820747478534190673626,265990098719082874792455903,16771358268307243309692903757671165937650118369,20771663582629964478425108410543843,2535603467923100116571523133158,35124870803259837329130,2198842661361722366229431201518,17850580576883501996406935320899312,9946829340583293572720397065254828850918600434,2535523666421370264075031686902,295012729672812405223927549,309517479982480116350463742,4269801719767412479,1891725927923537027759779458816,35273453658931121893122,143566684818376354430111430074449080069,20365975776477002337445484609941256,281707020430324315832626955,261155133094205713235586830,19797969277208054009418049148825361,78926708878859429354303764633357113747311027171091,25476598186909184560250469437222677,2416724952243531265129094721302,33945288105411483807512,78926708878859429354303764633357113747311027171098,17119581888295026147293534566035227,332092513103644,340888605994781,287123064924724094276169424281807761184,26611640623529107078737551063002913,13738544073474069125600190647202798552849461027,233958488471912458624851263858265599783,29856974723800044570442618959867688,170160332115287353573304142090535874347,2416744296533735573023362297645,3723878399419406515654096596782,2297877871589615669211180838703,3367337155829680722555200909105,2535530923371389792445954535218,36454964027177931058996,30254894277427622326071,2535528505667036074293286874936,3783433712218764044866278076217,182566542401393464967966522,28558900489821163078019504096718652,28558900489821163078004110933929789,227302996751809671010332479,1053684228925361957267776383990644692198672653143813967,309517479045548845933932369,2535530924107241687664913035109,1393954103679779698685740509165739033636738,10791470091955704614674652642291592,10883569527949766251116674576184447486252593040,10061273605440156139920224649359256,1862040760769246302469631127450,124958791060578366369232812134196195228,222468621206578897171132317,5395012911784060111029507939957373877421084315439315070896,93056020978548342038438894635745947578,8252152383889539878398438271715911910460108761,309521022117588448206270426,295012730825764712262676443,4610300379131925148568918980859648773080413969899773112319]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 392427914949918668370289618705694529573782455295836821753952962535085862917364568890674943906750100527466294174409077074319556295058608743979564595221589220182221930787740084199613894397495970930774316646626674241961576547982756556293187937240760450887425345786481748013108518735175162561172218190573873033788787204862297646160946316186178326017266992951147956467699593033932499590680189072725480050567203436687632903300292546443509936771760742962993590582804043734145345198357992491966099103466308724499934681483838859462190200646370687119699169541906590871458334524598046566585281660972977133196686388880876082746982405928775650404049184602263898924175340463960062051216961610901053607642184178387196939601178458875195546148150413529669551647941480641036153279200703330036738224433811695149999501950353224556222496519700260625828509930647503502959996028099037605176518220681562328862344392112613859813333864913192406784044462519890771558824664137082664541705570796268956716789531788259742907059862638086026751338501511647270526446822558431457814699191804173957570777259551477146160667512204254734959247885434692265724126220763114276532123584963676262431825630044479558666260115904241351579365911543788037342886698122583477132602109780819811862161747218512166981986599233353674086100517154063289164282876517371818582567234268844402692756393999975878414040530552935073741820534582100539249194500334373527703946258731562256652809930518424034939461772482899373900395332376049927059293318080550448045123533655344016565272594218378423056684508743230482357092152537324033687855116763290968380650773192546922413168097302180783330132843014693573633902516156412691767352014980466801314000082916031305371386741863553218715712562272608232407047035743240058719081770755019302217340622428333264809270836213139771732873453704632110284104976458219283652781475676982959959882070001627000148881343501955882676619843952837945959646959520058844645906351130718508255106295071867645317993722321553431201777457108410351849302554789191466832111731715946181188819257858449435939159092411659974883884357830246354084860377893455257396267435824321526093586215427904060859951674747856563717334525517994551345973731710593142558469641566799760758758571102466516823273087602296656071852908416546711488967746953017187696827632215399895664404302273858074512338562947614391431851676921805654384793546345464197995256525305223058261509856983640032154080053022624493158912343949507430646197436150801775041523530422333099846767713257554551889763202784878877887165227767530740733735368937213802844870257607146925510193707818850397366266786797050583443417289956802579363693408392029886910958497567319622127432474394964611461081234642585075367032648625899929127954932373981588905682581888220213233722278756323498440907779215790249402320399453636781889998189407455433011121100593830172003082488132215989151271163673590285580310056963087791630286684716305867020301395150599828094654835451688378799941173140594224783353854521455614741373958652942833543274103982587755173231672192659344415966178422591436349193444385276878972183089630845542483264308628271674980861317553437609294899507947776797672926341751251797637)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [12488896484581893238355989401732150437699792903,20771663611646397596335467165921321,229723652836768020453732398,227304325025605711818469423,194655800597539765841965104,17038987072623848890376044038467636,215211524946524076824801333,2535528504486444589916928028729,2535528504485831964019036926010,128623563362609897829503705203651732124660272771135,5531243659042693151072551866134620000363884617,12008493906013006332910891733495882,2179001770810855669714056523851,2179001769039679858728206479436,2436553755900015486608018255949,1941288267277360361779336327246,178940502614072778361286736,11419184925000570179506708031067646754269442133,122302606976210525231227183333777125464,215211524946524076824604762,62868275123024976572199006,227304324917462142935248992,74543185243213594783285140449957139187303470411878,265995560036324548006621287,295000774993570393043644523,20771663611646398244932978344472684,223676071773181737152852077,302267762383909416318513325,2416686253778423729694073827503,696978714916476474264982386881187235279024,93907189875373010000148211770716190713712311054513,15254204377536866687000707178311963,3179184777706098137872320180508,6869304721789404912582285973376935811218551085,5002556376946000352811540720803510617968274504895884702006,3525789856442185996880531566914,3733781910583041515824864047427,80427462394490207673849234980856181063,37043296098754713596254,114633650549,297427631382437072156176759,5531243659042693032220634326961924145785483682,5531243659708605371732448223739289142481269189,2079918205322091903617055207879,3367337156862788469287586771405,658542412801087197664845992048762884395638523194126819,3289470599018978365956247280414520201823160093728180438230339869094399]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 44756393785901052236263056426492237323133575984123800454314550072970899285171397674660181776504132029753028239195164702158888965116993252989188390462294905708429620194282521498849785842347369276299933071143417322556058730443914843808815478713788338489110435615747273035605083833236148727727499700635691639930946201575241346090342290593910703619015602863685419276377663111115122568779141127256180331196518085707969048657072236738289582108425709765583567295162446012567908631559273759736465071367734100258814284283408489446109052180627586259232528106514515644490059226489280648329635500538895719270711634497637411612225660978596028255556966438759286815662782542247634191107972812235751118809305784878662251799054035411093251902845145322510808816473105594954333657309797520952035389541663441990778021199877241735652818612726371631423313153055586976788774269367137157159678216212028650610348222649041140024008751615221859414444476279674520435826780752778274838650365919843195508357846762226935202581234667754262462753601831040508231408486332309876365557472652377231652469833620352358824013388689030849395417435631098319217092114193631770811009466177132157993678296712955853792816024866025282624737426326803388166553494643427053287526145626022572146063681493053184955590681726641704208731044196859547679235117819803690181126967352986917283078428191796202024152110646752430140995133102776505048122570444443573488190110085378718901373819199858084059263970478619855340342256369969409953255950308404449323127737337218673680635027380797492313686605451797924039013177717927059763005745895434138329893240708091917143774979092438616887530042888569805437126447985800961056234226279087305753800133956002480968954368376285486520949512019194100697102514129813062454759959568320152682605402961336694453276533997306096433757494836677641093639483033109759890067073785440992034842132522745731384290717735147258505225099190180022334125706191885003320767160958812027224991645378114516410392306189333007382345264439663757981889961258727503782358385397410709026344777253809242526395651495689170653046605423406002374557405016742060039165516407724135997386114357192102919643505534044211973076318311316085803102052593758152929341224316262166031854778093335332413199856280974382437752443368391656617977018399631058613906805137179540328375160730366982351013799417635172574634727692123650584967299042178162681414921753321156418769610337312785792844042829620251506034248340291658412562217158614313525549034405075101372674948623199531268550062286318693257141211845956505999785244917924868152992039763275743580284575772071989106223667928751600364225730410046544008744316423850066113012624762887769159946295301296852043662455328711510019605956598011835782856145169401138473080706384012708634898935099095502809045851631635264046650625631098729334693380537785716095429251812890544048791488647236037058973708503594924654122770803107348324)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [675200641972984989284745401240467376583309,85080409446566175342656931329540633256,696978713942881193163225410263440180163242,143571390723706983691033610798794289837,5419275427980248561620649085857259182205267615392194507545,2476107376105762890976389378842,1862021415593724234675228914459,2476175091301586310109243388700,166173459780890634394043350048433976095,146890403874655308407088606054854472497,15253649722360938671041627298870069,5419299374320360545004152243816422945407877789685863559994,44394924994361047438895748914896571173728272752932552335045458,309521907561303985727091570,605611567831868535036008148699592690417246143145771672422046249849,1584744611001624076851811726202,288967364398536516628853627,278081128271184132114953084,89891718135966761233249046191281608383354763162500,3370357033695062295143236590682611462348761997699616779420992753382289,559996614620837026486210913888192708267418511793612450392784640339630617738655087517879855642890377245695]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 22610089295838064779998839397451911647130691253606395389296297503172483199315724816958062398812173730247150844540012853751622111589047472278394629801358759663226565387402911213821099875765230164181491113885277304619062544000143476757777898692892585123735734309578407799260036314262137524410179011822453388307228811285405619833626696144884459620639472608561429397339012062027568542389045808680385337383236847608604962599342514282184749552800202370115755965811777021311321881797383959113378946852840957651968764054240220970486399232134566446178699074140377690448417511695693323849117313927303623756866819783554236225988155490587572691226930968323038953187877842119446977780104335136870444339312495165805584973760915468363649200368870363351518089646872469297012164608194203583383062525307075656611976652386078463746527546944533069994435869430522270802549122242268354406585575172894068033326748980675288313206967495650819297465229219164217888114182154842412780138016553505921272308058929845845233040847255741402217134716730443343668266541246252416273368496277191388829682214950343615133602076568073253031860718427449774986969628527278092767665577495766630938563594106322709141870865256780049603897596552490916587886687093012325853028404812386191553457032894706700108807094308270339611607546425400503615957987585608970539871199674263550087486662463662960819932024048151932629160747782821933483635921611629871165018620903527173977968670821867889965288715502973002924601245954084196549379825006456653192114737918376639484390079456814310024458453670271975323659786278550815465640835440624567675959521721028649142954455364629177010008741878550493788846942892217248376637218136454701913831257880355155338934826815196003117472956702070777396260939525642139385161039829794284060642096200730634023448995558727301365258651734654979440445818558111125020526200223904313088041393207264101774594740140888646390132386690337569120777330516332726022767912172287942892291107767643468065264804848699903060586566473331309600159625722187030052456239843225781557589213733088022142321959938311475129305026245123848747458744648012861769332500630286248963193950634351011175493036488941794971133459723407409806967907415912005467035164195427624530141687370109674530969470286558695161144951443487373646294207577168384599342492371652641093603566454456542780901437353544121788226983130724019409543705138121102228716563947053574848649816149203348388595129091830694579187906176862020549123008063142604050274795326615708288401009196140157054381789501838348969020379485623842833540656640402338363612940368101874529201140461268452481440327564710666368827206266178023120950380812414538629800833743795363092557089900811063494466057598677459647389590480257408770177720084000482359639333728935923121515694556082975133656175377893082293)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [85080409585234804917150802399112737833,1290435816017202520108163290028941621212203,2535528505667036210634339333164,20365975771641299059039754670257208,16876549540894263308899413710615609,182566542401393464967967802,2416744297862549735053052785725,261155131941134673973359680,250273620558495683493508250,18986494603093320319665847245747355,2535528504485741876639500743909,20771524928510009045533165497103591,309521906696472113339315527,309521907741557922521396552,26122913731888301880650,80753496706191428923706575852609875576455967159702,302263924560206647998690712,45311948054877740670884620946822585071399067596193,45311948054877740670884618528675761894969669989824,2416724941175538743136236746214,93907011442169555187539739347056422753359360046571,696982703249649497592664461605806483158509,51427829339857396619037865474374151745902794443151402557257215]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 31379081508492882232681487824902612579214150924552978869004356385064824650076001154433675822135399195155518538665364161549598156407556654132062172472148691318660913075286453819484798014946657020402374674591405621462649417462705327919232694269812074413070619385306555043982878426470985208576056275121994804873297418237448424431694958978645977022573051216381407441207175305405715233526111134004770056613347311609658447138428137786877538900419357114174774442963452748365353057334949203839871579941704427583808015822898080736337472027292669787146424051610953980822474641211484702503331518447858656561772897239353992795403967851431836684460781797754695833668167691988974367171534759961069788468571819830961828939189402058585681830341208407120734411505066752976710934584571493173418101876826258857067297704513223932519475532672930333433634946940248822225574091466388952330033073624988191029494596764419428756009106110020379253285067028877518829249871617775484230727294393867798465650861000621289619986371602355641736276094031478348932305879466753654612472675989373035848484433686879044529320406986657051949686948427907854192657964163192843216875611023167469640039600705818258570869380124118451952039570972089470042652929181112697757444619096921408019275420360431429921358405243964773365044419251612084110314363067399892965023899427825680712588290827045880383991212074672207739357538828215677567572649926304492466417468464337203894359175806366821532336266673467463195895649744777678703385188188506720976402350692732656563394222275225333844669587160756714946945269264412805437439123537214248385268647388007382980178481228438857643574508161397519127393721992396014828425463138104985317427109652336389044003105002858562511652314141759527804726046242313986850448130382332108236618171426393239852685204038249482275336911540325556059357191630799552071323963150102631340454900666284748644347438814042054270336918536550951177968175831207826784554277752310145572756773334081213093045529618207240356608506063538942403766582577181837893312821033162784765549959705764832811747569747113784212864880412958962340873670742571215313904113086387601603845140464233215909242612576355223910329061573604370903880235994052725335734346090323897207828030903450057726303673114231219791746953178587812908031079500018370246887933180328003370501801789281135988083076366303832210344471569562968676722381288600458935060960149740863925214864371546182144421925925276787124938919942778619273665667448888764762572288545753277105546929488002766808080291543866675797526644812004530426922672103040434327951324501603171059936671429039938753769653476916628596628723519123445588264054206369875312752231125459495013753497845890082030409306374801673602425318942000699232592291753944279293068822139009038604424509453822683388884134528803572440919667401108109598763080985898442420767774049718597947773989105)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [45311948054877740833173621635162813350495578633770,19482031767178800018992,227297536119247087384540722,1485687639667030414713298892340,2139353838155034767613926061621,7136962666828560528196667350650777730907125307,1465880602580131108274844874302,16771336503528364846031643914741271408909497923,2139414284444898456829077337671,506845536784094684314849192966126035142236213084303652401591760460,82421953375765762050191885695827326541,1862077030608663110708699838031,1862074615857860480610784917072,170158709047117440191325819968521385555,233955243335930953367348563525986170456,33913100087572523981766689873868378,1916577303738237712725997750368848821892699,1862084287410189730055487108701,2060145019929407421476946589278,17850540996659252407963183596746336,28272465020081200243144491605865990665130252932973190031499236828057319019,146231631844632595875175642670782002797,23081529391829347881086248829114169491550582687317833703509405809617548946,1393962747637243261255917841398660347639444,1214273716805753064185319942016451041310367,282921554708838226303334048,19229903306032594525466783772096167,10385792148212051789628420804621992,80427056746302973590760540080161863380,204066872399946500602027353177913006285372988082055902446143813462,93546676540340724245679851678708480390840759203675,309521907597407550073157468,36453720791757076969311,27747218061667197400928,20771009875323865203289469905418094,2367161405736433252528250468208,30506011840789780536712614140753778,137388290844547119432824893310978871421217138423676,18012364437589522808855196717823870,309521317247553995839911808,658863765047480833564429114803056401856386,309521907597321788165470084,29856974733472189069180194777511813,236611995357477056886263443175060715398,28558900489821163023976308568274823,93546988576486451360677639717275388709477689374601,93547256490364370028827744834914801597605082871690,34643504541972847946087474830391179,51428000841637747607205160534297726508658134549051010265692049,2535603468218554270910697518994,275159607076763946997125635692680591254,30587141450186330066371033696876442,1671715818499420896659192335811450643047716273501303100565318946404308,2198774960039219646396269213654,28381652693821297714828375298018956449327999169399794809708120705975072759,579269032226904130872746353542971459624345664050689053694276188159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 179476786261465927332001325572373195661264037270280407995794145284175390083893906302767585998320154393271877296399692035311718277576227163671821996265081818230527908378587680991067105650828807098797001085894534606878255685145555832226308853141699611716484963100281987763974321686871785388007569572307258987196467656421987008207269963576036058235394080498269197336499186474170363413934722793397989495258147040507803514050927760582543864427088760460591570740671496011579524959112610904816179319520835903637555453798127562276825177639953303199861507979829977397605815059462002826304421909938176716937978417225373155256445454476567657602389063641431142386588390900427730302533823958402134884488170171177177486702821528161289868275260378234336400890272562133156672168862974858074765477380948344530755736419862204152543939380971029107008723629316992471337153531084399050911096006485541724956749716153188293301912131087925557328682895167869853659791936101138535306369203567036156707363017947050386380529424184868121851110369386680336292576484782800928032360675648179897961508979186323642722162794514436370844898753940971519458022383243278285343549632138417124391844643933583880268218607362014198757498742472627109467041601287710358374954197227567748890333615063461917054693336592570477197348259302305596712605175208276880323032636032977835634424925830182534021053662923747794391398802308074755267188913219713695049421720504090486433025431515220883639935457332190946982228306741000898968150342369235912767776287508157157002830765864109046870504341662487644778416884982202445690180752167018191312444812232558817177043811238846229488373236843029625708282122045110137130580360145718223990114074110175267938682692039159316292672499480803632500424988407697531383105673353247691192790807626968916272023624011109598233395289953727913179451533932354136342619130730470625233708458657371873601310838012973089046662840707131111445495428919686004494755844727303468192221859893964668846008942007443607717123486857815970214348616210956964417015676003955662401735396997028309295205624532870160314663474328011248413752853422257242786837904507114521430020571658379370243415533854722301698495753560604265208664929497268232198235888024372597665239482027653925722452792543843412047505420065777411963832965930427021713296371661830790762563098726931151652690802048495781414693013427008998281426099780639508011041087600319035441150793267858059678513715120024374166594827007260167492191256174544902826777518990564328605648247073695344070709421855716548845589905772979504434411222655336032518242503108332380263715874913651707105099530808194756117213434478272075149759770698985544591234942258364539616843468578996145935939786551011348780958187513246394902113635214277541186910808825423462354746895575003456029919573497814129716841917614214436455346845252343996233098132480381910612809025878982766192434333541428990983191352025784724385094520992338294838437218742115378178704)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [341072159919317604138189873556738921956148788499536565769955190146042562131990,20771663541514236550072381660641340,170161467454786049934808116672653572163,20771663597138697861373962836719793,34536322565486463105206,3644784427818549212905823811786,295012731600537790536890572,103975590020780489202350342,178940502614059584221755656,20771663611641675229852597520709986,11151712076953426178616785884384918095436233159,24910506881764842520046119924982463613360017110316811670403530,3050424500902124420003460168152,11171443028773313274398654997282691919558577363848309240260640509568239979261413439999]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 27398449860463810755414277640286355930610419635592220117166563380943017111035179090482232718469566032449524587781004886260080666811477113420107907592221183084462875248481814800378808905065911983704529149044196481799478441379296567419893287768032740345868665700674240566251734037045013099768157879699701065495724632768044957709052674472670367608001744274547752856795241825863301206878476620706701193451832653477921463829085987107489686417944927704802787585655333717422022284508295355955770585881574380172112692522080943435718436210088488799772605985250767112801670025319313245599396089295560948600650691758084477201055270402272080597792927664437653914055300405035643428585072743104593720878049668350161601078779293726770856729124273807428256878259056547092174407115019506232113999686885155497253411052410617250126802845453970913153035153936858240056784623372463810411376960687879105673099977816776955414297521664951829961899087203821536844346815234538711388411220244380892534423576863188235864027061312683892833579191163866134153829828542190356064159460412330309397631920869807137508372741502143363006038749334615121966572184295999739914542182584241338267842319796915841817765874009546804926528204312709794631452148370997111406294621487878834991752935804219883204146519763569969867857104217316921510407777489072781043797985236335198511246064288814619171566873722914232666739735635312081623231593663326663671817461554219758320492914868764424210117874890928414062193967286619316096785414530843838429965025590152155267552442990010696436742695219543141775357973195392432650357226618790379111377068297856651578340729057580167606302979806254050292772958477995934112069910109056081310359973570726619471884049769160562325685294683600986398251554397470124814350360895310578787880043642509554772653631553143492107014376830044735880900455082788203497525770235970430349089690712036868976469684775881663608767471530181021565790050200318656778228381320474057903570899345111650195661120373524621310990799675207180413417697913940610136324611035332093016470692618805441289484005544748948409608521351536064836601761950908632075182548455405273409627517310093979050348675535701964907066786678649203373271291304219793484358292880075415262765648059756135406137565342744690621876981548380239174237190642991503496117751509781173941362801611477975588575006113137941615354419871978034356862576145855157365574706399522652957187810523535030169646306125405002576146691420545147295566886968396236405169956946220650013285678161125727148704745974883128049225829035986531828972139345791025545890185093104732169235427666465534659356837114900791184139994383652098077888550314992342083699190049404249063897375509968604839809759243350250786337677948810693111572120704875770949123199526240449122360781227357370986615839727846630630016986072)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696978715322273232442685178436080498784874,36454765969963087641231,162184964378315543928678748691175357073,28964152526570973050110250131798674,2476148492572930182280358279827,10304662541237633958188501883730585,2179035620733156281831045216953,3050430553942991833956418370359,29074789135630457387832,30507051718885703751330304679918396,3549146580727151422,2178967913803419855137935211327,1393962748367875472442148667154574142258041,866419994671994,297430876496002036545895293,3040833359590122634825460050209225207859849065225533930468,9679155044045136116434819746128889754409286638,17850590534816694935412564659420147,20771544757308350255089959535918070,19797969284462346526698982211894263,298631539093010370434972664,170161224363048968507995225404590799865,284130922385447976535473148,34388009956583444462590,3535696996301993487763917388799]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 13684341370484297624480403167689599043216232647099654793964854951431681877523746366451487498340260180017853972172490762068934638571935378618037924735820264535361780715616123595813570279614861767170878081274141874510673163783458531003082817993778368756012343754100409017743707879127532022043395603966818156324998175976343275511697963768876398096775566281182275265467981518869009156707778426822527515570041142945633819353971418202631377297035972584854175736249069416576432877993980319900031886330450863090244201079947844345241538809405253994338977849165498269624013306561720947533629708991940556335811873319010469275958450371539822490906927542041153409326345755044295938181091263361905843746843932270383178116189479482149726664261969793648803424309877261980223159287928302406352647473621103690464729614251474872159059650201752458023691722628089298077311184788688321380961237578921560267655183802121069496558796695871654369952623472503660989681612434797409893317477308940146275215644285601828027934324239869736779505098506047475770757107760373173771727824294903694492060603601192232359532167304940860081437886768030321742034073579934367665744261102002659034232501673828516848972288928300318666898723270636958019540158824773761474455084873467450118601244102223842638489409340549153678581860373401112448899678715929748000732044346429116806887287199180486470554250403099097722753015562854115899964324925239736323548227579995242404228231379394725439032901392021058992280034921513203595892206152113376926952821335541995855675417183206981235114266786351460943384108125086215256398854458948942860115764681552961804299115889243162090933311135749753593773422808907434223426636350844571378662591798900527121041410220429763249099271602144756387303726246121222550775455095331547533175074107128127671614037271506683373391103228396550507376476302476741969817549372390596267796688194892872700725332442706317341325372685702756632517096898266591891664656253309903615798147553035041883166268382541539466976209769933495911610242141597741174019044610357228605185752784878398057618979804505579766370917946685937825776863603431959625114248647051979687838361886253183683644629955627728366715500458332160969174463838836690314633083335712548532755586668434277598046561514294211752644607357925076959592922573666945511929527794762564009289640826029414163748646344994673260322771257363035976061851883484341959546257241938209805183060687653784110971835599069908471135322167828827275643990689889037695065759673813392853361473869409332521524751555839840770796475223186922364252255396526614926759282674999679659726981483615200708924649606118434932612533036120765427107821420392761567099560129347005571678055642623223484528510667003987164789757271570832722540139629316418974721012003676224999771095815932174674957022475337901147837712143770053831698526834227975607978140208478034628)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [5174360963117194666684139023187884317865032704,20771544740387521481586836091714562,3486193907448872413047189715971,17525230080368059555772479591758853,19482031696802539781126,2416724948111604731999782222867,9813351539135125731022756684537541869683162142,253901430926938898808388640,2925401064783492140138802243263356238806787976855908079331053926497317,371195478465558464868572569406123424436007856492395559,2535569614457565370476894108712,2179025949326851566382954331178,1584742191379025358923307433022,20771524916418241695876078283930689,156864157677276160919544403385244990533,1393934830117289168279579051821067371822153,675200641973084064387606015808607282019402,285335421148453955318234188,1132582019070772789593884838958237592599630,295012731672595384574819407,170159196122078928687156436324649286740,2367161403964789185943174790229,170159196300359219305725800727160962137,2416681425307079708164027464794,37782931523471180512348,25476598186909184902532839894760541,1339510256959229231974047556741453926677599,23041728506159402168703226862943328,1822441188097977417226865097825,1267796893830737765706001857634,18824235340775347997534425465764969,265995558306801545015475308,19797771170528532677318195191364718,23041728506159402222755220095024241,18824215495042599661584784279747702,2139398573428091102713608944760,2139382853850444941256790129787,17525824338735171113240961443445894,17526081856871222749514195301317767,2297877869816926798284115688584,19797771156017880778713777266506889,261155132445660990427249804,295005056259517751550950542,261158970233154638063090832,3486291835015143842081210907793,5174360963117194696409209141979780315047672980,1951196625802976387225718537365,2139382853850444818098602654872,34977260815278487682202,146232685915870199928603927332455759037,2535567191292615268062612569282,649561119864279467171774651913153512460696988311928026,3549230175824264411,4961137059211656746005995642403060337749610711725187614988209492901105,9813019423545010914902755981642587476031519987,5983569022246630793257125902166912463904168416462330543357,1239246705438787189162020817028428861338761362664144238,170156112898653110829707751485248290162,122299199174824433728322950517154921850,18596551996449538063743,79294671174635184554900526850776927645054173789570,2535528505667036179848013299075,5321375304514197614611138025885046600402365857468091514301,67234695780212205359538136200732177225581545143770,706465051578386835981092824488376211511137229798522341,93547256435940465460464673011314141967551379291623,3329918759600996014551090675868513909976472469817368362081255109967350,921982107412306503128706669415504795846454306113469951]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1042511304793417159931087774177406629446309506189995806429391434073712865748358572464104932624537614163035958603682087707306901041959384828977425883778565170842194081341010250690389173766728892234392484225042969352702892836362138971868178172570366233181132365159145756172543642789454603489619184386370835039341220041468128136602972038166546297387225192089853735043764793249655804577354377311095488180882330659340982495639923682544529945622788450977857166800623721738738171772641596993071233599439084914447784319947945157300349783677266640967133382354798575082859005721603668804462732635881094779333534002095515492000906472597638096337282933965576419473864315777373964897888241169767098540389666269420051579082645305644263635080980115417731141449428926944852925799086912291774704239299952255861760107998253648314893641196600894490710051890202613675473953406614970110546436953019209021717339371805397793633637066795851156469142133161442556009640029274532503239412917118691213458700921622642401082652995134147131622567602227079079944261086170102823895313104303660002919094046670897938646621621220891721344578109981391725958660920396143991381631978593372571400183800087974742004286378560552467161205810820395523293962529906469141115228573570471132108443423046978959344681660560400960526590897841056111867748766775855655224875283207470946324645911488957809158520552193183125218374533218404535810285982623100779859763966942901674612633289708498420000324938960270650448392423506168622536908594064811651122766689705036912218782914991155633349990959090954092513267998699881423409808418038499365778163939111436992079014935106293758501588268211907062241763305955992198611587941496387614235624578636649539955500057245382747232377476905638468869005463951653779363062573564905847810221168923395831969227540989709442253576553583752022712379760441215910815945524450395249740738330838832181508475023842052144648042481732272072686359483896149627700623913735302942152947554888736611168560920337006136299846760948047269599482199320009326828778175373208640184593711719691372331191132989174790341088719235197678057274114190629579698549031378118000745775157190238128021443093432010688713193630581192507639086528295183549251309746351298210620956876985457582452248975885649565818780106984309777355994528539943573645357678950219078060174893692892924316239888863506984472083231711036387235906814326514989456426093595421287371608332415057106921443688552682571940901389863385154652028960159544635362353705842995755088234711041431925502243701048930827509527441605803532990982766112758273097113862280854120701289522854665999064235089456187830176481927002043166021306918082181791052321190343185801729117538113367133564134374678275524502176551983736093128328130820586649284529644477952309645445197154396267333001028698715026018446484131824097643067248908914813238576972253097690327055906245495581807728487269327786631207446954566865031058260059835622156273912351641026198723980186770221596046177317731837858374782068469)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [7552802586631963360592577510343644402025003284406655925769,2535603466890064579184571399693,8519570752193504854072879817168342402716220956,357111451603601873788063274664348071949973073395518453114728496839,86602358093951605653134803495527267690656843611856,166172729059495779901203433767468187347,2925457011134898401393219755696454462916893293315079585163454420500289,3451235209911001270266339951540423461234678302851716621668905772531541,6277835138839203726278978996409780940882912530005119090521,766328158554241283230556749042980238543408774611877724,691493651210394095753196058898221255507813,5174322840856977451371709639765039052998983528,388383270836068796531736817271517388766637067270421688594545131404,231608585853851900644783267185554373255077475966814580170870099007976814460852,127329077245594401033949302410963355327975841445887180186168213158397527296583629676494815,85080409585220295445897991634620661731,24297072597713919430174732856598287010897546504156472149151675570148491261,12549966915836142643404022636431469285097883029367741579516235256882431698847448267122763866324991]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 860658725568604737125128800528994662236102834111873824599201064849848964182386404076654864256651575436935614760828549152683410599795491045528576706307796023243955718580305671984183196319476635294946701019141432161243125582765355857164659396949859605780300449659351106173800610029441287657821998058185182949048021204709714559157617476678057976178886620919374393952291686743845796394323253884483662363938883755734803675110039755131022904250267613731197014816254097030564201344398787332245672547072039890557227861829144852725485796863805244984458647832184800211632432517452844958776986382857308933460960010568337367696309970219393725088304045689957735421113840532234978229970014178283184061806939370506261425613641586415592888549970466669676155929544543922748299275256238987871909204950817586225275883431704479145936194941110048325628300829100998367038291138050326469868485263431811148349622175058924564740439474510067734220933140522059932984284766235204821180084352641856272189659921204298465769490012153412100962245862485031362818115936447210721885590219238965578941068949761602129052743336441005585106796403262096136923998797729316924601585689140924500922296360510941982461455253843946344355229695681086135358199919284530186581298593019388929609660377559346013568687903604854698337065415292685154466812326052737589689602765150904549860928735613459901868181325014090513397284426720402853004523962780713517562679455064689899740701316442613921135015972446141751041275366191063000736426076423214760970314180498224635472654852894164241970203933609187702489435960072498555029106687536987323608387110623727591320373543377375095726495835718530085564640285108859223365714722902051248437850982665468995637027811597922760824001738050265719383723773846989186734298145206398207729728836723178386386450684321243809246610981126724182313316423209425772689897567983947897402903828820313611053893746236557932476299929674827052613969157716481715334977053575140964258461440186949623927409695061919364143905963827312101542474524730143486992156808797350760298934036534977699490706072426861245232695946569770291331974669024747777253042160529085268269206196478130420643359215361780440275146140077783068397639740804918887841578820373271058954398285605597603835403510777767346309310332427115899162838281529949691550286707663920397328630827093088759504491411819827439722818863619342334992645150900604480673211505536826965880395136632976465475690428697494649190197826225782613461724323161187976661519934143175711746908009417476266771954011086672224981316266830955378904188386535938044671070110000937522360421736374109127527181137647923681385698911715303183803400819870475491638487426726093537336251478508217609105013059179840936429194250417631965817554251086025590943783023271492457934419648378409082249916932562942)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [146230333166227051814705042394221920283,43592706488592898866433199579960859941717038570882174908776514,43592706488592898866460426156998522373541727250897897206726819,6277850110828645832167466715178356843660597508222447567089,6277850114117916709369285306512331933640334888129493647604,40641634683738752680204756726182698270090081181794041736800831734016655657,188763438184444053616819042146467856683,10223562592830312496579972298195246,43592706494580306858894442707319956741399063820296128368361837,1197916230842007854239265490345610922344822,194655800579525373507682689,2480524097367145589919819895400320883199899251969176905730476141756831,93546988228035311682113902518280888003617778090411,20284756968898734161355306425991674,35126762262324089995773,43592706488592898866433193596974535509774901784294409545859583]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 27129427455250588844791325374149324098433324195327142628263480882311332300301012966209153978093539157189657673473378788213021521276631218965549754102825245075056595178294024955711734695249146613282901277413937725894415036864799794048566756500211210169569747003902042990745978078027864498862741070643634969331226800728764535409586363156894909125581310686054742905878863139669784578944161995962733470994976565578230278570226715919598960414966749718199958406067032218251359970561285647959234660128686159691748716047619630373417107752634229588136159032654524070225476932631363876327338568989880086262695419131219019635975358091695375823540936157029689695463613096132094725596323251627687218717443339418499936334439045867051129449005380234780877876792768082366708885523508323158588548561849267138474125696364167095065012868763356083724883093515871833952777950823687993758789135032562969473765383127178912103558125352909937499866391516499421248647197007837425091384912568275153201275496825133929494568737624812742096941063276194099323709236690713235314492910815936908772311568767147684062073145581038717684521061499920185570514086116677700944584815068520470223256004060557144355649176852221242468296217824557046682402220219838961954023223201405571820945631533744332870777119059452570060169707620507597722011472956227186429482821801499910740858243505745650566348119611297892179630936809245962306165936176234163883799852112544997207358477587432073012139325502987874608780305509444498072147821089509755200727644715359258801091176139083632921211814407649191489413664659972794247109572313828876107079662841047447667965413735146580635233009334905587868754658813406684560037194488518338253113188572999754736627071688723869228619068792323431317326169640510952777758995840268018455421170779026524015701518721369190591144146434968117733501455445845698094400056929873589338239379714301303347405683480996543519577274779203591396224497825645182686319318766987538808029012296623056134282231101858817359207856877424007417783162581009694120039292906349858423315217536763657452549467199794182658505767480083004320480888763512933892774804591114858056358425097044320200132023352780317730941295832852821052610081374842302645520818448214815496687444460269493386532206936910055488931135867350224832669506168198380741555590393644659234556647465566787032820584093449245557799536245087195509982851448377536849761319629914931672590675004232064918366380680072911924309344722788993446515148733314105579168892356578863190015805865511647914404779940967486897670598408400976592922703432149789388148798537869507854971596574475658667582106877953128922844556898957248773664137522181411522169239087754718791978952189866647481426643633559950600226681103233993178586279250343269907308617346763349387450458444290154858651587452)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [295012730663685696769376771,1862084285050087471287615635972,5321375303783312849906395702755680604220515004676837622368,34536232504480978453114,3289475542161956329125579895937813429339625215440843487904751539602056,3733749273570877078898041569929,5397422868256819770357688302587926526751818378,10571228424747354662625285058721382733783384717,2535567187750624259524866097809,2535567194687464722361937248915,1197900280106058415905830371233987328361118,6964426074627159008994688312701836283551032114879773950626,357099399445586470241360149804097915366528915425407213514862510903,20771366446794585816978292242793279,9813509430153377066290143241077309023128961856,730409567712768916040561104438254665990005277121856335,85080409535697858171204295729114792800,32468539656637070853023,20771663601974991489778396503753640,1393962747394131663924301275388833687421867,309520136421534974927127468,357099399445583473066877393454938409159858222508004654111200003059,210650096445831579760157375156994310358786226736358570872686134270,25714123101290127290854004845746412363241680906292992338445311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 276345563851411424789758225366845353018343238504047510808347986386991037122545715109558494452662052906391238731841467373235167606191627050758261071599129469365022105783721138896830779183614192689816036061405079305870839121751216451100461367507263185778944352906378843361550287486187103047844100150532752556460565112650229006283361845581746542311906464047453399898470836788455325174101003688237258988552149311886365513491564133147981632371203607958532352063353235036064226198729000340765652849133116675938733201474246583944743444143016566778217707373371384101365215882765888788120097323994433807103979503599370037169774245071416157320003572282384608983479928248206203584330564046644734515334050367986360410219106566575355366694292848990469208134832779740496468654951890445270907733638259149104134089499002518012299941751694515867725407778952725369180500273122636309756511242647976344510655297928164562739875632646778790515474498929973064854844619073228239244939021466787246369326316878495760447456322448609309695580484955985364110254810784138775474892586820160660958166571201835051804538107032816559180787866133169873175656547029175089469959047330789085684941720194893745801181744110098492970726143755871436594793480072376116066209962343851395930323738802463698410681703663505311179925626872469138797014883151939105759085192470399699270254549753985180810016611496341992995139502334786471932332077815093023390898221110085853102569031212247846928077672956104903543556102731755562522997551972024309463162927338431824772795987777066708527476791321352160600973043887852157318543269164821148174297157881892977299072426681368758834940280826308599124137990205189416104647340850263929378035664187483426076945682935434113547361612208109688649930022606730831921808419679299941253832375486121304530025154509291679389617918956807906881895545952353445895645998194636033871316025950778795140842709940534888123741212423999781016706488190646447474447613155244701138748409418404390413475634280735010529157420375115860968645119679371768036471468293506214009405651762966447979696801657309087503058077488120852013599009871257970463441365726900518247912092715899572785682808741657146023356424008991513434282372517272334715548352621140498344668422985434402594690415646928789538697818968943208773347197736878687388002071034986311840882729039330718921628850683239767417644659602508832444623768307129866020778419135688821674320876183540336523276123910433621113429898037338297281206492859386815962109891284489575296773906822886346670207673383593889043499171002311071376709322102496382146693431347518213922655649873630467716783514027885163460789150742100046808419008520147523898246620404683967564567353590762787068168410127168639403847665960504462304574793995621064317320690853884252844572190953323140028824544807229797364442894810871030499014)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [15254035992299359008612283017774176,19481311094466365244513,5321195713364831674685049937623018454524811299192869897327,144231298816268810742889525373228205175,144231542205185259799261282044122285315,43591235283884701302109056817742998535551327084079347050628402,249914092160051262300564501499555366195,766339124098629149746686905576521884358236611384329525,43591284332730975321572637050933340022852503594389023163041246,37045277922313553987039,20771604178434959040322799882225123,2925465238657685010422432158003331056395447030390803147489619118015996,691163342075891877601541798142042658047643011836237870733044893183]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 2356197571613609430844518853907248922830985155667966856592448495852178600494280153565283910649370432696295187009549978946092009669312209580221725969482958012110878966337281096477590385675172817085877589277334512626272259182073963623110197192736750384270302218364297214335644701694411890834178371440619150390884820827095300188202373597131401472661126914857700697879275715164846585075564051579640255606933867235348052777452247910159029098524712110975186585395923776046062330590729858089095470836797067345070904023111217963004366723816193221970594020594849471640900875215978804472253741366324774667392582201033888126560065977139307764986295581924175279611336199275569560406783401904026088086730431740021524742681019313742086548750016165092894110688318047988453185719715668579933368267334981274528041388616675654180346016166080737436689316447147459180365537072220921212426426173045135536113734984290292584214191524168882601613706125288997101522343353059501100582969012741380296022272037243950693112534943108344603764964760047345166505009523630410933438506231250149842085364670497283630759284919266040895365408730270876313073566540541328059603968894177812240063149099140468415613582906006303306617854337466366803099528344703408254461081935787876283220826981670592860179292523018431989583663132267236452431670107111207813364672019264134243786657290786650469682309588516117348537424642884155716245798989721677620250297937462791815118627688574068546996768025647743471697518252388966231449225734996300132714233402100469865838465782835514120213910947866155568049867413965639795709809656869271951955291778918705720424461306104061172834121578755760920448055428302640697146775624358231539115927087242387552587394092433412856170803399138527088976859709977341845618796791552137326869595378390707370504178592112412271856100256151631840876277084019117124862482250267716683166458763485956501473293524986269358660671554662127740709818201158155910332425513934503234837930795630476290921507686504623548075663627283656965999506880468758972917110050853829271283986424055206403868838904758042804185329406016023519334304236152481005929391368626642562028802867680493372637074917949999719180715149779981152291685833200343758183790338803410319679086540287254719480687661566805418771930023227022794266872849730374615929921044108988063296710856500037128735404728346940045243091646078431745682406751019041918080987918936454481760806828967184892399897477223779418677922930612898817742703911203169180374454313009292997336809695774847133029893104886551503242149699090976696344356587684500174531360575460398181478249492874173079461862849264328073980710379188061839791928469713592903589706383505940085906359803909887704824351206644578213023670588561433377533753297529645785187383761760173942437069551990017661)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [84415795379338193840325076679113229892,5321195713364831674685049450835279609096272192666830259877,287123064924724095604334960205500663523,1941288267277288304173486982884,691536191536732627039941677308413400139530,28884498559839123862979032716592911,5321195713364831674691032437159711551233058780432193177361,5321201700772824135934159796256511233258308194385652762529,5321195713364876363297703114153596016912215000868708304809,6277751295410284869264828125533207832070208643464389871575,112541291138957270545374956849781252175492966664152,2476162995254988474420257277915,2416739460829880829690985596892,3289475547987842511027045760029064080317036699294990280582076171438079]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 25197190373588611372224465825489857182349782001136369604395057133233877415831173421026415268698012718536773080195250120968858626149895784012910382274466623662345134466211168006277551075199644731355080478302640035623389874827239764727301066377080152857629867016013644737800154579410176229807224849955777214186231180086922540648468729230353921192316170527284132130498328235923871838901497201690552008747676902519949425195134928519487691230207869196665948205053505185531624875578190579169247438357999236091925321960815093856702787891701979054933903276802888863164757838796650911671309272825949471862556041087376752586829092470656048386358346120903520356070985874069035167206669640698566953981810448182828023804100735867251945895807922150231505057744262229865227669497093532666123118612524597118185305932704457015881603155672097034894479995283595484952158978280786917499403779059746079891553523241960758664102678471022380975756706567292871953239070306604860035524691195019671985872257243106887315227531094708775268105023284809969902093106000099688491625989845055228462365145937095379376189165895487148914557695614407684661500944892708639520185383837659036035229667707178466865825502705335049710768542879827469113457870650269801081529438205720366786659319069885164655651726043821591385325379515215977125020332471328518191553154945574297575986810692903352187553108846658818422616045259177263924787656987064643654913629460809894759127103374323591052895631484989657284964521354272858263568866268596806038880272575175013245215857037667897455957152300331284013212837372595037025141853579879227599592747060815270286569163747000615789849052056871207362106043125919287339275552029112505665898920927819870897030457748026050708636999118013051309947087134459305691265529972639268665376439174641383521645466705054785772541971937356504658229916576347794492456280926808954556624953356531696531227280220796434214529494690167036226724762825999420212440956180788099825799383865683900467751739756982143572026065385592896311468290364876368738294440632042390418392116477806062567086946498851267043633692223863180036994429123736072072000128430709601662456774708008880921375930029274635404125408246146135601901641728821355249954623367017601600573976648210947460430248275850808960302821188971991104601623218317315483259753243121105627043063136760548158108838403205958244501628433524845379188753559061470309019413293986504463931656299813900477189842465098004216684767666288338920075269281347112125527420376322087212454882446612469549133351104778439682169221839916852884866522377546163831953040892756055905248195633907201528964670652735279515286313501904309571379301098618772222941531942552176417657528631036963705503948851272080106742993470454818346755156778703994139663613299151697067709217921)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [649560023604105429038702325541415967853199000355358778,1198462580962195445604309551164,261155132878006552507336772,36454045292853947484229,2416720112407803767952223389918,2535528505666423584736447842652,3089882205864097496915296666092168283175927137293545130445,66718356832190366075851531112556460834760285816237052776533419600912496317702904420508529632198412799]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 15248275546746393914673105115314639969103916905134404815116272853576382417372456290308983185243991365778836493164339385585959297529006766909873496376819353973087435191404875576641867780229078221096966002311858019637238169741296279618126091124331706315953590075517771610168650685019384206943792343052008124883087144731332117800683789590989480019008003765152987314344264237026920165389236059113392717820814982376067875843960298461093208979099058534988861621152908683703014100509636162362653542606445373102524655367747173257985429920443265215243126659383419696644996159371885405360279597780596215218403518061118252493923147587141016103965094549992095888706052426947379730132731908672238471956021029974268239437727910249526808678967069517809980514899768933846954324223608244816919304713933957272372956779214827005861838610954991929186192666061182818027603322185368601939386000131905387952431566619128177817132144969908688623968164335351350649613984989803395746071991286825489228357776175414004074887974416876537759242957278577749905141855731639396256666755067554062332740769252261016968517066791173580626378335542532844117556940998119277987746853061222408458974587242164899974699469828449126519988605077891793892616416318335391901601237027758668809600893686304673549663218547257954568575328238389205830329152259561425360730121625446331843333146386091377001409010421525523135501077111171204037216084843729958297916603613276648565139963988899131032575381396919262641078736731936790472223737164352782811067517006470533163428390032146528322719916425740022798293618551303792653616202092681225119194689844434855528283398340827357465167899430323275353234546948489507195890188248687388127999691914158052000845946075957329019508623861440725324328017891604774273877321766709787372625175098352585699231316285998357657113892958996053015635639937258260775029878709312768667567639429401937300570967548223168950203241935999836151626820379985224907428014310474421190871624023012302944192802166667632204982140759830694397874571063992596210693728895221570231358158877005322591309326446659281496493005629019368519448837814394593235790138481835954746451319454506410159291619480430905913760084422604332255784138880112386910766992832160755532804917282805692460609822566107101033857727241512347956107188618463696677776904812434962757710029330562746019124834571350989462488784226729689398740857148312766673185064073799676983105325301321105561882194085158391847729964625802404500801571414346972278198616175581614420295481661817737763487790557585205524584309936641640308455041775957711698040904673963957664791024423809411605336323796013146567201368813859767036178427618808232992585135617752086815054846437973828846792688324955460175456884737212203284699037080643395780615752697152899350257120016)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [93547256359714550323128355225456792172783081376300,19797969265108021131307258585827889,78929295961323048859411079594142278494795546249783,1862084279737208899713297304120,2535528505666423584736448105017,658865095573719212306296994030896693791293,20771534832029731627527569276619329,43390417077198601537184350263055468941464489054706098816305913,43391839304896254496895422453108317806465087906683201386203910,170161467098244811510783239547822197545,2030448966096610019133438315462,377182886458019713978917990637747734045962164186008565,102314928117172765154336683786472114406683960822775,83569998812393090375288582449083687809234188728033876267125759]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3704697002884518362542931362049731181854887657943336840227179210060567697000557081406205580018414601283044441363660803564873490698560017690196601283755881888481167086832734154997196174922539031182342412919404101305188397582668679690521362575753870594785632945234296803674251882063432696250256801008404414177141578706539777162441672030813639106708084533045241040302825063009880152116293394941277861432940731129214340554286286346683968668995004625943838329351642231939689976317068110083649658530730130015451430960691630884283844470486778556084490712568752813539877612445255711331147679059386633890070917159697483757781849229894310494582678351655289330342184527642367704843193512943125464396730890432872375128678190464876144593693711081782591006624583014467309348022328817334662159642050759373613366176703662208454721788063005454113780359339583737848247227361114392854673175238917760077465386658145322101423234161124523741053253697193901927195497323956556885344442606019270260821518128850938055279105569651829601884293508225739666913697768951918195789354861491025764328137501013936871309003040778422943006932130082665465497516897938374367682136833518684229812364240219537731640110139298141803190679023939869677780163442865988005085203868370117391328278842248439960036592636918140980242751021136291629709721903767156777593009494480002437947788026085755817307720464056257858618744013786331185228674630247259015547884964485256047069790613032517279555646379019519965022243204177907182788707070127914886597175831803262009876921904874763775951457382978454719715175374532330420581442013099513718573517999308997823395730089808597820837319827923080276126247068833930796906740249496997190482175949538741566298204109488591691047725656134110913567527960525613208172001592626169260562086565318589873117015612977139565499651023500217598195316211821606162759165811546260280552725239429148709741015039657305016031658472852004168009053598267439115395796832175807594157640480277348103307893541867181985211575980083469103950507208099315855887760063778330016040485862690995714051672229429338080705990803108949503656356613620753765921250451201403624659756554329539126026820239383256010110556634210778009938347311247006963330502465457258202088415685571736108859991220958637046497853045715856225964830103056864334026961417365398232244815991239179904721059542853550918133337558453680215541579144053230811373523688911991300142078337546529452949899437649676988900664246945954014781415456340444145852756360845623017765857486623374652652621164898186606560509741567161177258741403750895980704410602537522191440518712865907608889507028692845548715818592870777095038904969694850732976832266651569353815373791930251229532708067424586727722760898468801562971339892653458510881129629584977985837280245277809226141963285971475013090130322963619369)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309521021829408666232441888,2535562356180065053437562866723,2416697142818636353835506486308,20771534851374907582130056791608561,170160169955086836293912956040779615508,11419310148911515955226479741719239709822766359,24910506884759093731837185165090628653481547819849683961007614,251482546378110280455736831]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 72165883885371779144007485818547543095317619233159982533565704743960966936668462574912587755358141712383556949021362962738889993947909734134640745260902068608479765836349608834133192488401569959085458622587134207482305666754322259552142702463884840672572070524159391957301259770182228927720221538830433299506300868229336481129389944823012740645719286566433081091631311376783490347822673473935129638706395981630702659595641180373935502543062574875703235708121992413451456028057325961156515933011163375465646549183909264459665731520531658173715747289017333037853670979669963185942914060955971935278906972747045814479491606340112612235510682873247542513420170881916397467867166139896634944477276678170377755004776822531023848049244570406404609883833623014107474137899202871183462690730136788996613198307689904250441012081971067209413378408758613490488549132457330871681707462261690983788715467459839125582441110650820343494093575391773823316492959007227380497068343475019842678589058055032611437537761798260050804141181602493524154129182424185771985039049187763292603146093288796800810052539109393008131509313248685044327018425251499534768122444427979499568581400207708176724217606483149023469500180236406989163835167765004860776638526230448209843239215832035685912277722332603445096294470397464689902403967106435698334755181422184927399616380681189096850854742119879273037054887874942114292998723864644365592336851524112236795200275626789177241954500023021776612090367345797633470118201923957724331440445007898742457432384330935035472841791092912723730980220885735964805848199663105601768774384229654772136904816788148434065186723383125149282257507993344588946607586267546009211712798928588450402098936710069829998035551436376365091577529446322727731048506006979754029420376560030355207415194839325375341661027744136731407818426176829990341583982202124361109208443308655144812126254407083446748605125729005689399046851209107061130315613440599761640082445596784546789751942283921134107913187919949904451038785419766476624575271429306141038529369016199818368404900377837000412033409672342284879443200172989066230214701836934049497832476957494094662270692431033465083825802846935504172661450460825640926146443387114617100602703740843964370951667409615430284581946591524133491544591297661681321117417366040297271859963150473111194187449216741408725303761816611243630435123970353286490438141016382095332191422225865874977618830157529305100852628678914205879444634332476264696554475745282011963514567936560373006250137544222438854803575916054256953984010391175220004296674054706086742413835878329684881860681924114779600293164964004389189069225506569540883266878216451471020452774326725412896195680015120559219031232385569168508812795599380712036362822474473409493295605569459756470588)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1128483881385618805554069287883048730539691548084817422,3040833359589854944203346488574964301905722078006027111952,696978715322243508581787191930305257688595,380174944614609640102742380302090074218147868640955937,2535528504486444453575875579442,3040833359590078033335062988962942136570877721091393080907,981833884092670251245529605698174134234796659550473810,261151591103100416586174041,309521022099644417903316716,13694696014767141731477140256425765228388255638719075849511026390380728069,17525824338742845138919611322617608,24910506884759094088730788072774755480530522611382938362859326,3109858921119466429900986863423,103776250847603898801158967876255308795156858720067,24910506884759094133332278469836001763601959156679661374820291,24910506932649945473011070798692621264757356032597234009919432,44193837050482188521463019695774194546491134275766761478574040,11419157693101995074845701701293099070716923875,1254941490499392785922647176307832003658871982252186350898265545647744383420389760947626594295,15543100263277279527776002731130557258056333398263511276809127797568107853365643726847]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 654563263575371596503102509857583127949300834386624539523354295251594280131514926419368405878921937498144254374851984616949907965385968827320421013531560402895137893932522326827649774056829836256706874727192973048916955395152679895254419095913078481066482302832648649082533301638203224761250631076058619303499279915868472525753598172950917899562596343154014980070463329032542286010375359470797964826601202229832660252207043166228526688014928563243648812389597326366445443602732485346177384176447419264024665495589182788117558680285978866057720468651728518936423520033558911994222156694113177831629696296454603167528248330625321414085630111405283549332964286984403665713842948943646931775784427022539531408257913062050186262724220826560629205159706167563273953561637706402501247153285216089488233007719794590925006374265804164951792555755139576672812675575745788943876301239502520475798733854722099423525647894280439372079878801538113453935447656727144654153505445705084868637062919016725393839055649340372021172131463256873469570511297122957149828598847996287670834457531943983029615089336843942164733892828456067513901422955937844199168759006130384383448229387926523072178084485679505582686860159832985950160577636231383195018382693263496815383776874344405163008247744612645978064714004815622732405215990562835477832631717661175653176500309555383992453769572058013536324854467073063313337352393414700320130052442540762222904310654831963389721619288116573691219935517408188816816056146846530481103625464140390252471848800639417839203220453454432677497855798685295385464782387011477595405949745481686029760488009801216870536561821016860060361293859305253442826912686141089113329017052618820431915780159897782519737971206603047673614003634494790532936837403431474900951685473171421758665444768816222226115368268264593983183090006200502378618384349439938704848253580930004121336378882079034642196715216115613319844419911975784696062448510998429468110543497679768801306684967482864489332705235343800140008143333704136104744525073778108369537014589451473311396192437485890914870998581194475291039318182707393225591361906562577754964317003474851041198716177351511683046083464067483970819825421491178573426465068760696982060917117885670742917184446888260521384506114158954069001466987745956656367774155593592073946812768304777143544060319622366658698272388036737847263209036882961489498906822504465398110254765232864726346028245772259770092968774075589023306801122688257225227260145319298342350108537430710879443906410143856940777084343496836862022670124719997949350597118697069384712131969712707809656668054169757141125933069632104859682974513401349170221975638853191803363652191977864176468705284040957176002545562947716048533450183710324178075572653036756318104960570836895709838239302316190191321959458932472)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2139382853850480939254598357025,17525230080368059555772479591764012,20284588605422479766244762825150510,45311948054877742293526924976333389788083336138800,309521022099644417903710258,303476393019532904718553139,3496039392091609289092491399222,20771663611645807696890254180503607,1393962747394171297345124245850389884719163,34536322565478410047548,57053166678071041599357818706219815386885985757349018574803011,5709649618637826517262840260381927740719911020,454574999820965605759799413,2925358280258661206003339897811790408629585347357117425641082818023552,2925358280258342446930839792907473800964998017758048554311980400398531,309521022117447692461953224,3451261556866789049636490432619255061366310304459794696694953883488475,14136448234045975865615928782681882102106873549729000048118392853289390309,957874756465781101858724820616612526772784206997016810,114735818401642940202004144123420982787905436864749,362036515719328658842055973547093815139040914672110961264767619328,526605855327645865962447237628963317529129122246933107184084373766,22828686662232363434724721952103965225598593539267199154060412346769563481373691138319,1285060425629296041527755231072219887816979,280501931785632422989287844,93547256446837478030520227552928802510721870942638,2925417519025522707419831076797446760736822025692523879222061345952247,3783299521305050712449117704696,9244581848793877253611766579377432210741857054545142239742,2561405583475830180846226962859806021306909803461666407558139542655487]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 15891763138067678660751099881701697453821798384093059940323348055022084686878575375763690421450073578180326853386710158278361420746773236231916193161805516094980073830733317735930842340552533818976444527856978382795443119964995581038464364388516245187973807318174466348237414403253841601223115565810285890049012682545757323978676969479815029312219555649857069766010847780616985492743375385995916669080145478561238352287930115245725297714140598821645146679672563181522662454214172559829362903271379026606073128389909287592220913901788020164791080666448118825353574977489774654775903247282100058632466421795891638896103688496096619906157787974531172972106786419671643514282756074597647979995647548726577771989320547515547850385850130688514541593594447896415719554933984924857454960245839793991593258183046801333711067117456927460267401190419425500942016650956165963874497406497020402165821535741135056690205325163843491854104556195434403480868240849833319778276877423000091628850697043485128534217619181342399046679762675850035685772199306478316814390031274815336805535301789098282162613809540230777394486650404562137781244352902405882981792803248541996485619142997008320565631341969169819306876147127064882819164944360509356875925605374995269182409840973506816811756183449576082704841846607392977946279995092849993257726048614260240523205061982303026106736205183899023368054579124799134646538205679773792141369665414019416982781903682954484401062905469805905364319936390543613195757981109927185622712979752543785329745642521566448091204652223314448312277624843023050100569636624098556104902172531883301082538004503127026055870164937940891138808183224849822292768322633448197602273961755938515083589063561569947831947171400903801577590366151961278157866014063922243066619049695852191194940845911527309926212453210272400098673443991782782527922673273534178393001084535469383458804272025170756080633863019572715379375495561225803776879935583424597211289526006345955192817146928537361216228105500354373734530871415727171749175355231204426870882401825428261123451061267197078558835613176363852218570287363596694033415299018124996888648585860510244342394869891043914104358772793794660239514546955003157735001819503399225968037012219542077955522827655824757482058714312326372027702637087918974892678209292304282608086332195846328596497647656181339904918426741946203265451841783414869236122537520213452477766027223638446066757223060342909087104713514368344701994257598975018483723026804128963645994947812057818790222788695001096611613137458102413500391560323208647328097565015838505586249287559581346885878774654327346586304356625896786736846277651560372083193577956341171545707814180938314434198050312725933187842442636427828704761768587292648952091250584285101806534334214519446148021814515027758745523671407703215036305152657334263323349693720460571840)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [3451274723917335329131203266446817383167228725454005188392007915164266,20771376264471721525833966216172172,696978713618273499355357021874203723977358,37783219778019406107360,28041825482103433351907,31878207810898504995556,16771488995222497312867021495400051543255077609,261146278008532001342771994,309521021829217316310242075,3367452007324336988888010216220,17525467768483117911610078111126306,114735818401642940202004181603220533939775837393699,3040833361417445696381096177295330716995706383768504914908,1043069849473915994479332028275139307979137865340499346544017936842147718666898267734265713658,2371653599368985208641415568191399747503158048434088749956561630753862783826088959]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1687485938291768096029160239028260192526622426169991484687001625606641383415238838210827964802909524943073938999894822242848780710114543429259752460169901101385742226725671524640401014637789139301133243862695488022491583339862174912069921860121510756029059708130104759247676920672946541519584392502675367087810363776486523457109983793407660391985133966250172878803363656883153267418327860543209549365569476237457578105767564911615090079306048950013519430972955836594227979343786637094778040038562400301647388583275793964664416923195913471067636303052841525680806726350089163494886384404138104537551319128733388371615715714492982515286013031142799728979888145732921384716768852559663864369290817084629487224840672180883655627095737783236918461833856279670870321036715889977301171759834339553798291943360087448483696784866403670513455587729139626780447895283303812743976203763509019705324272336334962751847751463222393834506253986741442807764086472117793779582364511207656463043382927888429759344239293841384303325055890672495604107577235346417217684105124262083013633978096276673240647334932242548482593052310567777838702689328205133062074362419757518173394015572381190774305388330498686001124472452553371533513496875666393890150379475355111412278402713401306459578482784307339906068411091904247392750971759598891987143865979223342160326700034434228246146645330559639719514161411626891166497512984710996713031863513116736220411772125887660184185349467167191651857713519258687675155425716455273138505043071245870573259528854864911400003146644886329335046969214814456796614731212579065567867903338200652202639552976220000123274093378365559744702317364499940590462391338237286798525660859553523859534564173891581257699821534946146893561506503422246020494301841736592109473026622894022965448517195102329116217122715521272396289600327676259709529216284471963249029542167487610933392266413873772730220436072742888548939942913596872599632856922727365528760074048788709937982898709875003346386326702547534905480396443435979361346248783702934383489560818218816215465716312967483107415796079507150726730839370432262592331837340687350696434686640293138073794947936771862651669449321305415906811362708443200620474334637936459873609488155980259752916884830124408435847652879723123444261133018009884581162579285429787043889544524687296822869555132969607321798105554383189919473679952011463788128287395111846239992789055690800235272235177095129096344567205958049881850616892673824171372013349465080024876672791038732819686215675941276320507574808588947652601944698216404166411369744596757250828634331577277882720551224053161693388083988086475970962033845099852158208275080608697921931969698339970803912761712937743221370634903989455258535304680417323444372546080200513726145791937448361666451565919388141645131767810078397136319811096)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [9679634183553349677321375954520133055080617131,1633462372837117075668693190170557824292014,93546720629981966760006942473867282925427511809329,85080409565402373894641550811883787571,24910506932649579383830877774340153066943741883308382032647621,204066872792268353315129781102643320657538849011794917836867130876,35049202243182610560976807781357055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 5109353196819755766831035019302183762452672703361577368772903651035067877026782719545860746078113093030086941720234294319369775215998099566677940310242772095766398998417494376453927771415795106750148575911785017692392350868153794248822320245230837175808818299259221213411425879275786451542020003104003304335276401494293940411683573276783489056131526882018820915821361930833943801852768104475452322971984721356922636111864021466550092161975899712817607875563460795840861355267851605012205185079069837325661593952673368631078901495861266510114980310704177922305723345395381443399894429063947229969702190453443235391717998108137723077628946200542044765059827587644993057835235728711165047581760306510204205071011511722450162134708744164080500883985695825661673534231637752812754797253384679734698112034784038215680679818508345906205340883244040327554649516558256923672605616461193846634365073007081882157156302140436383317239334688294835684694262761629508040390556809375086996540999874640014889976819993837976928741018468181670281494137420604394523739560518117418096223234507366503030116129931681536300859812195047103854516236502089289306545344286314166909886811689862425652743132142791107144697487250010527261142645242688212313238451093345345069179255273274981582379231188425571209920705065246037698384213104314168894638431364119275593493229542354938913527239544899523133721239695993590681884779322911942222054748825892834519862602637601830474700179020070914230316500111805233300046053647864373987809135883241361358888078793334457557609713875351434873504408836615309701526856560086569434655998803170185261638645616241648874138045820464029800377304544923573162971678265173685389737264090480065546596571137158374224614065935888504227576512112851419094304014449623852626003722039625635648869481468889651653109834364759824318766308795180837607564771765309226800738605644403631535650154954366685300453671355281818699299472982018059107195303214738107898474552163067077962161722235406513046590838709348106538260566550125524968776968154262822747662091334232872295589556681420310193168812208954701440766855989569805712528247131371152407423851641243255808521227628181996753800800970041876814155461221857788407247920129829514882751602945370001804918945463645107450365709179017975813876477198970770698721747533757665805322951753347556063403141999128585055673469815476091790510061381511768314179392178637504624022734664944464083054377791830938468570808901581105106503752849957631702021143708114051799200830476872608660541739337673120999685063444808799836367391183186265841484493814159254084401908420596783289413845202554844092699645965796298707175680376994221736674518865884027350308752777160709625247939174323093575659309349929736056971934077979835041740643056)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [371195478465558452905439438074877299486584599428093549,236630168396481928782963299904695981682,170161468306616960515737064056525117043,16714448743360997212434284463806068,371195478465558462874730575728749762654249854942991989,371195478465558462875785270936497437965226904018638454,371195478465558462875298493106009797875052169987774071,371195478465558454899362601019254082365432337132574328,371195479268472414271060129958526708997376103367726713,45311948054877741076582348757233164351248258979450,529850251501323873928150193869801860909805452256237179,529852443753779870282527499397050935334334936155051644,521216030267006,565751673713002132097230222489295812634207022118753919,371195478465558464869059357140131378809224788910954112,371195478465558464868572529776325836464914903272150657,565751673713002132097230281916464245891917028943615621,529833809474050429418300048427480767146473979356796550,69061483607544205578275173643712831706808820323978,529833809473957861979456464040460145851118058467382923,565751673713002132097230341337586131590170224101578380,4305962470803560077,2972677039846905486,265994673079258794439759503,5983569022246630793259120961144771676918255942796797171344,27156814112127991043729,32469494366986883978898,149921560756989396861769367,265983900180719748061615768,35557771199711341775720252279012095383266005414680974996952729,36012007788691680155290,35758147930958113638975365500583875749147884446947384657860251,37783183533699854128796,44193837050481822655437292602370894884117564484865586993714845,37782895303323702417054,37783165730425295492767,454573966497074688226547360,295006827147074182463674017,295010368921936332549576355,454573966370951908428535460,411052636684676875802007205,38169094537544265855797337930519864125547425106339898140546731,411052636774753270959330988,51427412453174676620994649352323358357062172884966070410172080,302267466641313578116732593,411049685295701477432809138,265991426614281858456245939,261150114426746624975328948,227304325025471571130570421,1763012808818871280334497830584,421284522401084650441831530816009414117637928226725814919755880121,2139339327207411854444587833018,372367009952535209028409019,222465965307826231103477436,3723985993964926137249604327101,4313802116237946417162852987084853270950820567432858376354506370864830,4313802116237946417163584451652595632637916481502283807578342981523135,17526062023226846103055640621405888,3169281252668854060673701566145,4313802116237946363280209863765565804059121403086802026921142035568322,2436527156283483226676721899203,25475914770253726622567839405266628,23041728512206097338150222928959173,2297844012811094458693144172230,3723878398533908750318340200135,30506893262560675186602127020283592,4278467070700948196155867682506,2070083603224962338983527732939,30506893262560675132521545144653516,25070326067007295435862680506357453,146889754807827762303966629010852435662,26043812374326155910078478030624463,126955472433067758005994740627777672912,22717893338930337202840706654820049,233957190387813648154770848424197641938,38873021591053991926456498692680504892726196316689083937935975870309226195,35049202246809978369700637818115796,10385792185695836846416494389253845,249923746626636680276862799100389775062,80427462354880965071798862055761139415,80427462463834197409725178481660712664,80425758533430589018134332803845347034,84415795567524419673265585545186105051,236627572248052661368698637317915694812,80427462394501091991190860925938226909,249922448552422044208484159472370603742,1181524187789909565274829165110598243505887,2750126855449574725080372364983457591928997853843865697208129028249312,46408074293775590751437435831533503938861973264097,82421953375765762050191982453387515618,193450859761009627625314021,377182886458025169132397870794990775427465310590097126,5983425351885800844176827054773643480283786992945234859785,34536322565486464947979,855424878401293,114094036750,111947929359,873017064445712,4144310974805593073876831864688318975898368034069635290898,265982719589154010528012051,1110764067583368429318625549031242120124181,35155791405551705773416115522216335346312704062113284593178392,3109858920971784342541205067545,303472260372298475667937051,285339111073832814094210845,411420333167351992361174643808198945896566747961536143003874383647,222456519457936985014425377,222464193483615634893592355,286547592640418585009411877,1743171918268436964593495234343,1267796893830773849479407359785,22798696191397717548096695399405355,9817716302540534145429395420534572,30507794482909274384905731513833262,9817855000187427831535869195474736,10385792185696870026214208710006578,10385792160306032874743317551568692,357104622165953630387100692019499440120645286801473729276078610229,1203382021391119100291639982768276772771643,295005056259649692946290493,2416681417779997295628741400389,295010369642650810051090249,49014700232105068259839218119228022650706813546347089876899658,265991426019929860462761804,20771049508738785756103596741285710,295005647204031172940552017,24910506932649945473038303358716608127315255679586092496082773,2535528504485832034396907984726,691514918939515740540465743231566949799770,236615970838519643366243419429390407517,223678138060719571755390814,1344958095141238919487567035523473047607137,43591333381568846375845388981103571246088173258751444733712280,24910506932649945473038303357256225100114663072328213162252185,2139407028233919880201621886874,294999743326995349807454108,91884855868920124072417182,93546988228035311682113895263987938423307762456534,51425058249653490767978405281545844832529219919598932119934966,33945450215193973839863,7871459865174708695011387685329416093504399577819024611327]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 6096177386407850408101048860012439786463668150960309401555271573034322600870391040642155420351859595838350043425609491843746295565685604456772311750899053364362159099793955054605026648370186498355087545856994103482145531019584718347151986490162102964585663437287072478603499510159652066830274442181155594113662659268610317113122326398543095755067289670555816685562230139139649040219328138291419174911193269657384708033213186943090917897505889222634881742597183474943650380573994918247647484850033774299176760280236721463861322847199661634114159842119976830050317538376178285749784930300030977683164616577270163283348298037829404181538631341713215674547289859255250592548408325079893166715205749352341081939304350393433795700212426080787245553795067249310718314505430107072254505446487766411830613110542926732664937044361414355513796649872788211791730194048736832152605379697953781933096611816238044781492213968147797640793316887043453516708964518876207688114389313438609769442160550794184937670794822202569279158955495810785128100191400720567403381011900014210271373659882752259166409631790580144015619168528566236778205762222987033694371339957282107566318291530948593416704638609936482147223059571303472766008871337375068948326786291488417559141842432271423722860936745607532023368295458637393295292192615224938763461429615983605591769852032764809793611201029967592721598261715043290996681148267475135425871089599827336873859008692912777208802848351805141068242508283423037099027652126501644560781627798885297452136783379554827750597572820086591237268452388502453482021597903758150645673066905850249984160997377255393984909962659038429615280745481894559431660959257498936908589336611629419349919536432439173536565406732082885247176738991452807254471436005847291490065546166209629267683591281143839359004601124095298951618069882408372909365901132081632799508175097336009005663864657056581215646942479488486729623461497023932531673957220307909802241454014897636888328192564063126305696089758842173276055649802127083679806830276355038087852924444949148631621358709803086404303388029734961000227268392850716679184468322764465474994220457106439268037981404121578555364216976251214591916441614353991125461698329735335057059557123716828098765894100292573019706645965701233513852703769587389256220154784703141626839814990937404793555442398777832002063160409978566182178449694913409542592811180907520003791640344631989623760141344093535488887509795836983498665341592690000844068263448057382667340990101232185874489896574901465875608004339093289553122499040177815066878103127065533679902123253162910763617214630759637605960180156443294922683662683331933168014793452751007682653633096777546874443394276405331107989296241680705771851447500824944040446916144916052838120581252286744806495017791408902337908289491690251668556089906908481154978020208916728470942466240151886399654431983571066620164780100475310249302163842410524594937795488827529254425009124854214242267223343401813415109365294063583352745538354401954905088588417753956008175349573305380584151181365789879857577768128165914341883108226663063998218242642438790290102176342774068326438273819700290131310978645242382808198496857957408771463918041675979699213813584033919549212930524473962087162172239953711014990695541705883553906239006330629799728963240011008546512148107144246)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3040833365801950635618326628641551818724118549561390291003,3451182553564373310891989760074939808657779412633594273631815268980799,421274077181110506883375089883995198240836744364127075683134494861,1119215073272769220422869866674,152879232176882277075528826136543385791,3040833359590078033335062988923313547761170304576985913654,26612472519234178670709973795002680,1941288267277288304177781954873,3040833359590078033327087620948604052523747462215303846299,696982702843496172789981111226475985131934,3040833359955944086294714955826812487858986470937660119540,525619979147766,3370350438015995933950075495974468202124918546285255500283224196438527]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 15414981598183091873774892931027415712215484809937622250989985066943486642618274732628714703432782467958146981713508870441979763957496624975955166927820492256876515270345483110312402545229468189660359059268391184153426657710012087992089380870234194292930014646072251573813257571821384249436724726809821821399749024958033825131410686308147587189406308954002121997609913703206793003055348254979291557740031150623115687548079322696221655428207166887096803141878805107948451608872831502306280206844604774198624386758758372869907421040832652738095601609291522080683968219952825431499928648366360350519718487819282953978999255847657185403897945974417647240787335863474944264102331574446977790098818255102142808467067778980997301513272498637042126556587683806423089269018074198073738175197124912784193561913949602060519451640934023056125257090867206363323865406981714566005084059514195030428294161066863816399187068278550393589364819639126096114291504545277137984841444304191908875299373008629722763308580954084176682264682563401998437742124534425954689387541624781910134773534496074263601562271061359446002423502735390949098766998165220107800490567864259030717371359012212599304503048874038055582622056503988678461738146264751062565022146219794339013843543938056420674474288231273323634988755344282701632516047037211935992803151224063753628498611180634068074585538121794961905867214023101297321806935146464405242162047196715754084123736794595009324774608674715564749702964060538554450885944232893675935138222908885182419582556633186477215315567822006763869283795006606500768421815629744200702931913210531595901048730845430857625057018881744346585800385656234737314987139860549806492159965744664273616956473407320972670418023868610196936775152818093368895171326505076208772554243960644388279064096821090026229416870025288256375507294732029337660912119439762435445231546664799744985209425971863541985136419758181257894794284433806743232707741953719996178237731591446110496480924484993129351646566589277990705543401476483466759530981575385191977482641274702595050511264742892374392775996194074553368145848199858367916501805574940789697218055831448039082685795312356596318940950924738269494514981149499978156820462728732807113068749571249891273767212614263786244433314891988596046227893434605101967165721802972605418483499189405188247067860323184147551808508505146000800394994786612271450948938590466625098148330387154296537344666316935638883456915787477725426006170908907262875560003578184639713886140354882354586790955869479554265593904260459896178862410840878297509096406677886508380560826353351442878456114133205090443462755138774178966840073409988522296819004356987704592990773952585332485224931596350320092463292923819270567249814276682634439711446732133582423993227353)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [50222135156630678163827468519704794080337726233566692500101633,371195478465585697427136173241480879049691424515840590,18599235318813125455797792127129466559501851218,309380169091417174611828936427082432224926548400996050553157081684,100367099473929917360499226163857218193,6277850093652031636208301582387114881649997761065719061218,28640030157249989430477396732697318,385089046423173023980431294279724560494492685109447856034590907117,210649493843996133487539023631606681847790705901425653077340478360,295010369642523277441129370,14136448234045774998402306065500019725165829986695395191151291836106169339,9679220394877206919899557786896719229773044735]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 35841655070148716893283382291600347816443642856855431067154084006955826852421118989548768146098268819850632834306951616996804320898514301419133011272827902458347996808438673953870170495306197067415663348354088245774181823015216449278844221639175813263289192700786997143738688432541728955973683457618336404768397110154243250324742451017229202986379340159529713672785293910479921255501909278076156121986435155151025617869316231676184097597392184267472278215394643688322241547149807191841960760465914060429934589041471504673900377125402994171922443041932204465718389315869085270530005586788072327162939628598155074523245191321134247155701879426897647724609526792575497713914583695896833951232073687627566686884642515546039705079185173834971327830083015222898325460709074137568664155445301525182831139755639267305967256290062495885585698024633178613562164544354534563844528586229749439166706232938053088420502396078300808969433906560664010439939761218343578500007020983317340687727545643470163430343515356435203827765169344712302520164611221513202050540349975131990688357579205606231652288456554623886756474539879612989157269185524543708636302617370260685971446158279285551490688061903224345708624486084530827980435348637604822853637646890960645173867787291284309536597260269607069052334664491935328843352635781509414943592676350457853911553557720007579444972417158189984664941882767516847983864520974340940558391259724368269808653933811346501234955813692813828599256599723074646083230521834646242885251651385779899560728434568562501157008309706471366238300218541402121200864881642510082814580318775756134091354095327525101836990803954002371755074495638680790781637287018921982788039725897342016008942264634844700790612170964105041832610689930077877314347110861902723610987593000806467292828470901956227380865772921908615047532053156488745169491660827888594935566675260262808121779688322556847550393411950447317006708796479443689385319076178640329663235727398065878617171771808772798256380212789348039504285937020874309849599087372521833020530679538971865956296596639780033411241407773164139698329455499210224482688646730182525021341079936818365049927556975705447769276329015331038527239654600573758099393390269099099856105375384047270166027042309201183321868476830132451572470219110579069381678620551042315103683890549517472347812625729642152446363263227059656310497080926782508685901149821404739254199953489267149764145190466947957147794539988685759453402876759272167351212566515336013983200870529037254896436342850145954501458717188806611384331311832407795964032360843546331169491559323610208005399232474081330738574684617023916349198297001513661320642073004173711899389044836112686925388411870568767708173019538500579874769079375610736334204085523468289381574788409375804013154929260)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [309521022099574049157307426,1851202544914492833735786263228923781471269,309513936550057976763145267,268400128506448524370336961,3138922063171805940377446372150471079321865037921852218579,2535569610030743232707168853204,49014773791891029153482063363966631619476079066374109510393078,3040833359955944059056839480200208878250624095202979241417,25914916797036539512582528304210998095756952969597651431611903]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1894113696669801711028154335556107593095294160751461806936264254067197756319141792827288764328913018419587917591831813632099880090988960400333142269717294737444047224339276204365762271195150889773132959910020917765652908957974802551688116550646647825128079085360715761525398472194586911604903960837236669784913948096989219423362419520876521047323123436250523325229589080909879436700711101117325474614526023202581353989106556367130515448304761857569604293399276644932543271401440573006483334233447580737637197825965275105193182045513176946420216002873408932273745350936463695410515270437109503638063003221515269342356779398124659150234783458971204871235323348963557092482151473806104840667426051442953075015578911313185718000821549061521601481423999375819240862142856094404964482125437800570414302818362554527392292277340428803057077896189580605496057137778830401516765167445036773887322438777498494519636545578859327694724416460068008840360596196126131902067291951040670860375398244613751348325828565455845517525918785288050394513475244511788726956760468230480935436479794667032176876853994938984918886455404568640371611491437557782554504990724714531070429392937117596398416837843745875677055976941790087585018886171415367080441462701955284865052089843554839082742540937066139145704253165347300681071168445051008439171844509040941144488021699539551320715624074075373411522524099297298866182237097762355257062024873530001672694020364219580759275933365149621264736221530534568561980219940587962994445235626874145411487893655937421972157584074066895310287861883690599321870594165819313742630747068706085078292863432544775138386036021895540916434505626276481627413669793758792535463884951415561386965907769224268745002027909972057024679967707620269929473845922297719156253586644099145963319426932724162082524910884745248367056097434194303346270101703908421621576986788560957186772331552028555274542792478164011906158598143337461731446094769066086702598499047505297765945683680136830101884319838448216991088756734242469181347957887722872746576938084677039468006110893411568466649805956687658164054126909997613329147408049286450641324477862338105080124055168829941869822141682053937875295312133362031399238183758808511982527972726923116279705518165676624395528801024562747311073076197976572760603630078389465665980356342751929066630242801640616058698325098147250257097639456206333702701705036998813672795859662811605419187472627039362657571025713362703674844785804948853007848387215631143560936453481170271601625544087508170936608024436237697304759977035478461546110516440876920908368795344071637287572467933014193072943949649038537276642763956585738714552005240522343543774248612531677027669136371661034598056898047362274549004423501927025262042569056610790351457521921484809869865954653)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [45311948054877740833143896566814962915574827605511,295005055827251350549716493,377182886458025169132235611518161562064073732579810830,227305209928726561501765136,371195478510247077522235887717693913786879054425775973,2139382853850444941245515849574,37783219707650662981480,2198811229291168968606778941289,295005056475738919154769771,227305210361142496621649772,128623027850652043107602410486225933354895495946094,3089882205864097524147856203291288367098688744662350585798,21094217358243825522678306793231151330016080918450299792012217803469905880,25714098590349708595458411824362470664434773610770784944545791]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1715426713953766568309716790692107697366428747867237186035460555080413691018726479837501686838511097678796119897641938613496418655513831509405944549591178497642131786859623849260398552172389997968158241335104469358656511963665642157650592734577539393710677491269184412785868666810885315842858484378784991837662950062550422829765230729636131822783269998611405239603279536921825122222017766540392432381025473277380519563985252425767515072137562462446575909486697811885466762867962188617892164629025564519959912434680770380920664165063470174763975085147232492939426887860410779230045808932082196567815634331789883667136369241475475994802974342873825479322375288505175969103799481562007933266538559763425369556751708124210318480288352465263959906357802409653592371086171805283520878398740203178212306396067864521952454338670178288372883086059202220666817196143605521547875805246561644664207515278386308706834063075391794812052406399499038428406546107847273571451656939576703165193221545791722981662548547233222423054662409032049767351613398061751336131662243133625782091055626806734858196453807442499873285734868643758565943754891366888991233152343407564358180172494430630043768316968792107318969457096240454655041205556893046293364936741210698219002889314835728547751506219667055381294582857688304201151889857552849055134919817461050734391628585766118758504473144454063523342220873035370744710936421404206155482335889498524256619037096315509970799447698290789878458906177330164788485394423143862487552640312845701962470147044610679235190319672712492149581459035205382876989404429088698732027614267792589008010471327343761848111733213717138089017225746126900035345859064784087203466282162001794868746259433888440335864130165495812413580431772413233072637090580845063410333670684730570344562636034644483397154581848974267485222115505311422495200934641305236723080976912388017634436596668872516919049851878119401065902481993322636412008351585314617040515078230259696272551477521124022634950510822689820565840537041210711599704323768321004028823186834785485430322920581978193934791956575452905728834382806005409919269905467087073454706934803631228306004955364166809068399719119116428010374519524939489761443256138507537405848120912128746530994934541689852072017985079272680885790633601998892123798752195976436181767067282784215573452122939365600182385293286425136040219916288465330099510703300346834424782795300397447297123391152307226146490595224003872223842668145936477773979101478660499775412770094967302709507294528624559632977167993288079038833441751050672687417852754492276519284707229769593552170496176005006397133185809044210643389459360526040559757799175639422509790446753575694843439472436132135340910409006465463715054044839016069326839173788429355736498394034790977854558823651481757662946452154156071853576830431491877)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [377182886458019713978917990632910259880072571370233884,36012007784290412421156,1176154114070726064132913324680281995108558,371195478465585697428596556265052923310674340208599335,371195479223870923875215828246836898511626622617149768,766293082380999306921467040495293451033268051612164490,550785896946733686214824489802281222086882862555095483,1952189643359638497677272111640257660315932539033039058217547967269027543223931703027912869881494804175750374529168523808126923858431]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 719662291726923482938104625092436012802644298143888850416120938727852072155682290111647065034911044067137845061685406032339182767414650261773950413701341673665137059650422928182613139794967557094353316379686262482831121890043007098833107832069769890031279139836284007332896442747716633002241044051586288609324109738740968546609996180469503944331998813861167179406377409795491839766604775135049778705710518575716137289272689638067057968451318952623350440784537016113489046445146787080586750634810964480182784698658390945882390809850926409873985989499746376972353877001682532905598421329004672931844941152261604808482002303547862840492341904045682698678426425616272280302899981021843471468872629490748738089765101541181885022424578591944296208237890841064374525526518433912477544871856756377240434969051193159207736782959430851105204814508015520467688862274380204427297408758777247689524774921162810717660539067466992622289052627460148103365198191994989346676789120285055776203346956639150493788272680464450923310207450273499571588519344776331180222685578802415215326504277382438122177817183189802947686585076582729128334665350971787671546311323172307820956568289169360223758469056326946218632598870202692072264702730820456303042619789557597270245358818491027223816498269269431032279060243290957444054705337480850977773216018010709059056274879376978660312102452724787046078499123464001822465723139125869906304513763743227616464618481078208001537031199541486445543401712970426894715603627781757129530393858689074436430906127631824174781534470574661109901969641918062341405334405483380666130372782582487200020528931719819677060814549130598453720139325315198088720658295525136222172781498098266029142917257562448838812252239391218984087908056747896918150689571760181801947549700454428230079069715293006762261004112893891004576327945647908429046598763799877702862098109435411979604795259964204192150236537144604695620440469325036829862741033404006621340226617325464971823190824434577099908708986226171378563563655599940227460388197592654296268965618984154986715339506633806492310298126125180982819310698251142821096207624827375912570503963485174645024329425991728100987204124032658104640476884690394663623547397654680889895468727209032354824962713119575717824460271505186104212953569969039660449081824998801362960258735501794693570190475945469321668373627965612589824319927057140579370789728634334773029044780977817658235964580502356578476036589322104174492359353117910784876363788169191262967796166740643011308275659904229833092873815675176770011677582364997090847862219794151622545100571054489696671442280814261299740472167282773974081673947321641366981668943112471714480258441753490927080500474089094774863243635130427347541242004220452857367755327150543399953534697213072799543865924137090453)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [45311948054877742293526920138859223898490520363545,355465947585719098130745872230598091612760062470428722872251998773,4512038067787687046087820170752266439269839809248728605250,261158969836807070031831624,162180744805114668380779995450946642529,2436534405707068896059181261441,4960840836249561772239612344744268564726482270253063923179475754443394,4960840836249561772238150709302466470624539736206038004269650786017923,295012731402225464567685795,12667324224241945682103595378206967505166164719,2198845085706867772596064838603,36962615851316366593931657334131119130387057036276645436220414,15879807650381568746522175625552233418580485119]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 27379850817868582059710294585292586697372014328061467128040011872722349783023439538263115272985565698215030141993114805007955847349080778538615574654716691001219804562055098116055374565049977322801931513638386911514639651153911690513274448528147809356991580562893859545530178125161234841390768001717008590969313698558943107384856349690417924488503046292989213311518250448413345983913011068288087108337819481417941238972020728248485050337630695915815624708929378709338444181331891446528907319413659539696878995717586465976800752900088081636385937611593650699674292765486524780270386315219533581715862510044079614524286089585217276313427735725563934097454680427821063033737370794074294167496705470501451629892404477127395364722196376604772763194859885450475228250677639153243084764232134405182416872720028022945534613544473539086700807821430614165255420376100384081850035480117481985994180659653863425687842949288010471793245228834507108541829199062557879701763721327903588312544843728989508588706806855228378098051564318111190253242795915740888864905954641218562794405831547677562064404997576975184326342878934448466069493666418752574578241313419518579837547012349823925714111623241761971536495532280217220569445074000563905638880416602298918227020918363816081442964387187073549090318986826973735019329664887056439017789328085254751393920858486984228455808290766748439123330921634477235209221583906660934282056171610631701136232974742932052149475415949877973925932074363326538963247648518157082666202267004644920824284694289715462067869845170509629708772645410410735677069419025887612654975979533479943046522545368479405596216502117570012587835669871382143521110105365972260336399170265553318694048315171541842865477619208016227304626659705870998202765879909136784883791061589726395926383335453709302789573386936451965732786812750800619585781056512892780404671698560438789720486711565762747830072169508525915304972195561937803781069650255073082492487166679652032814949781608989025001408538811797785202945832172910269293425024947987575503966467447815728865126601205551454031704746725126421685746513883582429608233971564555306271652379605962947412261309605431737994329993892371075355368092051372297358823807218817059023167386154736333161540043063373152413948530029170863876795391824203666788665938972209844244947809642836808022658635491789695765064354390907069205826127322989754838425396194534430208225484183465441052357079822126913800510014604541257158483736277994906284906540584807198766764252898814743154142506452932477677178812907729588246680603724448863698673342448789759654643192804259939588522099296873810458384456250495472838338943542094619059960254644423814039059434345435877633403883822915593585767563552750684968686076248764179732619008136758943916075621015286978048281657518981251170537309002383362852495971028830803448)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [2270526135761755632660531070170253995205636,2925361571870573777434932372679284345008198547295489254741365707924502,253896265442083553451729943,295010368489570968790262808,664560880647328664751409592097961353279272134013379684,6277754317795894018606107528745062881168018652305772536933,5345955096275116910142360772721730875420476214383561696358,80753585925523058083188024810798537033936477906024,550785896946733689539111423840790004571837348333118653,2198847497065253061516075754686,1630548934374172368110411508929360242010211392608638053601208906230118330824549672,27156273680172707112261,1267796895159029499184875365705,5321204693928177395078489189048914760229216172368296305995,2925361571870573774441776796423587701091555609950772897721309091489143,43592706488592898911121812233380779429685771853781624946845160,2139382852078620761446905832937,78926619659528466188449974218709798375504075711978,36962615851316732281573200910772334094756947898984253668615673,4313956812951920747398597661587035018140178560497311252495096139769343]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 11077059126747772295662294169465427215954668690628495677236522690560245755558691562109760313215309076027840667289457279441952452953853931544693106924925342832575650056627575315797922862632663642986107772866281020860131622300464988424097644616145623051743023435923895342114315258461777938705263624154525599988773384150831777414849529716420047209192257740316113131883384549820870162678088464517988596429031761071376809498447761858966116131953470731965042721002613749462746910148841447396437558508285355055472999546773340065434403229094000688087682929106283368990573926776117006256512595923484408717220796803547016746137582301150098656178708746992725593436474566878982589612310849103389196978867733384914297718738392636297678206980295837637189611909209442787894212459630675991306424047807184098557363069776133970266943263754213940068824504774502418162711635288604160594973080251828169500412806305809274247043579909010112247061079084318742346035076729881883594805483802370051607211703143464239138605068224375841068505725110355659670561352923332951453400328167790728110998078832652139830339351386265989955083221258035844377843131357113703344149730171965011418597480309592736052096492184542638188736362622949632728017897700594894034828054041823943364860324663874397988159554172799841665010652515390277605989305535307151927856343476490350747796163098709752291379154363982496030272716937596960607811060758417879624055774100503454210176532187162567269110850941741624226676348908000481310832181687029155890840823556848866267793232778261198905633641812956599897267931063303033053019655637662631827936519181083592592630057223095201742113194370173045362923084124269663879055021915321408252663703948992467718849234437875967214102578561529048079599523745046357684543443309603883437479550351592929564618761204276439484840020972421993711354630263049415017146778456724990075834695857861336141918782833233995365196121465453629199665182253349930878973032594383675062343123283297673713300225232470674587256730109568211271080267017059456685989032133901890616198960394725435627580770791428996776827589817572017692622770256312173743747102827550160469281771171896932361656489870228028446083861889122392363499739118794722900366737575662955669346561050071986476211880077438584067854816444390784311783911580819872636667786935247958847292192195310048580059731720934682007597414299279028537363872910502701404723043553999720391160411788073395810964895990292786616753527259421120340081470594368306834692462021324084279655136247834591606677069911268743278768448834276864679451567761539814613811707202807150060948141864341966560212400517981111958895811990967672434877940554778710484377881776512947558802623108313566862812616913023501535440991972325724396896094856591928104229358049013737081077943898990216251545038064332446540589738321)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [22728766788543378646614,67234606560880576930342298190760397668431440275189,6301992859519045232647043994585217675327982602231136544502,12008543421196725100011542805440335,1725640653570040893354540577279770261987965613699715353839771234494397,2416724938961929592845931702207,2416712839667407464418580916161,2198811232538048215144958814146,1725640653570016349480643897028523116586358909529196459971017512740803,298640689741153552856934340,2476175091301586314510512711621,49014651183259524723574476572902765096358654960815669493524424,1802643815333760995982570383306,2416686261009979848927722760139,196317912773816519865149445290965981633673083145925068447332697448635716233193,162182854661047605707257373314069063659,59062779079268723730658424401142753601619988480181554667026031543963855068431244392867989280807610367]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1460747958171852335100503647667632713431126355413449949166744992853795205940577226032050224962454829942378850332225798179820562799113113786450706445274455533378172888594405717659516965553217859791807936324461067403223495439598143641439490777595711509833359144194742723831033313688627446306241629016962893435917455884046481423239998406088197585674662688274063737422052223535297468625887209267825399518763663839759335867211053396106098809410034012147022527781182724908377794577804882025910841439938214871911078690781489061182367565159825034557976338155153729060700070295708182316978195564684287438714055713001173739675688538189119481374746197591815349737984563476385552331642642780954490783466050025854738411468168441978281513144650700777900342599011457511625399010285407811240048874346458249704293814628251963331679892529090094735301808526329454862818455921378809105943438248641604815154481679316878143262620969858939185878209511742800338224195410983903143838163878060877773679298914103495521218028220012369551933780755642837425669543772416985103934613970962537290574188524038562387890121637275153525188569841410163257360382598533382793117073091512542367446235184298274581305557359635307038016294448885139283833903055916154146177520946475485179370211494972554089619934807585278298912146322778725497599650064509692631435524206969313024646247529038179102289065673799837725605840802440307706715045716996708319169432274008077207665268602602460804870377536525115594704325103061220508070793545530682686890435279267017619263442501064950443214205931470463797788522061324568911753877559239458459797399529318863493618303690466900311796544438618395862313919230582319949476932087149295677813308594024760870936328592192784624169215407271076376194542991530558927910266972648144223445187777842380792224448625083482113507551852142928093653274197828719313360985885882663427454826674435165950859871523411329169629579318994479425442578712887671689413001563497382421658559668565763299835161288008203240557427549843033720796973489878933344468908833127664420743825186931745201721059933918759637221403315335275367783336910206231616985075759058241935602548782195750365995075278541820037586204786780134051556431873831659637494991508893248034680081229467594835379890485767774911481371098887811931028335164233154052894464017835629648432126281565684357569927671348641839575684238364067512999776325474433247769331789598632403361680360698398208384209704558215914990782881058879450693263440915974022505494491445855385927717859410355159544582424117461714463899877598447729482140935447733320500303383816994056515463092947932095174898236939796600272214508369928920951554419602495189329742730375103553220778814633222280463696081385406923214006819829079914693979880769293673272677678957262704712122208698583969871088923186566473883598583278072)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [294996200885657632695412806,49014651183259524723574471920036872380250853025620435476310201,1802643815333760995984988137770,2179035615420493988608868641085,371195478465558462210603365570299780575563258026682791,371195478465558456893204555069248893439188365987703253,3040833359955944059068138404991743259934387088662993201662,2535603467922793871796860250623]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 506548050217878235240875630885848108462348754904702576490008927051791891821522453781885479267329122285314162194905637858747090815789047255933035005583355446496823024920853656385783589814266581707090411443957284196843345840417716766574661826917637153928688505542162502144448847236089392018404949965957684220008856602764640203530191538164590581153429859995850941679287689255174317165137641410153621126780196725298894721318687175227642194110681438477873170707860711684555430218726290819711249980409112300852131942800573563887939870306108333853761543333805447833421141501124977258160251237474559646392500683091603841273183690791781305777277134837101310262356917694658365807951979166120434598759902627683638831663992597763370711393270195286298336503484575213295574016523933848717674501643234631629396350191934783900159402210623409809691021080653818921470340645873090631411890768824387269948924075914611994240998813790785033167186686787883441086888282917112985326522260822658141886086790969091807719811932964226829331075908501417601177933658826689867159581252798097618793265966114738542493671319374564564280837907362163533669165604907733197221570367846528806115847336673153481623303054454888562550824507558580561212089790862699887497981704039927560398339549106888572654873878764597144802547947562101071033020351984470934888737849843014401686682930618204266951876031567718769313025682787232865250463706137605334042871861128156276533375294890198220463452488869583530383864576206867942239998265821523094027440887908112668388944085784542390440336958186422595731209729331946175112838485438385910564666782190421390876941237213379110099051834049467113536483439955939222138516807461727888498899462427816502969478887319450790629883428652683029391039103003288203618075380300313701754847562419347943526915954484283704579840402987096037005095301336270097362219151928829821336958453684898855594031977553103353573811985773069899074345129514681093989290888986259673827830939194737965814465284518119244420820452506806615200278911193667281871462708779668824245783643484487412534741494802620636011773429363372553901167613188274949894106531760781396005340033214975514478750315318863164843354215237002566370160381190093285781181195445510695148874656008806077279360328880743245741232813257622815549513068595393533627436669746622316597093975892873330414821184606188377732820732456391355195805336675095600997847071989379005583433219760368732581241273859694201542637429230405952281848262873131666492004408153377262884774819301850272165633975045751430249476522614165351691228081902875590707099352393662432293109204001486866659049711747165259934969519158596348428318398294603832506962528820565795061456688695138550264390223185871372224167649636662229289684228147986790024507907223109903024910846411332)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5531243659042692972795885811378764258543299537,170161468306592777276221595897541127128,82421953375765762345429975018450545635,1712160680236441026591982180957704880013436816822471480910088757210091,422944090020463695376552357767019374465544360027573656787190901759]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 430965325373997769673079897976523069318297750141300169356734115498083261511735588397513070817842484129135624062538036226777165355734755825828835887548378670433075057740244857298359941792435904455202564821436315298767293998740637532971015990606037539532816658243856647839252314759082488488359829844534894070543971578424511771867635635576994459447902985604817464006383961633310397570650431416703578951677896613198949059895017584433757126051225602895095554799832930819091489743828082575899299220562142707543729229988593586515081310377580905942750237947973590331976727681099666342595630955022473177128496396005578825386013018774788890859988783890664739440561284005552251223394213380254257253709126290397327377453335041044206351390467176478777612385066847548240838384493793301302183854881812469279989924614017233170036148459319009225079124157298206038867633891748456849474658853316432124624114207338441083484757783453449927641303467722663421300925868480562812952685709704049492059747974273662563627394333427068814449859692558072024849164169266160445918166213799689184045763104707066931556261446723005061567328696897646176655923155398168565776386851085829362715888927675784573426259161318439561548720625164004327374327393091510877487472921321747254341773332098315634727358370157869435167289339696262926024955057433977179190296308583789579049410765889688386671307658240039675960155005912427258872287756981676086079568203948178456299626195982759874456575231210343662117846182070652082279106849226308264931641682394850690918619450727992480007208553049537116201752552953004939258480818627126040097378903657479940859528246072972321544455891978777307598595033316903471772773036464120197726124308780064779909862873644553134679611355616701117312986917861863566891881072070069518813098311843344811981227047561262542500216656071077005914429722581371513925110102486428914053397185705664957370944426083928921631735735857281731247856017306318758752828650328537143631815053720721720292861374598059689720893977312164557002905383709549169382803636466483655046074701266187665203131624873069848229390868487115999396816036689606951273272742704629528975420728090958281704721568834096954903302138204852068599525407279939078171495567284232656763618282243668420104462076828086987293416717075301551342374133597227039297182269352329032842345893448678980077603862640888768812425163174746185672109142760068146536953452208202153747798690751073980914447335395349972727331354511507116464318181917205558897574751920308688313790442173615374168792905367910032965319668039617655685321003050614763424449752538614808150068752858614768871017680688790586101937872386662994901148417255829132107201588004760330420839618094252981274054669940158259438296747023540595121980097260562054515281840878076)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [7847317132555608342754781127698286363026113341847342869611,371195478465585697427136173242690100035225631552859344,3367308141019678125708656045281,2416724943979443842336330509549,85077488393303639970873769544018357489,24910506887752249085096318859117882712709099777961965782199717,249912469606897050685832703600873991592,2290105207958240198059029790557662953838474404488762841660938014991629610695945652,2535567187750840335532506901954,3050424501787622185336264355267,207397146617340976614510979281502816256836812568249567406785609392269998060149722887384575]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 414100134462856662067897971766643136448618512186587676729471783603215045269477176607104588642517199195641593074006482462552257339542405720888106747947628484279235865214430523014291570904814548171629824363844566052588138217061478202700244702210095891176024743191121916774311219590496760069730873182469129779510109353004559901541106375665356877679281437494157408020246571197143644821585161384399898952626224756156681482389501579376795756322457853860530878084328098885838735927561485709424966180877291354311745679920151201304897907087774891242636453283237412257788550753496684949947747174901206741686681853367551903265224212315249727852912458185811534400980339265028651336986173960509692782588458245336911560476383279144637747619423199930680731226836792736708553636237130098189971262496878271898062427778002800533069555186914045610835927496301154364851212687382221615920765631919161132793675014288276294735056798071340203288140533809621870196424893676653792980860339443405625220314826921214523408961626293590230339211258085566137941064062393902190715623229639879683444235325826721318753238415389453160440328395071092602232166966621403432398691491183666197417302583544307232633187776609657132309309453098288959752545445268672315162119406272146266130156450312384527727118904913049073828732920589715339309555690994822022877249558300726509131454305487126375300241719966138438397352684971242318398797761843306795855937862343231277997534895902988430806821062108664968432141809528820718282364347840732160358474401745331773023853055239318885924897177117166509277444693570236194508040432146062504609357246815868699669153042730727565443872812534359948277967441317913341939195531660338109783652237020311040225066675561159952777498802415839042683084813910184869585564643075702688646909084131403473045994273477521723127414571800829594313589652826939638707378756691379542641246618100775579913000193119787003714206473069997200348338012865582288141325368817158182320648777607303857165054591998322371329016651786072217654613553053969262690381990667521089375940708398778015478842562358016287673039935052334251296749120603155145882225063651173210375070693702587783170741462359851558982477730090917981094375830932306223325098878385849725295288126898922938728931718151863559115534915550826290300666078873378877349248248763510862965839453771821449019043328429883084988133118999944990029906268717104963072893243281764297505664614703452073722960400902961674879498880298934004324536056327142131773234658867227884295668472225879589372634314756333358704519624268590696928537073384185721516741430400711698178161394846212952162014202875031986229448730770409806105245977687148792756555721357612547772078137973734498908007417152456297282401520024781422615720125239186611150149313928950059438112674141269741815498167195560433690741125774728130037045950541222843625313)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [2178967915869959563756218248719,371195478465558452905114810581286489826722623109885700,44195406334904635636648352352354450280671397196923766743133960,1881862310573575060661037985545,279811905220483191107787495941193789206,371195478465612920016489848319767170003820173009776411,43750021318305970847209874786795091184040707342105308335916159169537247145108415050522198037592436564,380176041811273403153938754147950384228879212562509774,35338666936221256657079233208933059900027184398463665067412984650054922192,362036716660206832708713729355037988383189179678108884743575728105,236973665168668606029393899,934076641958887832995013478583666961315219090571828647268738545752085731862705076138864834360111156850687]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 38702569530663649401351448034191834006811103182323431377326062952411533918382686107199816082620582265970785939225594508426288920039832998450040795234089431619259525195621629661963338305003901487764240506402772431378039682899852220346739264580449566308507843906782215780611007260740407757642315201771581594208808137082262716603635668598041768169077124588722646075874491872923330049607531194449810254413495574093566358016657776411701048890639301007453061363054116923514090780143487156899554784230363114402797495260530653522802537428513442202109311426395554841827337882496878475844183572275631500421656985845235402864338190242522568868186015438493746978900326034718398548741035821991954409457113512203948106570589770306381299837239151124213774780407482549884937957961865813140633840341575639017336658324222956698769753933219423909555354249813448417171702463920213810250179354705973537191794407037034396473856195217811482896588241546752872776005218906274673440141360114982809915612060077689123019620335411828875659646668665850283609754663152316899719220904747535400047594174199172023801357170396145052669989593215748014503551404458553987284431650524701872765318478092535476537982679329715188807268869560138374803985824923647813699085160895370538197744404768822211796539740502402528808492791596548269329480739974101924470670802685376672158338079750914523165446589482402502913298317563905347302277137615860554832385440930154571292465588846667868946430313837421984693757826895258121799810002788473468328400079975222100553979839600138770454391577168068509757239126983165268251579123139121060937914965864111002495575183086903634070280306135811407808644596642369424713428198830191897585861762574759443408573996198275280821251295891056558223078986631640012419519066808528036367473351795260279544754228512880134292800330959891529610542177160893701131676381199946223205419976772530668211978752321594779038786731079597328836331517742488695269206788267735117945611799989279111850020477489111299722946523533155270111484511237360034565061500266189460866162405347255664893067486521053204510569799760610487203057342088855174749169346037244199522638229702069266696199522105724635750994717052847849130824822084081271378026819612540399561491629577005340165847099881480190203130028247262721068679234556947650741424941057782883305889453720055733988651987034503518301869003219308800210248047517588794507415735176312010050221166042117845332218479143104758214957667119731417245596381359387212768715457181797273765132212441853840946854755316139291859633805922059740742512686779589195077768386759906721636552071392979722442883712221016771808063421915383215945740687082353278580890106261310485165703349141936593464726473510047122486522692891792603356665955597456667729527386449642739846411631010995092698676987041149)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2727330706735233730915941801480531066082447581494498736713582656202559792655528161,45311948054877740833143897776035948449781864624498,25962752021863400093065536189559155,19797493822388461071114506871927163,36963498649573697242543401352765903444320412688545235521925529,371195478465602030980748378286518195193219121705808315,43749286987200893724480429575218734433568561801078976026103139418380406492325871320633257685099377151]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 529134328150722262541986328765984309538158108517046723301128833955716521343508637962686483914660403707938310930546199846779391483146832359628223788733333223314163885293422337320200232780052915008290743839716631370423114805045334785986603810334104093564276682047546741171933340140264217177652136417012933740047397303332255721060991201718148296110215926482525878176901920020676555628693823179603513545939639225960932912932165035436107958113194528042281459674907650674237286507677810659733449140159335777335625741341156757890939676556950967519294512292273731277864770175050944341738273537442736902088689914347173739732606751069140640279096468687537563659494865416427751062975781401109623056638873871500211436466245013737473113236000801668705899272307401906829373590862414521831004038139043429907090902990140264797714248022578629482981494366550061703893759214373370148419498746242951580601477050611104874685875057323548027852455009446122980739898455684103458833185366794451677170615075742107096730328511112841496590362150284180997236086261711233017237380734121169391067892637814250758821012630900598638355210113911591580295259921485207006549158415042469144577101257098606083983179626004693044718771412296129225141954524402296120140685961911827930445208032275275075019333671186771245665406841892676107943370638088141217908575575985431034255360001419689170075108164487749309753997311901054014446656761312925301618365342496214447008076939036159722212897781599405103724005784352787832819086946477215941651812660237869778368821499619719325625320063354198222517252502198013683071688879186636095446135504047795269567814432270084984223601079894177271578620160848564186838339312677902696515394497285562313458670180864513334988967719361632445643115305534581839518133219176303443968360705175097250513185673828344640238131100156447624403033080633996092394374992677584686572383681179436129995775884208477739457180567390295229905022002821295369498030693142770995818996850217404330317719435453104909169832016285911821353600851349842195916282823803244813317148664835064065950175461936642891250577613753144696843731025604167501945029079484003783909622154989803545758707919344982114675961337138225981675530959038361386309425546035259757593028485132249867888644097311982313649569222376930119665151907443331152712933530558200675169395857178811376426965583729799956415112233171319884387246354809867044191852953484602329816942611763538023509720915560654233130777373222971350375252097628506251768568230128029522896986104314295255861394917116059905826199276457041161514953044297772371223564187948069266853009447428760186404607569022658806219896548168470552300476968128991614359052416539931745263890213021895413867398780640677354173811235731589300434759345209072082642051776688824172166351254272195425353560)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [696982703249649478249851419846925911847452,1053714926436051584231522119555191703066978811719610937,93506786250550918250223336043907191146472768936645721721343932822299109301679680758379192,45311948054877740833143895357889125286547143422831,25714049541503800352763132711826676130245024249440646337819567,25714123110278362360422719585166191987499157590557410273162161,210649493843996135680460550989230680404950982028324804938982126518,14136448234049189741722407888006395683568405056636875878332659316885189566,166171350073457306536847184107223806916,2188830332411011711980897465287,50221424006863257162484538711848630514989449042991049727603659,14136448234049189741722407888318671461196755653718486937716048308149056494,421107011679991620782040472536701742266427032815075342166072950963166570912924127070393162896744126772223]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 766947774873427259031550784509113428951022866925920799710061708189488100214411887971014864562620500002457892554997127323220830065454627535761967685134343801520659804873091580965838712189135277590343037349811365227248988465816843256934587871511211938056948641357106559141403848600276622094191526443639188947815211688820214594787297918544896861999457289222822452780646318300703569208707134535396076438089636407270130636367529841405876965874502207423927607098217362977933854852379619790735347674902858092011271792736454310301590592302516427129169253423073026410901140609444970751552218629089184705368326964559240132120999120300706991585164569551223200291902682703629399716378678594913695101856521515203813336654608817083193255420653520033250795729927904140156639349343313832748518430074060695432904880315505293713812466828529621864188842338239955935064689018629123490606589310763798665352116097092345436008181601849781488691399419295012365571386164727303449923018367813817644915010692632710447611285882769269947573000358749255166968008955582482017234847397851481879943808136067730784020402097308356367111246558590785239260726223459653946465737596972659795526792660215597610435326044573407614808675909035137301141878060679158018461137847065038694187146255529752544273615676408527646206019717758710989536132140015909842262591074893213673017138083323742745146350438955228855153743616471640894877138058667190831338548694197232235251459808171584735568018496567112969611532897114691623093341006296549241461483216925943757309209977160305107269358258360775867339703142815631028777757702925339312410933950252522690576848006962518419406976252717960178315602252784217177749878859740303117112644463634825794573369344491555417826426987321241407835713540371260346688473095838443765469857674392484306145227450388836054068600330281387683716217849198150089483217250428715370202845142810581722520186876470657527517349536255170267241251325630261851765113487383204977701620348203827299065794995067270060792220813679687562067132031307750363767246202488162174881260750232862284299470086202759838641604396125929140518139349736565495688382760184582475213279956721732592441287045449341899889774762123379315124607076794540518880891672239916536508484487712785394767251153326162007843911465293006159301459894222201875412763952967047675503634795965910721542991416069922120572471646185247066089467404382906799917938465190670466294749375660111182299460128250310793238949561336244617443252684629939926308995158316114166146572032308873256868554912955292337555491479071484712205511816051337880130576740594546967634620511337447750286636512706477153764076093396908834192930721486050665060509834619904063506043219455327536212633460548533685589195482668126131476454308371600593412071307468938249621366916357576801010973475086999130570595049806104)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [46773583638247936075490710532584861440658708264352,45311948054877742374656558553318331641689849099757,25914916797035808271147473801990200004286632295473836992919025,3451182554166975077495323209067358015186766019039410887166899488191996,7895122665376063437565833532160784341099378175]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 17773293124222920916357363392170922263931853544965448476721844228445364515183215672542035845045511328201734685784618823207584141135941571856579937188186754237618224221253679160861525373136385736841997031019122611495033821881095290264064086122277413060374037384937192637784943928807483294917840475283458110565558300713251160007876795003440890904466937624055820563833506790065828391137188382257420229785718297043240762889460017680904820933495568067778107400857903919524810507463444533196558547364191958370709297026132505473007349673386024909615934809980336206597653835976948354290851082129971653145965161015996654624422269188473520211331963474997476391587143732829995533241766276389273951639679572120568985302686886197963848418991848895011774252521426874590584705099404687977023324826622307320003906906239903356512506409396267236980269347777433188342106263801645862892157225500959708183044209170119282812547692843296887093531761133964240436264613145604916760668161418952415678539372371233414767358315478598974903295284969176517863847556641629979592172773680249721401734528008237599989689172814374792492519800559041190521616260158871641012084654983746057916238157523265348156276469721817943850842807740632316858607101552351496057958344659051700652001294539142300520639109106714494612064008351896095724129562209162618896076671546685645620885163637203643685125000003904165985515958813668625061424596242988098170244483262179816072288104623897502744209869484665791863393018354140875773184319685638070575292668193014213399624253058218069213886257943361111431576095129663609422125077747053246369721997699384439137570600389283272616852724323664876238344298388316443802785530847297248826906586928792095371360704387776121099833412146965311295053339347432527508276373619715306563632342336409114316309999324960019219319633512164506729357932121340649614784385191480973634873747761628404149769344215445370713133639383107922253009651336785435539799852994993993909488727264688124850611570369518983938431102494402750498380793959705164236064428095283377362248534494210682185453561901354426959586643578444812792069379347785582899065095353922485155652740940962978528374360315939252737224277696398925358824566863853631378034586089102143215396060959751379455301148867773399481384502755888025200859644145191117542041877076030747944526708187802758563993995076791535747456908054510151515678258687326796502607734330251010413458088949011949634934169963316880609636619311560666546616844728702135483988583004525256455197681139783185860027314319931336873846766540261094767778984737234069886642175515625356294166660924520880908665164599974959937218508883017987339912072823826855562518373533140039994483143508485056257566846742630593862084498454440607328752171333951253502216794436246517194436)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [675200641972984982030747725648533020374584]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 57 s51 30208 (Replay.Compact.unpack 57 30208 4202853920578458556005964993493092530328338424980906859790484930618223719984735902958884561115545012949889583511037512175870843177281283093579298243074004786017642101990734081706851714553475729057735708426196551710707049185786147254203388837627109706826051228776646702786913564668270647853640)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 23926103963743171432310575764240351248 := by
  have h := step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))) 30264
  rw [show get s52 30264 = 23926103963743171432310575764240351248 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit6 : assign z 47 = true := by
    have eq : assign z 47 = true ↔ Seen z 46 0 := cell (x:=46) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 13 = false := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 62 = false := by
    have eq : assign z 62 = true ↔ Seen z 61 0 := cell (x:=61) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (23926103963743171432310575764240351248 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=41 ∨ i=46 ∨ i=79 ∨ i=95 ∨ i=121 ∨ i=124 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (23926103963743171432310575764240351248 : Nat) < 2^k := lt_of_lt_of_le (show (23926103963743171432310575764240351248 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (23926103963743171432310575764240351248 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=41 ∨ i.val=46 ∨ i.val=79 ∨ i.val=95 ∨ i.val=121 ∨ i.val=124 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
