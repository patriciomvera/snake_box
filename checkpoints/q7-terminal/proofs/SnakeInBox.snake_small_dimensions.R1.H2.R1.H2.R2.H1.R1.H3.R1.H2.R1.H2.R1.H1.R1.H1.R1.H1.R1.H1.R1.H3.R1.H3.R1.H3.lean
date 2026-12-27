import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
def a0 : List Nat := [39464374273,46181904453635,81366276542468,151735020720133,151742536912902,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,420063108370485,406868430917686,420062570450999,543207872761912,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,204530908565569,239715280654402,459650896138307,486040249208900,521224621297733,486039175204934,521223547293767,450852653797448,521227842523209,486039173369930,521223545458763,459651433074764,490438295785549,525622667874382,490437758652495,525622130741328,455251237245009,525626425970770,490437756817491,490441517404244,486042933760085,552014168559702,486042931925079,244119770468440,512434434576473,525629111111770,543221297156187,512434433658972,525628574109789,525628573192286,543220759236703,525630184984672,521231601340513,521231599505506,525629647851619,525629646016612,31947657317,31409672295,31408623720,33021464681,31947067498,31946543211,31945494636,33020809325,33020285038,33019236463,26577834096,26576785521,22281818226,3664450022650534889795930886259,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,56645750914,302267762492004626020765827,274910391472260,266113224183941,266113223659654,266113222611079,274909317206152,274909316681865,274909315633290,257312835670155,257312834621580,257308539654285,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113761120409,266113760596122,266113759547547,279307900129436,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220759761060,543216463745189,279309511921830,274910928015527,274910927491240,274910926442665,279308972953770,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,552017925607602,552013630640307,3723878398533908750322635641013,295011697808224143180173502,398064284766404,398065358508234,305892473645230301950415053,468440545136851,30506893365331175986269552153202903,2416735833167861125340178551001,454574999821002989960433883,468433028944097,130083280804198016664320581103066182614669075943665,3763492480381300689685440237810,36011917996005155180790,28883389355891336869634975299932407,345287726633213,252565733509590738456048842813805072641,111413072130,102286266627,36750057930947762262279,113023029512,102285611273,468434102685967,111950074128,102285480209,111412810004,696981374102783361978077160749058582122774,101212262680,3733781917667420008022474756377,236619865813851644096680911161841193245,32470161148251430588703,295005647095979992025796896,250568889313218673551303019961871634726,297431763849446150641553703,3723878398533872666546276143400,3723878398533872686337485443369,33207976841616005435692,16771336546733791791863159814881778714424381749,112486027574,101211738423,3733781915305948501027127824696,28558900489821163059899554081837370,110875087163,94768959804,696976719776319439693567222224401157886272,27747505070471363116819264557486401,27747505070471363116819264557584706,3763492480381300689674971222339,32470107067667943395653,30506011840789485334709264214954311,30506972598331164416485742591906124,3909597323735077197,3723985993964926163634930585935,111412285777,3773395996563080669823899799890,696982703574168056091517481936670884893014,4179440331810156906986159477084,309521907741522755330183517,3763492480381354750475570647390,85080571636512317136627024050283909472,2466237714718169757560147808609,257530126738967899341623652,2468265072334999910,3855294611787321703,114097164648,2416686261009979831326678323563,295012731510465797989470572,20528215269236653302680787537269104,295005647204097169408266610,33207976830610420044149,30506893365324092436534248543588732,567352831906176,39195906436,319167042423459685991584133,24795162540335207420294,29517817253581004345735,29517817271173190390152,30107896891158669955465,30108185147923100733834,3711348765417247116,26861305980577678692749,31584104822205959606670,31584104822205691007375,32173968282603196322192,32174472690159777059217,353021097515452191935173010,26566410312165588341139,33649960036470056161684,33650104151658132017557,43388579648772437709207,4143711926126645657,4215751927441756571,4215778316257694109,120960507810206,129756600832415,402469848453536,411265941475745,398071264022946,402469310534051,411265403556260,27452034198080779260325,391704363136410020340699558,391706724319651455163306407,33650536567599693697448,33650680691583862575529,3855534333513404843,4143764709665116589,4143782303461773743,48701314078768254816689,4215848693592887731,191337842971060,200133935993269,200134472864182,472847183614391,481643276636600,468448598135225,481643813507514,472846644646331,32174977212080062009788,226526510551485,508035851194814,516831944217023,516832481087936,4215875087778288066,2047375332365407694500056957029581749096900,4486062474086584773,109264081350,8600633093964356975628342196834762,3763488852275532137509664199115,2069153403604909313644324564816465576989132,295012731618618168333963725,899405343494610,27747505070471363116819277444059604,19797870205724148533510801257304537,101211410906,104429883867,79196951005,37635699906033354150367,92082573793,20203696715578226576055978371224036,138856394134090651218749632961140965422449468805609,2416692306082340262381890441706,4139811735620833014505708589547,3050424501049752422387882791404,2466271564641623431916009689581,301058098604371898172445166,301058541002038669656855024,3763492480381030438512956445170,459410703171527897864081908,3763492480381300654490598871541,2069121502376488532259658396730630276780534,10385851615283155049269660640612859,393640733708797,249912470448704741061580530212209955327]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 6389143477418787296914586779037263509344868852589895073199217035956513411139853281486664348659248444063863366813534543790934562699087902593679079107236703510688440734606939872896927098461772698855857547171631282848736787893572892638669008804884882439690861452553862301179648012928172419234314680362391800513934920956567758374191782363717578562131881984588799517617052834073066789438203340837800391389019588016706831308170454179300144275994660811407536065502466265160454453195679864661149472114155953079022281457673174604209820593561898290889232300351658801053518908687909974765538411255221404035975708632792715496867579421889607385045871094260602307889060091158891959008318640974571747491496386926502952140218965260407783516798029657554582036418315999925979802096698250246697805545556039236519256136608387912747702929075000992745738741439664314038147844215961065163561544758554398347663157520922750900611105347417101042033086060427633221969402320756311648247615461897400848468697946308001374138969213091779376671992890814168502217696376305221064996170236473878618871662244020105700448775010340913852958499513102133695956184930529923592029122703488361110831619034213166785283786472228530591165429864916447262062194535670124481215701998263107877824393715575627443076001299848734796961296535680999408431673177738891967633741353033213424225756900899186838533273369556977762790059365925898362155467450460332297258278626315321250107854281947165839387805228222597279560579833276347313134041200550429081215850759142576213616154758575787122457118774891565762771055299178326577430141984287581210875159457679505461157668651758680514718328785624048198977622453299215049353982052502188598043313763016288186171624408377280333539513160978882360648032231038676861316031652296225104547409930656594573939211102603730353058515769175282287462048566112108579503987967221083635894345190076707465328029084753941173658849117770952247474350101384920730035011919874291085794862045919422289203457958174688863091261473065722749556523809019169794440625804385177568456577478246759717036175793847531375052602618184479062458142971960577037322198733654000130333016660241338395189413155184259957706388161751158610887083117640749478130160415240643727691567299884688763738326395562248437961790441115755905632599941524193324936959291500578589763063104761599479551161203968493622786323571897427544502033914150402992203310687517628654264448341035380595365766469118446656496716703138689572016271223226046748510251899285058018436653754637239608513839596806436926167589461683487338468963289502172624284063795894336290483175815837479591623977353710293780497685898603978818027728881562536230677913992886822312630407577670593910424929156803711388354808463105119450958814093246751813735860702490129344060223628222360951198881113014308417926079130988202966580704817604201415009209560204077169287795214771150216995640565905539849411947054521653856199284624123913570847956157502085338067338338952830508753106343439884347504509102790951597374017561945094919165897835674194586051942677181121532707942739137020636396581414128622251469587511928589964835365479988598555375623654194751965505171807181175045020596511876028132589950261582042073129814505606752337899375158783149944627194174374630505331048641973207300116938349569523799840358950234230091872977748069050292665298916446855700144068481683714353112338916854087522344754929601950932537126542589881851354759679755842232278351247079434197103725237905246072488585145280390387959105274659056937046653522537111252065260569210181702063263409587255650488244165570955695722670123250656324403519471515927510012023909094213868186102319798006858943077574670293660685700699044566967561726995843618333669348225408722603137236821714217548145901412365906346836963655649506322893239672351621607931175708740149756713282442159965034572721484119672418175189396518772822987334593713790735912008849586186472497592519451292382449452297893295588671854945162470386193904867849994766142597543298916880493787391644069085265888767528225511052387541364257172379304934076640719102093402839401844442870434177744898)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416744296976998177242364416512,30506893365320402961618717065875969,547623098323458,4060598090105047969224826229251,3773395996563116707417011786244,275160580959274943604685319674409390598,3723982367187467326350918685191,251482546378110312668205576,113023685129,468448596136458,2416716486811801317281138250253,2416686261453242209024809800206,3496097431895766654292889309711,36750256177291491480080,1181601951116881242091386101238852461433370,3723878398533872666537954480667,2047343430893508856516154993875841633620508,4233764126655844893,4630230433353634334,88066000787961100660617647260485692011685762961958,297428516934245611226206759,295010370129103360006689321,3733781915305984529824146788906,309521907705489559727772204,20690533973234595540424794495193645,890609250472495,114634297904,309522350427347328759075377,115168023090,101209379379,309517775202462680950510132,2535609512109710710468713058870,37783526058004213338680,114095854137,112486945338,3733781919438559667069225144892,3486308759976618446889656783421,2069153403604909313643881680776333404279358,3773381491076774974126438879807,101211869760,3535711512562530955135843832385,261155133526665655663465026,95841587780,2535592583753909079911220318789,237277583079404843588110059891242177099,113021456972,102284038733,696981373615926288814909220071280999535187,111949288020,5709671412661668187722193006384028221581693525,275167477691614204853775309866681635421,8609116764865172951459556796577227566078399076,2466273990020326953752115188329,298635670749404501880967786,20771653708129330552812377542398571,302259202013680962824376940,1911588588438081488895001268846,2139403405146746744934171710064,301051014243997462827766385,36750112053307322602110,295011697808224134318658175,3477194559135060611,308312834257920928134238853,3763492480381408787072151327367,301051014243997454774669960,110876398217,82955899530,92084540046,1911591006289756746950906417807,113022505616,91545834129,3909566521305731731,4159589762029295949455062078100,79295429557859628966097119335723319337217660687003,3909566521306518173,13738353512688271525866665707454544426954265251,94768894628,309522350517476503427224229,3477185772704633510,3333000191993844391,4558164037853516466,28883349741810079809523764511773363,5296882335451590018517870320979913105499718632172390060732,115169989310,91546620607,631622565933907760608991022519300987163329,111948763842,101211345603,3333061788536148676,309521021829358088429114054,3377255183991758981856180048583,261157642067684695001961166,111946928847,2149306924869202491183758709469,3060299007143878265344639767262,20528264756611389824956225522438884,1176144145753431295097907438469287382356714,2812787166335804414872466625284,467374118991754543454083559489157826990769399834972441024391418631,279293744178296237845058313,181850196362342363446330721585978814716885528714379159305713984822518380630816,2505885650621626557101383455522,23855145166767780845938246640012190395167663363590178364745239165906850604,23855145166767780845938246640011929050333769743319769658939327824775222114,111947715427,680641835962463888170527536750125757371237,543216461878118,268413411801764561581708135,268413411711560621195203432,413470488450011326327755627,149212271293341977568314059506178918932630845332743598894998529705230390311233559311291252,109623774223334560447381530038862949163115940811641,38771892517458376868160297155076778969998145072479968162419597,538817878430606,2139417920077911419181570364305,2139414284149948771611616121746,1377628527707426860614413902442561497011105,680629206267975747251247172039073990054819,4732906017482072390696523472151823052783736743855905182646,2912019825740554068706831653769828015890016069532215953535901232403392,104450083465464845201250334948473995777501754914825889204361396293541681495271048911131643,538809288496124,680641836124752875560683749268301346640893,301056917436268435808064511]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 490302845321991808162379522501567551820120827841419450053029332402479763394472727593706567638135454968525668211515837748514255680246312628377485782885206747948128066111540628096347826341824949278168288601838724765284088589982351810451594841161458810859550757929915680877375119078692739035789538630753568884539078281960693191469495146904597769544912521128911160376226466937853564171138397101412899346160240478822105479098408325593941532236546613937916408981804730584804737625968982669567439147963678169905374164001703561485207648417308530593283772144558653402452229842408732373359796214465711583473176781705119322418077632535131335788771917076528967639188889772636458345991375203963619903932783624358286694359171215498812398266311814313799280839796329362828618531125758291648951327965748930964750279842190565429348270356953093453734193071380478324810405571530191978504497346518006909556379423465352915115854376050271784239329336659817122402144682263297080105373209730835103096846626038103948503862457937022892792417848588477616450169492785490540004476253446316050583445622376081805588570900522607088499526658465323809649315438951321894999890450365754328084747995208525917631897610338102519664379954215840757399814491608774151879894205197111156640701020640689720723472670435440046979238464950470300266012573132239140507354062627911700248648739923580778543590733690254162358643990182243887238394909642150280354410181673689833865869753789220373330521916948312011208112423656247151405006429675807357505185581287248026356660965614550229644210705373950384550262517028842867104183454184576464343443918536745321960472505531255662567123019370951652819903357231206396839570633002780751838007036082938105437975280652060411928907061373406729936687934253465808234341333095958933124125789551341886194211637821863809272136138097790220018307246462958291896036892932105057018969927194431559092455443342731684701345751812720301641291605612958682833198125140863445212865007103555002623339322340948187289358268134774227672050118826143746080643512635234632002333870522180695352478575430974730285986526972398845557646588383001121032998537138716886328713432617469487889242518551155969209285383617406289060968067311929052452553357733567288744559795636953214173071127964068943603999177336376307958396318811044703254224636202179050350118006066424524752773697639252566876450909271065422958338563401253044957735408264622846163407628214450960176130139846197060596136962100142130309097684460638284474123612412127716978431235084894916867430917199653160057236970025023046057644961266040188092896401200333786574883517453549167120518420926959811897379923085984684605143304537406029005568380496727371436581138010651273904804599615819716123067247506882586846868939276540120295032597763938024809256179111865977785997534895504027241475604301957745079233345855076213778547631173823306372321082427821652921902090135962186877491018165026928241586575110982775908705315350948601303022760402222515684561046604195225009216770843672808904907205982917277230047703991959324235079488649838937696550250259532872066244883414964436139721951893751186115222409696700041937805683418543468855987328304007154973122517194360795701142)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [1377628528437742168822289988157660675052547,114634429444,102283252741,2822658050524519784743469716486,3367343204000553657863777162248,2228519372382433058706796975114,101210297355,2139419128709628192471013135374,3733769825604958437173826884623,3367337156567550485514051785745,642530211840993306454961979872010243281940,78930054121324919837621354413115837227751898223639,383147272052868328955966046753103906511155198316156136,152878096391655033524834200723002758380,4053699299420673261,8609094984135233623635261109406720512901125378,32142316681939187621721814362842877869082994905942377560937750,13738402495404286789200062148796603257789748507,393664624465180,528174731168527041710248818772874065483045,103776251332241759998686127121452082000767243130155,372358007887384040822150445,5296942208058281919599348197485288689828912557129212499249,411048357058066173695497523,2047372673909416101696358834950747172672822,45199865394806502606677388482116943870011187869810049443042629,3477168178373072198,3477168178370843975,20771099036025932394994484458198346,3387150240349438969606266393932,4630195248981480781,18256080245173125262425025298732367,188757839645142328804581019277699978576,308313424607778891958719868,94767060349,696962762638974782824964164994150900831615,2884966085716032717207974568290605907296739324378092255906505496499651,23744164480485242075447245087173001842501228760440320811062252109448910334,2900654649509942783]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4575152262321428801657116619356789360040271559738992699852850549004049246259271752974368282731847189086492494418792877707926291350559643226027033968534748388106058845766424056692835177803470624285839593631203418439549626242514733958632412373647059659483629882036488875565860004155248776198865987456703323324710303620406885887121122186348253080582751939772118436331832452373913665287092497068109854690668231497313796613784866249194132035365391010412421544890186523290039152975656888169358251517386466514862368978879320705888324469965219436759915866847388303962104382972601085377718511414721731182869294671481562279064620505415297356681225749253153979855365790686528115450856582908551097935093018436323007783303700822110055624616369014490315051171201379039540737193200517758276250050617382438512946099846613191655059356208564292632843470556772902367285554064016639867447923940814924546057222875550680099305664409964313141503213003427914508921960586827457348998686455089227610293173966802688971722581479659041660998900247968033740157212843688295401073110945120306338405062495438463885536453709140988263891498773230715206237974183715017003387547951670476267288292904012202111989872234326879320821280087222974305878374065494338448505504249384867333541195880510698707904845518025002494142478912690761651547652695228452716895511703820348321699215836887903450063094824232001111683542591315682711518678478471550133827329178194462187886990311695384066661653447133760976161653053425365460090384471690759025471449671911977801603359021667111225416287182279422176176249691400557535091351574916333304880513811941686998354354780562917417837853705593731733711273509280578827347177413643071168071716117825659701228003862668562378010788159809374322818862315872242695432996271811756397537992431000633205180983570028476043554378649673287699478361072562173686433072748194605644088752429628144037122021681995745801510655158597071936407538394365405737838891151763709458573081004210541410383606197826794950585848809451831293384611882302049046392678022024254008081099356309406963452269193839610218763797335973511559945291702981810507444698852698544250702413354446429222995977357449420115032735533707502605358909481794850570029468852845849376422858865470032564730210573628063832472759346429123662478293285620034577617691885323831756058117848480264319543961278325669458134794963455365674996369370702236128312615422098370562176311752364102739962188302147349300828329338404176677854338501142198320103618304541837315498919857179142707198671931818349336645078983820327170657047407326301315284764923157832211596866413207227494887547075915246065370787936333342967336419423813190607309060296954934308873221865481670395786974523467086516236029012255288808320925564797107261723596192140393220214070816785539129701190642540075013997615231504211283570755484845217146858778667362702258319919309)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [27585225974511820179247453560247813,1050914915055570513117286236304709528458774,18255753396360871402765121683363352,272039746142106232361489999,115170383463,44214617548532536998367958494418294905372731020914,23855306954422968946949428480437484604499126041416464644302222749826946736,4053699299419363042,77050320612,305885389230775280165590758,3733781915305984538622387295975,18554916981897254793004451798469615983517800168,18376511022304555741844574881851185563831670507,309521760131528172884661996,3377255183991795019451439519469,85078462236196931347891602451451221745,457999539955047460155052427796717527479245919351904050,10973191800430587562507917664693492260855813941,673538885160910845210970912489533541127965465553016642,2386991418316611182935186610006,4159745713460026236618599176023,107434872860857605462472716869396343303999027316972711061081555828604111476713822576056196,77833928138350653030599411169147357321901862983575,3060260317385525874907511396248,128624811605354984672544481781511967047814637557659,307100218765192804948711324,90989450110206613217050088868615731601390410078115,11106990824445363494671626174796391288413034408,3367337155239348846021986359209,33588541916203553834712629387073453,9655298583894582734454872869574576,547622561388465,107434872927561086752504722582155112107640792373766437864537054823800707350956726320338883,696978713618243768242084889407971471792073,305894982708713084797327306,85078462236202976420017857306657691595,355472175991082728997459297502581583210248300897757478226894657492,3019869498896862763680235870371253424681102885340083108856257923651550,12203819387936018658874033166354833764550867912982071742938509593125927467954601334783]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 756691739799113013910508653565237784532704403870177972777301848378335187444565841192238233278667901966595688102969532878193795756924504757792947729972583487205579830349866204030781851746794364277722222544641977389449955004828716651892380924258414634552725080935868530226027967726606321570681774067076085418944237615270247971781382346142761572148536471016099759377198702048736844188859701166237912983850895845210950439704220990683138037544680929208624911363267747993672026103505963541963822533288475333775677459737646216033995515277700272341503090954166358353988107787957738434930011891906222012888063429464833859392649244255097037758625101199906226776407250174428587908918451498112803019060367710246955653188087154720411526540819732378038535293581460652520741331864107879233690536877150753917542452704432145634036017295210724122773799975178512681500412061536838603520751790746123516395654779376435049025214641781587706121228057333787573832400071904191093701508891401233311563135980656617096792487403739716068543686313010405513085094161688045963038608719005152586123125755421662166072126348976664829766012033233369574093929497219010222342701383630489746432132363679576106590768937474795680603504168323499193733544104285105560536099872682984132392657996007108912264603734077230771694292640466476729555867785792454967562847485532014347107945064297553801000556974539999955918720453490650225241285016198855818889449916988560818589322016321392520301811375581346207055408305748397258398563513352841594654002453136349279700649517327690121985325378839024695609269784645136559274497870513117520732280364392952607755626558568290454794295738100926231941508087497178898890472467950110011094547192665510520903319795160133496231101654207115296546850663318076427733354879878525272060920608065031408402850915937748262862084989930367171757605961513501636661256306138422231228317765920385873801650052875744352208139897109686123453295423622488801356960515552134584445318295109322621473461568570001836196744684716235987396949472408524968744250276767557152773961848316459722596057545295327737160353182658405464442866242870727561075434508278233909793490825082932730804680221796720839694483527029115989111799511950535693431528164184101237315388085983078991530596295304922606240701333326473907890644188213173355137015086660126476923254045598355860513286737848868189284344776697552103350097850938360649319153518151013733887571736791741487424404167380527270956377803468328025147662834071616126683487732240333291429055079469454804190691168539652732317064850990426473823893564386909496269678741944136064758152486170063166594239501818253689194466009500182369624985472819819567208141704659004307316030907427894971659771680910437447848948250915590439896959529776485341706030121987989662043616337833467680884290748138923880763632814829220441173044452996671864283421503966803399682518177369910115161422509506555773475156116789241)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [4053730104537192486,82219102192493999659364072259911539739536486701111,18554916967939630531829125529330108263934957627,9635081746327066922024047902713458559727835201,61151628056168053934245693527026964685,64474698045630343616505211177727826126,64474454488311732681366376610561136856,2525703575124884535462131931439,261159709220025824889739568,295009779743183624014010673,102285089074,3377255188124370147898277370163,85080734143383198393100473984323557687,309521021829358072054552890,1881896164038803480619021932860,568768215635059306869670026304127693447931688839944517,116241766726,3377206820907361338047855204680,2601939307481460817579339449477497389637603782437757492900077953751371,49217774553627044979227865192590488725645171500580657003665748,4269795122701572438,107434872860857602812094276623941166365275174771325644011900170985951240798536865847581120,308309292032646041167403458,393664624662979,253897151210256208181926340,2079920626715974224237244029382,305885979526585640750291399,4053593746302835144,20771713123204816301605542233119177,1393962083753946938481796895512651570551242,1600904358339723187241097374660704194722712305849707711358568460304044144137116112,111413519549482485592151828939803148497380903774512218623458607127423577932296562183379451,13114608514380042773473589413370456928060177021178432389411817290630075945614351669759]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 613611663280542580923965975366941152706830814174358944057270387799140165934060079491005910998935922374549874151104164488073508104285837479974110096938413270954614351978650191226662659500185348167013022157958160855310814315557200749463301767907747962166692200019857649192795583781760909166000496635205235866617362324143242891925992285896938166243538167562939143824068689726160702768146192986687248497427101553516459290664575751796536907896789994099408915794014831218470316414916266423640938645327755902330531897276937091839429933882165738172347825001200853418693870819385776585937721444025281200658131966002396987808366754630160702796624954729663795918951294196444431330105981060090105358993341258069345960876580982908317291028961140546445575850617454488115191528783293063634518835738625716864426076396742186128949264427426041773767636392727845206410302799232238322955671679177872322061727068080239277109156020662731372172164736295237272622752799613301220399816742086386702145745712453041015384741774840317239035194286688810424922392143080765865885077354291227300406914727222395415616742015784976452274448411993971088299128203395288907025412115216227145786687416290321976842831549628271404770371487596077065940761915984067506047446321741714285805504820033009240808444941650748204973208242377428199987890169300093760747208347154948886676132770803065715545167476383934812363200441451912586006322994214382081544665088582947947999651353299172442268966805568270162401976777993931550040540024534305644583637209598484590574053808753932780252802902208446745271785696052779284584969155633630002076560080166374056879816574186625629855031960753229315080032184837635014421376705844168454663530745860348404995551864251571545399973342695559688146989797250633556724591521594585416269368404739004524346304052571423729894565870844405003810679009617158137918963210036849086183066641799713210171050546896421700363364491105786728478424616861960741595432653567653602583866606949011954796559842127439261700850659366598633901995478939052044967826476811822609756069248353458249411224261729722527457497213758726745080969955896008545114251368526732812002528235248997739134211412526719136314462277613035455807560786593715858468244997684091481024383971789863532780335353666853506241777065160377437153115588132092325288545733762246995631573271915028274769576189347496101522676294973592928024070738124821421715272196677963391549528612964963861468531557540808233561672789471347504699554253456755598612356799512641321250366001447873047821721871618212814936753973174883866155621976007308642028281532253760326808644838211055619826516244869496615347901900611280538899909294270618525514839196020845182662141313093447145672768178244745089235100670256602735004232108457306439715133939916721109806808826807500415236700916681572368604810661679964201639380347527004000397085659544013149965364082794361)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696978714916476474264982386933970236348958,4110115690790947402684741458464,85080409288095339661941498308821916215,5272233680652552959145339382385248100333069060181399345729,249915715753162150311537458599251679811,45200380361210776541299313262430305470216703479845683087055474,15255065550300759433314986623613685945437198968,111409928827,3387273555357886358417650162300,83083808856980755362601536536185281149,1225160094902656701037130306925262658476676,305885979526554850129713797,3050351964467305630943624698503,2535602258555117275268959967880,921974065406329482184955219815380119907061351070702235,276871759909884336913652380,10385792148216774822712206363859618,2535602259293131199588933606051,203564637007577396952493608838383654294916562112582175968827866661286660414160,3033346178407759540211338360567991758790060078641940551886979884948196,696978713618263565611306898575336460131049,309522350427347330101254890,3050424504443899282153278151403,658851136975565636971691910924628455463671,21431874622051952949448068851468762340579341731731759743811582095316718841925804104467,116242684693,2822658046391908618701372398358,77833928138338689491790191796451151588230958062362,113020541723,43391152752882812593509831553000145624330477811464246632029071,233350430457794278639737798,13600290559727529155539151205007676346666389021799024214345873366097897408653217373131,301058836167914263832042444,27747495166951048833777065364593613,1225159429233894267728608712877960985713625,61149356139072222536005628371969383386,165506411576917374084186690055894604766,2505891698054791874441326795743,115168156640,2466273990020489103136084237282,51427535040843500679735326444026683698071887380053054078983157,1225158764619529900286722265183944655772664,92084059718720658325525097097905213586610973973503]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 22343945006750949988317462340406646144850084231377175200354597978332215023659626441599744143275413658754184512167572950410973846273369310585383877217902611806458152698549998269117720908444066889660364204849495657258656753116601517305084104884600959346111841821123525977721138854770568092032148752072863926037564308157501730051013022945190566063206044909886800631751423977715879778040510598278477444367154219053268967541327205950778905845753706539514634505547080288606962318479592436878384546605415013143359133196188179156553891250565606593547300251966339315181800927322498162745490838517084583569311702118103206214918076821287654907130089564326643614374168510420425700703884802045422568141792622277767533861505482473699438571692695421656188432924315802201709787244164770295065228612432556847109555618871240989618400142206768345870581961134792484020269742214697425244588438908585106797485962852346416970303231545154764691587226689128177721517572055755535402783803776822798526437007181574724754840895949584805513231491709502242876685992218765788357287567208073002468863883309757662986290438997959856219522429975687109703464996855823238357456137612577271571684391024361305025105721562286059104643699200670357503872131183906557463130830805119515748878984221859742198007160260125116995742793067897256937897441585564636614518295145067849327479624545585565861670732670294032309426777203437902795341259514484781589522182456900305312143568793618172637400694084502336094189974716997027545833053946021822001821600662063479504709723907698000155684803484452775745428326094828852137448698805708641663564304629820817960790000687085475913933527616586266210870057578420986114050110626095452119731827751275501644095620835017045260845728055927932282721111289923424335509616660976414679506070717972215008727255608445847099198087455444026976109079126843453971483480264960566324515976322641801751932268178358579658415995291858102038356290503320994547688550312166498695624145914545144620420553206163529422736009581306994667064436567692682014738943029682090312354486030280160138279228428652787173567072690007393594476710203544454372532871804562922956926804547469847915116765238487407513136048359836100337328449916241733827196797660908253672583950129697500069648060122146047776117800060403620144983849553921938449697761510136010905922007901515074133799538386349669470274704512144201752093443466067209507440939777313791767264492017945164299290678474799108270142714337953698843600068073213969456145370738249985099318854170517169675281572104456042271407788504453924572661193888485097470633656486844927446747747374863907023628445967316988373316861538821013079937662750450936833543198412358872972058303289286909266388551336562137512329942918091947602105962576621738279092619508444924979796723242021548326795656793291559721500584734610265109382497975108924297988371276185365923651580277263879728157407602102742407506122016062161359966307467369467496172)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [233348954123678873798122548,11107099720120176975757126215014334220005678141,27499873920603384144374932220051057124478743089772738213066699163925093440,4732900028978221266807555547437747575758015470811528698946,8311326890764898800528036141799636150920902314351870438890661464420390329688683813584715620162632,90989360907224489785402387625394350658097997454419,3733733552221550857218802981999,696978715159736631650144885105955707690096,401546102311946258632179258794894722528755293657734571435049229442,20203399551929437460196598840466609,49820596957657412420562276757851135390795365615992297780550885,696978713618332922894503631139159767915760,93547211785441432194737451414709401635160091401469,295010370147111160102132990,114094939391,46770907233016153437007574066540968177392605633853,658849143133859179823835915022408790711622,224372022096171702059295102194581802355523563810226108803063768768361848511834,28558900526089675608296515823443291,8631592621414501888886655422477394068047764087075089849700,6106108829815070205197217193631741626472859978703749651831,85080896155059930491191602719184526712,2525631025554398333770639777149,15254194488525728526929091183091071,1125508632103991030462686182256869025419969172814437764,1600902550082422970923996214117978114075259964269586455612871127965930701810179475,855655083749043522394095220026047064115753483960136543418367502785930608334030121490234875326,37783417958417406107072,301054408679120595897032131,696978715159825771800767841024046118477252,23855145100940568051984890292298831704268590696920019847959808236788686335]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 664948400739532144307228317239310412373023825790561972797495256880060804532793369855672600301901719540279613954658624314534451788338997542112647019669103179931365486516375466589315155484284419450379798144784492488398884600898626480804042056004611448236475665719852034737074166998499756317904826438859644605522821510227668519609711829027467673222511805515311501511043100006411767393677897198089890175885345608581950712396333455707850560022724755605256983194264869703304091221198857853186980072745381126720286588498964243462061270079950007954934035340866037179977102819898052960807204328745892358703010862969015302638137700772999446200874762477798184688083190635095209069654600259366156411593669608435232393893988539592119677381720018561411298216324301319989349422393052055408246759214195521771713815147220191464731056905969500284856288380359659123410347140629008261587109522780079698035987035619695101468914202731412698727851650901343193157223980206745980044244690453173637342475595516336064033394640005749852084142867147381658516952661837021035475987421137517675439249620913671260655496540567337100548827473982540699578781238408029175667272897532498026568565007336750993423269145004876923252917024107909618931566831959721167270998033274438581309576464218221039085590262996505023363170658530340259543494131861730093463566630598475333293290059758403089955097604032969056453938111122816594945270820372713650092639693062325286810165096978527351156890767015635576568870010014768649710168224830422718247311368374341514169336078553630538259259270024852073053688350641412761153835168744785775039188931610204476404026668653962648745372683943905247647981922466992635245129190600458903067299520646402194039373132048746671543937506698033730422053480519314495533900959354771852098998793859446839098035744741198519907608082530062426795508664702452924587111845387492224176097416381330990429525534986353992082889007903934775330465321952268673410120017660938075662268278737598527735227522428342589773506385240598709537345171635079352344217821024088109208347883588383459981634214976007594878918397309680590099859030674829156404718125664179976163880186061945360252843893890140130074331116750246740992850036390053374291796017974512123327951591462973498691514739833566915957679770181901084258307574742534794020574092545128358872840100682943279244380946858858471373440340824762348301232098749035871539623348154998875871259744383463662947644859571323720311839729563589250329347350523548367112913175282500301828769434996699480951120847884360748987570059534261792648031252310734280260462533857604805664010052194870255585573792406428090746371478746825135911280848512924251843794432194239003593581314826431587291234366107094991158783337368913987803363757953451916845726116227775339823601263497596789010857543124881751048843805091346426424651991702398409921950114332574810114924)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [52619768283174347847500257441417358252795163221567,229722176664692030702526016,20771544739177414800245473228103235,2505862676308218940559023152709,203564637196369434862366471568745174749864217997457319804297690185483674066539,24849198853471269131309985338637161708388751353157160081706374293061508725,1911565616928488776386426609270,4630248034129550967,2466248599036051936410014195320,3855518929074495099,1667601507802230468849682387520246880395524899526380865088125442174962291085811339,101209513612,3477185772706864781,7209811901316820571605592353542264435656244996610345601649085251574086434351610822849717655182992,43392476957746400812886938301017851039884692483470110539161240,646592080581637439808864013273992372793131183112855202,646577465386847278825737279437247130470278013257391780,4125695326173929125,3367302095947641991225313730214,2466248598445702087253022088872,4100212171067032228439365918377,18256308055159443653868521228508852,137390788996295719897672137028689649058737673772732,9220262496994075751611788235239567800139891714335654551235,3723878398533872664338930376388,3723982367187467326339911818949,22717170371062338806881139238248134,3260977809439727369,78433863750121253229365445259921334026,6646280920299101380660486286015486635077672722,455778612383807453159628563,23855145099294862578356320485424113788594321163986130268555235498052067181,309521760131561166825889691,1911591006289756746950906519452,2505891698054629703074910248865,115708174242,2822658050524411645567264464803,261158970269176840963727268,1600891692696485403499495588257448411296714816662423656500694976109874799752552426,170161387157154585189711884206973067243,2060181287704392399250813886448,1845466298723053797835120251034118415961081223716568789420947609124314017224597502,4630248034127585279]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 185307259866107218733264445892466420207578205649041921175090037889159041767433067838127962969520030338989239456694402172868257834869295197830038321892340889089019622937289306471966157325322488636434644541307079150991253880943580904098535507464189195821046298288895033659298381047011673310564922720469629689176153692593632621227481322250147985189162947391205752291585212464426587228419922291447885855179757377057088285874419114927856203399577341588507904696977695988557141779569127725217247663964534552916804165320999178051950156541834190057937148676627022459066275767244078911205829103631410192053003235944270183551062780902392806864111532945554619265379278204068955457724590556355651929592249385484438424790208466626768330265854120657222924988476707123846994302792402992016618668545847474292243711167826128191202364287025110589927271106586955103807056919811672488630517609215555442083157357588833485212285188513907630439212289201147718161153974881455518162629988161637038518996648325832386176500995576627735502445867630778226852369534501627578061562993952337195597208679622435564720645149544053323630026706379183584532958440100176889717309206850666718132876737012023075482951934190816433024044626755393285962760614078455584879948391976082586015020526928306401997786660508179326919729444173547411814029140233964150193813951396500244100845229225267347737306308086740471255135755921855918743734434849795125637690617403543511979404483301307423486656585240479658790439765885130879096157362899601001485128620353401731413144125640714426144306347998792261854399029846650186173484040247072292448289467725717872251846548403378620199456629087589370737887984194015551257987817966356649765185844261485823170805457530043061627068341367213873253847605442137119935389821183530342648920950552001395164464030298535328389034202337993899656573807878362142961376615795023854575495097974872583918337196120280618634206819763323983645834969265974428840012235188525111561597522729882479758769529909567237972351047023366235520175292946785884892482833638489332721021176300809572195134576232286315814064154760272934260591708243909704210278472419361507370930861620399472540414570772956187564757450510051895509053969143766786808424528032145826703219255557463106577352897662388870002495818590577906621094746847522653535871115801211134562387466004080140358053542360358732276692149461206490040319747261748828874405608381793837643874729697656875284977779447551006773237181107088979523404494245723151827588287240926903019504276932285870911457452910632009212326891700996483606311299433205328956479669993624336496079246913812794666806207547486220362079011594420500427677450807102832392295304597249894205516744074927097533205834918483391795648167929485064097140319628130573373770896718378361943352850458946610971747016826390025250927148516393297116855744025295367477377651132925733992132885401762007464262272900806224715892949796369)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [23855145099294862578356320483060213018813978173029224539227730015112437847,558584391508098,3763492480381354750471275683971,2535573240645719407059767664772,305894982168248144163709061,229723652836803212342010039,24849198876509939896368063686653966640481749066868469024474952844266053897,15165862569506312342908983744811828898358239501,2466248598445701970702373593358,203564637007575752251405279827357246441310972928200240089436919106925618307489,1838055605011690231160674710257627779861593350323440450324670825713414557342769621,409775835202414300213082995404093779741785695598229316344901935596,2466248599331199841589365055982,4610560655918133470666223076869642512705107431611170602782199412171263]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1759149590744688603161192788229653163191664979038426251394320410235145516911630461347958161184131670359430359884273903922275971408271970809266126440079736877073998886319449132073457660757239616756872642820123763122566657515837522031494048862622139794178333195771146201065079551393328747140388459909783835228988080079718337187219145611388056797535888509613296707653067596161269473355971986679154599971955460098240731832601856890596259444865842158035883107448608712240889936206165208280505743394615613614565295520206466837048658654646598056838030728506638432842947355772287589977625849187570639745036010967276791198146716003354296428308258153588802654765050856299252229206466758954999509048927331548895244619683243619324127226494969092413939702100639868817162190814611923020576785493476796446344839091520058292011217252709952844995180746576805467702015659525719572609352001707286854584169516341747672895857924569803896207303987390524899312161850784946389574110751417292935898220633992162112679572491318606854511207227740140503473716387135032740143328284960410899112476711626230888376964308769522551661531729513550960535495156489399187771492917084064865585850173085551227610485051364132392879800724905867758661742121942334394272659733083658776390091024568386314484381465216181013431031213431586819297773809618590869256445859526517707500174115666675035959243587239474381052915656309074936877384998093651375074140154959790773887552640297463445369139937987084746872941707676437697279537754005537242841359843724674118885612590127029687332555041831534372731304359279348864715491110289345579183484774905188571313869985374861528683168310695822894714309182208281979806120951512661693945682259234374301268374721897170048313759081408636480705333920036519875006573440301672259323471896441521782333217119752671597754108465210038862209236480377502605231639906260774682900493378827037950079681710563770995502938067742653862906033289099884501201534027680767107072318123623550302831969264420123992586231302583417390491604830041662589669731154638725418737175806821237949563323607165410715581160449728746425657799011181731178154766706085122625453042720187310851951329900128086814149858815210227000812407716224040230677998837650716868013581899125394888724067548390592912809813110060738793262161015172825864275729689732522106940025825369449505531333469691764499495487157757755610331651356454528717623291266063610916621536411211333094103343533650221200604642310043930514161856803883393756806110576328684558732594052483490469262064196137184838801698848614553125131269149926435591665460716067863662615756393318526567946831264195319255293042012286475758184808998466476032081641261044006530009624323601440039628197752267005744251888025912758412357606190379817563020029047571115735369753215441965097491864232382532080169641398686814586744898907247013272853)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1053661210185349227376613272828686402585531808733831704,1053661209739203637694624156110801687210860102890136089,2812828269813671312264406639132,76513321520,538817876075074,25070296340731645169339422460748361,3050435380791725033106872869450,78926797755130600375166584430310452606601948996426,696978712888096815043700384670390925534105,85080409377229438570808282338099340187,3387150241382492785279350121372,4486062470865822621,551988664083359,73446166615139714431902766307624391282892201960426,305886717450398385488667628,2228554430197661608127654142968,689534909984600939243693571099676447286273872841230516187895833599]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4083934180391972243905879915735927878610771248794614537483268098744893095247877198703341063141245391768317833211847229075578057145297565189829084354298384390696327467582145687489287481064579388020608527513996575764696259195984305355260879456890509348113831425833951550979545674562451273718284628934774574792967861794074126719187145546813020947881846437005099434498265826132380899408121298318127660347432555458044166440096893855859838756130382859577762199058759020508090935442063201354390048865376857989075413942448228846172868014670530939705757173471087861060425613845596553854806723968980622772060300541554517375164663799911159181393539102695855130206622862213381892431426396512392064635397472330905982513678727366288661989770223411581172968192801012650429602068380530986759964774164317211047645106437956326125741345152103297356024325135128172620782471800792114678831281451611838261131025152173665662942603199027101920101183395599678761314180661766046513906368769251892291950639287658711843080892063854117667443354238765252492492292190733983786053510750317547868227432927759746621107423634256241485523701417542001957091288005207505185684967048101851256268716968714081363070986961147460945108134417119742100920099481884428331998341930571377995184404393437252490279690463685548298195370233987811233151041716997523030909504999458131574017398175414845885338581763653385307160343940644311605061650851063124646422658576997566678030985286753969241390184031913538696392031514406062492422702750240963641308947040894483129882001128839921034288348994991901982526710427489664740457510470474248679431041344102743534402384023591301689488343802917412180076734554229919595734198492252817904899334181943256832825187107916242446062934661282721492163727095144212532972068836787293943502862252300747935747999731883051825018648284589011617633839839087598202507909522922407641939086315007311241704053020948046480856027930763908264096743934811686025362417036414110646982370651042473853545213231394709709686978313523895947083242145808470166927950195214305214712668149970990179673319066587265881082979392953054930527969207376986938505712869065206398602408887985090948892069063185606669488751920305487238150314943694477357555897965706934609457984582942988915071681742984134643919282161700980105395108905857272927141187133766665907230677121510492263241716309359539663684312733313819852900624481466646333949047219043264658275240894576436720465675240310799361759731162661429664712679762080855877546676753830587647234678714351757929002966971657094723036149394864935725071760557019953514729163929724540600772265167598318101904445388798735656552379965714464099189608555576066194156170596095905942338787124457328255329117100032616264526214616615475438147696496736773990657187987258508745427195644293621650935502305747089484285184597751623824686530570857978279292437008)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [5709339261842792167603463631169545181591676007,34399838300349620723728113476445291,4630248025539617981,20203191567123685623123961422193855,3367340786149004507199608333504,2047364698541441415170712255066095569478849,205376111140952779020607747143664018631,309522350157060982103778506,18580598800043134302099011254789331,355459720725380382015901139730446249832494062281020524579973670151,35274390528624593085704,85080409565408419409273415886410097942,3723878398533872664343494796582,137391190420599654524171460926016194129685206803755,3723869935315049426208776004909,3773395996563116707419159274857,696981374102783342633197795423546388784490,276875892503038181134443883,31878640050896728401267,19960169131705718057456368527975908,272040188053505202720515561,261158970233148043407828462,85080409377237906365162722457415198191,464033369695728,3405119387944756721,32470161110855148250610,3367343204000643734258934490612,355459720627249781201851074750431753747289967166313595414924928501,2466237714718043645774659855862,25713264745137949854739658721072868341589853399193556514678263,3525793482629348993020049106424,355469362451725650572971278437934506545728983250582525156736017917,2466237714718043650173511968255]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 199271862571777882296197213759334944739102499521067939638066425564135467151750539234942842999270014123556486869805388848625781100152887645828379879376751669744004167503712772431706768230423222712539853009368362375290515911447217850336767090156865618327254590259921600277224627131480591285158525649675713279302017932077333250355312391436203205192690775340307965861977496658013602159328346906054779730049606524890859284107452904649357982951847339854512617531062090733453319613221719697609173818187808221693935492816365566446899840292598972090717691136865497979263462675444889624663927156824967041851551954363857717674008780121029970028172579394075601825557293305573075447185759187286606368838785571882163771138674712495088032467575342992004407688640681475380492743908385621819402743686602751720340496830924179630967302846277789280212872549384709786730160345864988942035258327797618869823366361802553305691927676839632498076852727102551973383032490351822620083740875402138992946529009586645420335019481576850510653420345795134657681379939307737679431421663851552429600808482724285767287561898472311027803625029038292122802473587367738494288904331256432484632878263681797497252737447716316279337751391900605769519065723798416437522438499310319777202011322676005295958138420767642887593420905634209683619360732503175728968142656185980301450558892082390887771612416404171880505780133155199256765783103493968396511074346704428583593264927127411880803114514955992538877191672566266880538099543590524561354052014306906985601090132789697168081281037972900781075139661394792285651211688442141400864608999612698781270320385907120169736975635885960315626278533507479647582982458292396897616771628936820983880300727622245792520438919576643975543204386235110363899653095744006043729075255207172296751169782932454314320672272118673137613633195588412393800698461323183919529709516070845537265613499017477809098594843732357941643076326616400785687375136546933361458056989002332675026602627977711643317595618846538796113130402432788550832587753591690789784218689527722045377597987105841900413054681243181626631187780562847628461776014581596470751745762347611594673545633739325070408462486460969910374543111822575789540798553201970940136021200180250927784787394686606691205449677176361670928191644876757058598523344725693525548150970069192297298927848158295270775229403926487736572510489895688088498362124274930365799976562441736747395330833334568210217031057117644642391464913070511688222319688685229580718156778558400427597306565513388190601586649412236182057631555743708952892566713728833330901754949170668567479930002352979302498552622785620261970033045371355932849108684352354900935209781296370370398120276799316121765605064672912132755469497165733682795412976125136349624293409987265377313155441134975188901050855271656423870942797099603777273421793304883832170023877322140012331191656522451795703518692249149)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3060342538067312797524101572096,3763492480381300654490599138817,3763492480380868238557358761474,464033369761283,301058098532389076026009099,43391079178131074264576184469937149337765404342617410002658878,459410703171492704633398956,210644069618909178245507750858873676909577219870719017974384207691,408128521294786323965167060779148909838647919227612787734053300044,276877220307995825177274196,5174273840196140618331341941049137205503993691,408128521294849202150109948215398786971205871871967444919849756550,261159413819881673613485962,23855145171697866692159056532927416922768206601184857081894571295989999533,202660011242999478976018110536692075319725827952827717994908974116687011031003,123349823621162718980023827631344749599366999861986373298778792042428742855849082347497471]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 8917168192144961445128754821865927629677657568161317971224376542899063786962540317755689102087631099231825846568767939080106526806139924752040545538641716945118907675553602484562595033949927136537478149890935790193760796529294186075986675341188543467675550527212436590573879800430711865961295001003353415828788039519301427364693083928801227183408758159082763826963845958046631833607492802715101918420161407079733459587838607151134826112954617673043624362953633033607247795687934154737106033877681011074652618761783071901540931403782650435495117428711071231155557216196147252607193561913374915712611638617252412503189878911473752741465607234859783037991129179216067842182074869410728691132557691948695172646641338239636820968932776964443243294746036244623142791895028154608389890165886266660325473208313465650054525805898082663040749844737555618261672216761278209586677538070738586387113371937362504755195413746600958209694901760026867308601665367145971715886204759813227841840457556957767860521201000390342466904670227651214180511602179055490671613690726368835202153519398694719921111281236314218783619278569323266856697282732917982441562375454594901468559158880059074080425555792166866035315508500359300252919145807175330821224979489866948770519663300622408235797945222602706442618659710044601788707013855901023446016559382101997610928403399740075306346677726586429946037517060865494899299855850699081712376551668335758257566323753925716852701573204246643282866615773871201418673508578152520669149481406844888783905440043753251563584734240396318065580151131993941443109419304591118775116699184562261859933845506632633548417277278431556741499682496766651679268103111317716153436740964022094022575763521592474438560635865544154677651608522635054999046929569551212829388335674289021895330965219362593729506928453456829860911771692241328519465729936737832350703429568423775662500474998224202909254301568952297149336757355031965246131047479768379452561159246443769789394448643818268887822263490001901256106927417364129001155450460416905997612067261108405406270237870691598525418185120736018869066977374670947031460818931436282753282600807730047188955169482738337522590022475728860008193675621319400155829510709428076789300421112293536335317965981431858086467384356699597754740298897614371476416906054809327253581160931659933655630437378693599067037312762002580367007663244723079883590784597989290940955583414148327804109789780586529555428311415821503293009248598863875615212011587088961809034596856639726832563905554043694003957506969655248029103168471162564031145114566118348261086634692399357103791697041387425979972515149987979212107958945744289186294993580494127360316623686346854949517013785490819749202632905563942682682879321172198110623047081087398673083909088856515224224237278007428001718722067988873262)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [92083496987,631625224633317973171051116414000811091997,4630248007016655023,3377240671420984715371491240159,4485992089236023530,301058098586432271553439980,696981373615767782922593417164850370849183,4120019211105230444888230472098,3763492480381300654496773188013,15745023091536398202709564798879574753651927476,43391079127244875631398142048755949277686262781138582225725891,2525669720921750189614031710660,250569863037253999955964889059223022021,6081588883620296753996920344843059028165879516700310940116,6106108812274150975730653897277463975103779342655248574975]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 693056251731751020511638840910012178517283965163361921836194310625529547668627217959106060434210214785966890693229947845652584450430368005701705416019805951880021156345196052722159743442329524754466929649138325717803349966894930041694493872910822897741412312696195571364395773333718181902503032469517500541145320807159126955497759392091535095245668162366747561480498574927557312578426011254032353491814158788917878281310862052354273246938753570583010720168550012290920626574470479006496030793225872411115388692817250542479868191249998851379088614906385891854307205558338800172267441449771026315126628774867537472730023684090772624215642403834674618042597107174067281595088909061656418000220368198216292301970260870361778932421451292943142354468775947182690548735199913470415642157971145881565112926174813863882771590842911551566580878371919594577354616416891366639599431475722988956079426058352039474181021424626313945322015971387767414723905349412337133971770610469445692750500026305276909809945842965094167226263774941482956804488177197556380611277536589960366273281608867794319354172039017275952954440609076618919625515314825901104009620439402887447530677506945260497138662925496340815787811236208963733646454915958482901865591876098214856266143644080584668519738609532520124120793315682444702501954303026409409702293814103642374328191374504785136734865508020196568030541399270810928783244226651002069654574568532874971147028610578124249455927446351655939869270307245828656158736342153157065605512961598845687466854986068345159981254173282522242472732098680395877349584283577568087174958959967421123459108383133210348496310708052200103021407700254213112817974809133147034838049297860385293327934435181610168547811847360251101419614045370994364628140940864931828288524706697423941549204921795982215165090190318513781732777056227175027691739575845413658941627225336139192827297978328957865799527787485407196120571041314300941552313564165838637281610547362512591713577235785964808326209866339483523883649881313425775091497258363368443581874101363375172045656038877006284702546246407359733907956257410954740671879974455404554410148416765170576363332031496755546677520123050543374730604584519356453365828053841282103775592162279756483049678273137829517573356059836201330381751705409437102749648773076246036253095212525763572618979968968100096123084891643375912562925644363838888714624707787651733957749045903105724602914623855407296846478342616096032078267566650740286740317387856085640308813849300834132042280147706970925258212302203551775021653052356283394306138392173338745310090986213441951137517516690634145552056238231488958764589574008714853837276952467264186101907671117082070075131597119880578114251157285971462890804440226813973733039050020154630732272343111445819998509006944700698876186502774625760447488)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [646577464449764030999341110632187566722679875777505792,85080734143377154207030551772196121091,305894244658814945802496517,2535592586410618537690994747910,276875892503018377040210440,2069121502376488532259658396730630276262409,189425375231147869802389764286326647311,2900654636356610577,6865963179121226054114617627448670431525804199273784584723,3723878398533908695342758242836,308313424697861878548539925,2535607095586705494855033203223,309521317409670403855231512,2069142770024421090913625362110526580730393,275160580959274943605189786606227827227,277154422952952317414545497196648344092,85080734133502650473727616095751121439,27666474501114692461457323891501607,696981374021465526451253693130863811668523,9817686608908242480069699531582000,295011108088938316237154866,309518217924320462598318644,170161711527160271948743985524848077367,3909592909584804408,4125765703511386681,24989127030200700483504968248896059,10201053662684436758056521301881780821327232605034732366420,32470161148255189772886,37783490024808610933336,2535607091159018465829089356380,4486128434318420574,3763492480381300687475947514464,30830530399284500837729454481386081,295011108088938300935809639,18466323860886868800155493833163485344258665087,33798488866542830004869,16771385549389606205713556529441638531110546056,85080734133506275479650433580506327701,10884026937243248534613395312752691284942170833,19960208737324494452344765805177556,9318321265368873911149021615724841558600435135439221467871,2387020436816935488611519834849,394966294112930717623792741630351710980111318746054595409621691118,394966294112930717623792752522047206515926615026756779970847451902,257530865419563517665389323,291385068013400438760286988,24339961226686310250395827815459597,16770857370669050256147540917086097514274007822,3367337155829698741366789122831,37635573774458804382481,23041728506161468258095874416716562,37635663831053085715219,20771713134087215055784415351221014,27748544965491805048157392490769176,302259497341747723753040665,2476109802223597352983478250266,37340551996411657497395,3050424500902124420003460688697,301058541002001273374518074,35274444571820121533243,58490900147502390790198005455852809022,3367345621852282965716307159881,170161873984538946456008863840242543435,3060309892199630209352917986126,6277847120962875655219191857390331363529418504176117885781,3723878398533818651938318461782,93182014847413144921500177607216963696997201521502,15165884363526664913933218418854405305583414116,3367308141019678125708655864677,114096778086,5174360963117194696409208404110017364249684840,2436534410725430145578361465705,233954513109755637540777629268199648108,864220971412334,757354908202952247194930170391638943777203778724211577,11419359170177658461755825555295426930434812799,12668200893318138935789501846321507898313288580,11419337390112333528039775472589852789741235082,1245276865699453586812212320080529463196825756075961244,5608085267031294343654844045384920789214649828620541589112839620963301,170161711725259698357772349279891401704,472846642588649,1393962083591618358769424305634647139462124,225993748123297664182642430146966596591,4269801720039975921,28558900526089675608296515823447026,2535602258996902140193845062645,4558164054496521206,20771653705711036570010122649644026,4486062439458417659,23041728497696921485452814261300220,124238790885239593712611284340445387714005004069887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 61348649970413214685185992150333882118961711238477101958388684332729581311041331727570744268988631591459453236943454126579959694142697392068629174775747657872040553765919021666522342200663283970941736916138491952124605812333380791181490116917150855061814718266414036532676255567932906200226285682430609704777276218346944249465207500632058706426796522327889780966021704024950718744093203940321810658533472551438989250278554127165610121842077999333542403762061452955343253507110652620756990102372571348576653972495125035488163194353904247646225718032916141723243069919428758486347538796977349178095321230509539495801153130317988366709937229339961503956529009654557902782706894670569241795810111659928242028279297481719411217686500877865100748975454905585669062098981725989977633445376656777450100827707748170772782366178226543321866764174099223078203043715589940750888191672486036673355602600999863192276227682375501252628442446361506779370826037207344744380863003813452974202360876537293545455293434447970493129217933011315408655076435528716399951893327559098132154387953343995953687240952142660329181992233498808716054712100004857852917054019829025660720204536221704694168744398978892399290894734931675208618760598386965577758311897460087996676267086415302227414129721729936176777851582098171126219335655901561891552566140007457699207922284854205734978139530194383565813608948310733726550409430358302035704263702294864618960960197487610330089343771479601161456329589633941800491562235829798969352318088758214179699607840136843660475699441160922133632255266997069003105327526983134238624280452489717740195128372647538175571783005714218352623367222077610541964804097246452263356585166263988959634736430983318040800525208091823069692159124372261523894298985480334513788551722374574829687591242647977140281075127424706433883621251597769352320653775356067821609769281270619317052036403581209717386133489268948780298251244418199994413839437030953145052837801039530329224514659633521023090882049824499475257065764821376624640517286529166246603674853093085841482832787391270261080509976298595312528457852526602720776091731875829819236744580481129046047366112765365851229696445249750942160309217661394046037766322166545042107623724705758583771089015633488348628967897695503379138998162024056326311606715777449528883612870601620974567506549449649781448036018480079409637248861974750719194153886822299466579315931920814826943022105509694196593547604501466831610943564589861492674145529662295748547159993346934119822311792450040553778731707617855423185683285626764678698396390618809109819748527823884385427784702777680047233715659628330817149858371406309457495992730441124999462085244814602913711311815048556027927487561431113608981899699877158702188711983134513203477427523742915056747689537273900937213613394218007676537657585292461271456721868476726258112163137021007340369633346862152659476706862510874733786921387030635594366318296105817327374277795217924147429188170387337793574716051135765432693911197407343941073187477763113809380961041799057646480794496447504230225)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [305894982114204948635266153,50825227534324406755368259933149753793968537125878406918319453,20771653708129330787032541903138144,302259497341730100159819111,124604166245535766366358273303286643075496119250286,573443833946105382067212104699088250771341839246698385397946483397750437790596491617038353670617113701811,228896475838637517668438575122232889996532611536237037704688952438464287485439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 46357415788428720911179501687351675502451065043034606112339392519920073034048908529636901459885952603513739941016136814907913237947117356385905498647369648266494712244030316279775697967332338265660759909242279284800075963253178390552960581103786435934768163962272270150795109164874068920891416960598679657002943745685013934923249172243806365317695707444326170202566965179565965665839440817362375601793087907184427440679145673525749180559789225775359895077364406071729747971126610140377113808025379761578386072821543043554833296741674986328039276828049899090223246059707676446307661185533509275803780159785294163702477434528802935889580814270949355599080347180216718946213864511852957840868805875080902260806904367734814948552919936504957968637439161887667681367716573560011889728926471713929508675518749418637335890648129193287970955639357582701165646186203813768497249058308734997411276869405158337103842494414439371716200484774910616892678360564560029463174360812745184222356786791751603453197263446716931059268065246132431928339486564521337912835726802207094928867906627722918474714086436284402123448759402888908150341069025889387709972026349635775617682384967271355490561212766133205977782918725069198912772370727398749915304216052321014899719946681159917094999200650378437824056613301537277432565453777573510660299132506559916071153002707500420537482361340702216664047720877916423786720818575300742994924195564290878144460249968439348090110730976041234651461967202727306698250019178997158724881466745133678665759321223347275287778944927764010848449730270780309780180835512425834960292347507554359929520274039966441899848832718008519686297071367152859167331962306735596391793517770564529325165215390587455529464792336847062482536817894786001371953301289387094890209454578689940564821273994787143910579015341966200899551546419986601682140061346501628803583310618960483991518417816702542369562857977001827597925599787303890101736615162018276261750061893294695435303328247946857222884525956542196718007307390204771527117902297709448454003126034788453334557516982970255111060985699798678940946882064096627517643430394120672524919480046934546219371600894832597583874591906195315293183309504286003777843819163410551708174927003096865030832697185476667483693146900857533922848663035278617964901155785202344772108558417018556076006212970375688427408010239914204613140832297728258282190424648601968970720309865896535897871391991766688393363712883474571275468364366637161793696530242265431675427442664205383197119022848063926136562893475532840445718704036939958362715340838632811076541228883055627088568118884811451500882809353345640363699937466626687406297903199093001961488915128838681444660257132863850944500694880229184221809516036969634333460)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [22717170354137377332263135310556690,22717170371062338806881139238252051,696978715322035523773821349377396588555806,115706867231,3050424506805154581182138691104,3387157494051966750919270116897,3152895787706756643,13738620298054461313885115237059477290586091048,302259497341747719458074207,6204251407998584808982982199491401758702607295034228616800,58441194949686898077281,512428528086628,4817510920336914944484290252481657758326074983,2535609513438380744113234325099,35274372424054317788780,35274372443847674572397,9322408471700717018965668400616645801611243177,3410823282369443349801554042642918380914596868340007091342175367474899,1377623212498373719080254356883194757394138,33588581533914097254983533853290204,28558900526089675608296530587430621,85080409446566175637804836508893458142,4594223630059450080,4269832506096922337,3451289536271081566087060105274387729018703205997232314862646191337186,27747218134252147846884,308311653612226236653711077,19797890041791246993900453969014504,646568327210029878273364699268393706159249533293473513,3723995678507222218809292893935,3723878399419406515649801629424,261155133526670056931208945,3733781919438559667073520119538,2535609513438380717723344645875,249914742197525363140272459833973419778,3477168185889271555,162847711562510269136046826814946324249,49217995226991309222444027033905065381882890883090901866262487,1334056433762129096304667555602443489030125,16771494437746525994705351590124802179783536635,18466378278813644324113838854648459614403047423]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 2078651955606970947835276668695884831537231328711168326637584281556297236826348068113144117206268481727950538639035322362499499696271419743115924821602231631553163209670409489284430003690250302361144275218254016416911326312348127900525891108242631833439176225249676541398454305642947761792215221120102999252320721941988652917483003537629575015439794580417703301051051034089169100850652017449837393049777153741482294295805719210730332406393839275191655605004062292592542290915372614343186916403906272693488537509306600193414205642323282295759682182072594349341008720442558119164046391868006773224330156245934723423033768720974851529591460027968807193747296217654473662242599624645083283601610630332341846671648254198362682410122186477333097202344673194088883851323400504216182703896846710592604368614609949426769145889928240777949411208484039181982635324735444059099693578242262966740738433271002682172164152065145650680977603830602152160888402251660318453173086973704009222906454058882644858558715841041317409244952439220828052530931628304541037144269542881635271099408170297255401152628107770010371868615654181482821120928121204388588498779838475443194065210703537459129040998770525107779242930507781294439896673030526326368447494320412901398511676184097740401333618193567563987160729236768157553409276909433789056540373384430881457051011915425519900111205779054258319998614562125848692660157716910072936614445384638662078704497891043459972528582497003355901216290842685753478199007892372323914277478422497409211238850579911629123331395684008383491542220717249629538060074426295416990942795006534387836717166599911816601701479288402136922959279669026029144185006248387796420448049274569477693936338753777605367373090436885532971572314638380372040618583311225912457737722100048239828384105980814047151651238532677174993395584124326063166528384900122289766910489838872703432627544620428493970892670962934305054405563458325745420665494568082782754501718619272882900736323517936199020533074539986285195550735065824736742690287128425698120795331412469518095098461834664204822969823562389961273606845021213372171406144866929370833902794470929425252218875907560981184416144899013576215156595640236868729147149205922727040807386390895381452311614801559653474641362676916839808126891303267825689133937637373743519901553300676995436991441538304036059721254720559311971783203494493863462330102981899457891396220010825190319593057899926838947948047692825601388380985594442261197579850258058424571442727700900286392040215747626467046496616810728786749714568819791923528504761671713569837486556051097220576625316911697526228306272636093090963790508979144367968964566544085043477261392371795900377219391795183386867988844689037832787140098907876668169938681625418825435512889390972524342026421525327662108772153920934322873636453657049995310761373366026771819563344141229347493544047813606926910801583101)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [3773392363734387113647961419833,696981374102783347463882910898697907351612,403193816899512793454501491722858935875172922419888843866157494552,85080409278156758284847949072724275483,85080409446555289696609179166680166684,237277583079410889398664550437978124580,696981374102832885625458337764288428257573,696981374021653717518251031100181190553897,85080734133502651802055275002784919851,5709649635920062280552764076766525960737665328,49217995226967555538631489871167204516363054429252784048451889,85080409327713050205361769213288132916,2535609513438380735317409575224,265995560126508718927524155,169497097697633707674127224990917898565,6253339164198836135925627696149241718051591503641607844293,82218076064157724510445194916814339956953588871628,658844488645086475197946986103024988762573,20690563658404997016498425532461520,1897368297558605621662591684223370583990608514131611793086292480755780802281648639]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 30915405742088763496888309398072690321671085106559748568663678335984981268452004131354163616710588499753175034950773703517909800825648712081022515718037538692145547168149446299390804188322458027437953116800715053504352334601386554505049347778909890847776998185361674565865191852060153764623406332087837376167670949237942846854628935789477604018501507427880266947221855223924534292339916976542920031459935745724088201972862248807251941203403008052019637995853060190340872595639435579012558289796573611645597606220407083133410620696300320274958511895289484911993565284842998659211866174829185005110024963250651224564804338882991249787665840382672128561419858349679194505851640069076547677624071109873484296651702703613153301667579197290781871537560518689554939396359821579566150968433768049026943128265025074522338534537963052319913918907945335977787890152759768789683258412826055272066055011600219257605932155796094667933433430619317724641245001139416699371372705069812083127230172034080640083967739537227916645579686757103196672384935265647356436466902098538606110460876171259528513252137469412247131053560010798455999308925826738893494531680328979068221708775008069879842292622864160521549939525639033468409367226542029390741007432776194424118625458199790950535118285380702991378335338106642557821826682999846570329144240424764766330512424506135235361005160308643148509859407397333061454558528796558100548466928707124882210190685439250994489449357647727772543036405447386590188998489586321256198737639356469998523578216765000147500992940963005357164817997714549153260374565864701348431984957894119917907340238728039241591674401441620354866142573563303949225665054685241768295902002357092167289655663209536797041185694120503597899188925946441588874381425426745030363503176170449922993042630638550784176766014166725465488690570362368710245731173647816841522234504731561439820606358666274225450255083566553324069768279156966060486030807417375789515023161163303806833504752083679566308253539537201709872578973042028076078335397616369970160256261267240450209151371049002236640783881029337235131139065304075725092603417525184386139873747490796083908607133690684448164425738559542233616289970618636215615651627291292788944865258384300422213430750430342905848739261387622738024342765028560419124726986885955373130178874252072143748710830354039431459675132906588406753665416376272438151569738195754180446725924122101461712036284109220990746657318733993320032625763268498568441269394633239364201648983657117067778539994958959446925654515385416562399765422145963304639779257416912414639221700608053632683932510445671595268271772502673399729088985624001256377730983182821815191555821681754084981170013801061687168307049595761178832317657090736561420875794370734012700228679387817323858348601905644)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308313424697795897379828281,658847813905863385236999176147290465153600,295012731618618159744037441,19797969284462345950088678071251522,24340010744287881665606823780430490,3437809557915138021469315695178692495321785206655881686349441552233335,2535609513881156660471224087419,35274444560822589338501,631625224633337783838457141342288332075913,3723878398533872664346716025764,3370394884116039778933579328489517786307654673128187888692486577501099,37635916048028336599983,3437809557915138021469315695200472560646718945691347016935665138283443,3260969004756775860,295005056854177621121872828,28162535898440812069856804059977135000628577457952840628396497760917271508,37635663806857926161366,1388520222634896736173503401612723750876138,6277865081356184566142751337950961747344009166211897373684,20771713134083672740395741779080183,70000534797267178604899926783205453775291344317877051847864626381013700891834700258619722045369758719]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 3204201047592755525833416101389386995869732758238206605170340522834905487216280552161231189511823782351870426524201448845502253047228872950418599354194084052316148347867097011723895210979331227965356154917999929960981532829432791304845004849314314649881387564376420828206219784716589909560706703436878625074220327736689800000464292062212200420385237923178358446006853869629732781834738813788852518881757890744699295616035754779672868289858109169658990728611446432995268063969951134309301483196949791149584992485561000840522431586391318498925393015557439304092408476259505733484573568965566426051422688581557724741757023078458876329688919136179853262298975103026129992767564813255531354511619047954355900378730508117454848724120950350456183618402877012339287372359768277429674928806457325645697614199392638000844099518931789109069067721903412953233359221854234453989964079544570834741370328123673286788669589976879339822246369054076994457613687068469552537804780918517582775984450296178415485830532506203157615192129743417371819660886745118753108501621053383687123658156719718510801646863657880327477972773161826352117970569821577120946701790293973260903157177411908420252418663894818038157491833305708075552264298147185454277888417846912059123702127027192432092140519217695404908349531102972325899144153188997793231649789726926430144706838107264031459591970646409694003759568664884767289880625205434026481296413015504826454043642857754043872095884965467078591703293201092514170621211326595295419693208115945008096936738009627738321387701341822204185351076961952424819664794835003468720724700518723400218442304421849508149262994353867137055309322530786035302258121049565739516855417299418183588989620350538075713983820015930045379932956520713400850828306731588174436204972623477540687937151573809300920175523178278233807610001509659889987356359938081606222729850815407021374150149504078546979975273663476422497436789130401966537214456928268143669477136883435161676362346972825606464207980721189797059088167200653259647425690323770788995202078127910251900324405871877566431758485285555516554469613138939316660165516863096725571669072225837235566155000952568061820688204853391173315164211134991804435720466842742392619596536530391881176058524437869960218812123334606468603331854821785185560146157006661726535784546756596194234715434145523770764174392338071420933061960791413118226984761762835281957071569027686015279857133367860320564092739961020588312187416226482546554187688722335636814699746488263049597194100800700304961166350347431550461139545348889879346632256962151540073580563507997490755933593641343654420015411369814102664071924516472725067878094555564340378270329970887021863146786998560198830942438050381029021910092934928693393219514209847289338460427981795037530522312815387222847037067832124376936)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393966071762452872272037522319671197086735,20771713134083672740419935598294033,1393966071762383533127007692584784856626197,419654487050187746761391076071617330577328739836858666780323099716,261158970827684766871893063,261154690570570116933530697,93180765929396965399372434329674339281044310209622,1529994602086104729265390968916284338386017,275160580959274943604685319674408875107,41524357315114289695934617248509434643838996164228526332015320043547407472,20771713129248412454085742837118066,2525686645587860679074663117942,308311358410295443220345975,170161873994446093104884662605880505470,35569538438201992590464,4594197233455871108,20771713134087657903736380098131078,309522645683371894986716296,11419370059213399892184681947863272733923816594,295011108016880720856888471,295010370147117771401082008,250569863037253999955964889059222500505,3773381483992360453135567303834,1361274370817997264504687130654354963313820,3405132584229155997,1125515574459775812213600940895481980455807484165895335,37635699906023689303209,120899075936034172304503980,22717160465124173262914251029001390,28883300214535773545686455465161903,3367337157157936372267916506288,3763488852275532122107911189681,2525669720331399946787579737269,187007197881630782843170176285759385230421181285434820828729333385051719014473702553564346,295012141214655439283827899,26713858069393739003070,308309292032646025866491074,3621195402294604995,327668424520901,261151591571659518334743750,29856974738309073029393002677155016,538787542873290,20690543876752105810274801710052556,36602664210315654477006,3050424501049752422387882276047,85080734133488141592878647091749598417,34831632655246777529556,332092512810197,28162158450959949909993275408628348257019326027437354088433323536592286939,10385792154261403776670171677897949,19797969280835569518417393873237216,295011698258590702987818209,3723878398533872701730648798449,1889930461542349889505201771225134467028508891476997663711117983900740199345698064,2416724952245188607386301281564,230704401976339062336984559290018800138019885723912857996109854175250985923970,3437763481979654168122809733418896918162203301824231202934892915996060,33208084960996975359403,35569466310229545760203,1889930460990169705634426629303255197328402650362492644185365363570768839950349823]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 89949131128374006447723999123493345363689749123288405059918757017446757495419084899100692161583000725655390106799253644839852443593018585427453727841451192310519075856789125326304719275969915866206138259823488357949869295802238740113280757227385006264010073438802057742819391479118040065710794349708952932243774483407629666148156242150733887335198988587034810060624550266899742410826332812302372364348589356806487207763252039156521328139071691816118709472566973489398753700817244663910105459833945703456491405803226373189224333700207360197726722891989223270975389032115435330655779972468986978972189529123913125613487163703111049394502804474242590632192927940613036208406891811253673858227949819806753012233958402158245236756352453046879615033423490423310698323246562594400610904834847406216820378335347498382152777983175780211957915274816817217490247589383685617452086856806582285177518941551648555844679383043398103008561259618401626188563450532280670271866669699918659738430577874686347286950335234487155718266338814582062724311630460305258224037578784542781652331222779907661098451924088665911933028162473799954351349626507596352344273590654452198993254486628591517718820219925186272400154675330760716080576402616698671432123831820765773585873958407081838354955516545129633678714154352458231302539998609054298364798604846565020467986741724988121286200506486597472155402729571102281727836502013715756141649058854344250848653789005211418741805401629481525472972725424729761751047742313568956546704298496419709810463863624757247270805732917553353347192977145325258297409900915255491918804880819638432665248358203538019248089207616284231690350374499025459189437578263915636096957054631472082186972430835116089491649135262288296320206037574326443528521600555547795547575286600473774827513693318327146520759041048622869094936337178046341756171899421953435869727545252861391619480074043864429695840916490178231399150603323234035028959688349745319849974521217874719748226535210257042944081488810934525138830476688828630979688308814834228438568682219604507917356661398289170171014967751961062980068422203154404398078191801479669388333691417911071785387047015570616499522022322174766589209340512118094586471626999691563293371987051677446113395895677010761136894139093456441315734321925667054697713940221864653383636942879893605951777277694436692976707941684792580663653180798021228848051848177452933974182335332077158369784298125092728935871620701522783096412711956847113676963492459406414239878817551945973186018057259433780084944568286015694514452027019063552627801972005881117068292896503729978786044749195376880985994726553432669213138084513114705460610379776884635775872882493404916612629348379808918498859077606595018111867166585837026861554198463562649920686463673094391009583334707408409329651245001696830332494955463003977342630602111998888774256878928240373526480515802347693686125239863802010638827396265431485372947169497949757811163823608482036070112572464020593060)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [696981371668339547112164735785372838671889,3437763481979654168143636176363241717549322124592702768699529549461105,236971303337042981392004722,30506893262560675186602127021323891,30506893262560675186564740404754037,19797870205722820133627166364710519,464029343233656,464016995137145,36011575443127452579452,295006827147071980487456382,3909313615108519553,3909335605877945988,3909313611885721223,295010368921859365391840906,3909388382436472461,3909388382434506384,3909388385120892563,481642735679124,3909335605878339223,4017487970317317785,2720464469087762076,543190959208094,3909313615106946720,3909335605876373155,3549128999011890853,3549129003306858151,3549129003307251369,3693384928871462571,538792912631469,538787543922351,464029343168176,538793987552945,4197618765568030388,4197618765567112887,3909388381899208376,3909388382436079290,3909388378676410044,32469800785501563270845,295010370038993982719669950,295010370147111172987041471,309521317409705596817258176,538793986897602,3549056431244457669,4269685152475920072,538792913155786,4269863279803905740,4269929250501572302,4269685155698980561,2416724942208124122881864775381,4197601170159843032,4197618762345887451,253900693057180352771143388,3404994012746495711,551988125054689,309521021829358071515526882,393660598138595,3404862071351162598,26861179837974454253289,26861179837989486835436,280499716879306876570187504,297428516934245598341314289,3188794843964258035,4629973125887440630,3404994014357370617,4629964329794418428,4629973128034924286,2900529283439539969,4630107279459366658,3332927624225502980,3332804475701966597,3188689285478364935,2436561009454662877050690352905,3333066162691520267,3333066177724299021,3333066162690602767,3332927624226420498,4629977526081435413,3404994014357567256,3404862071351424795,4629977526083008286,4629977527155177249,4629977527156225828,4629977523933951782,543192569820967,543192570935080,551988661925674,543220756854571,3441027209423042350,222465965343991384744146735,261155133346521670568654640,261155133526670053709985585,295005647204031185825707826,295005647204097173703243571,27747218096864454391604,295005056800169633320154933,130083280787847178787715108692435880935307416844088,37783111678449780799289,309521317409705588227323706,229723652944902799149250363,309517479982482315373721404,309521907705524752689805117,309521907705524744099870526,309517775202462693835421503,309517775202445088764475200,309517775130387494726547265,37783219778036588033858,309521317301597208548685635,309521907741557939702282052,309521907741557948292216645,309513052187373504032683846,309513052259448690256656199,309513052259448694551623496,309513052259431098070611785,309512757039468324679857994,4269898481625085771,3404994011135883085,4630116075552388942,3405128185109559119,3405128180814591824,3441165773926578001,3404848875601016659,212794558642941571084334932,251482546378114711788468053,262354761052225871796811610,34831632582670418065243,267204780931648221076174686,30108635455098540308320,552017923553121,552013628585826,552013628651363,552013626423140,552017921390437,285334240503034159461447526,4269929250501965671,4269929247278511977,4269929250499737451,516831403194220,4305958048057800558,4233759698275678063,4269658764196853618,4630221644776748915,4269863279804299125,4269685155697145719,4269924872050849656,4269863276582680442,4269863279802070908,4269788524017235837,4269924866682533758,286549955228758911361660801,4269828109657061250,2540322671741646724,3693261792425293701,3188794843963340679,2468265085219911561,3765255598414247820,3765220414042158990,3765255604856698769,24794892297952102758291,24794892297939217594261,24794892297952102496151,24795396701117885364121,24795396701117885101979,24795396701105000200093,281713661005989285024937888,281713661005989281802794915,280502669871779273676961700,309520136601859309996357541,251482546378114710714726310,280502669871783671723472807,30107626648762680129449,30107626648766975489963,280502669871783687829600172,280501489100014571170838445,297427631382417280946878382,297428516826132819005355951,3981663682461054897,3981663689977640883,3981663689977247669,481642735613878,4017692479480084408,4017692487533475770,4017692487533148092,2535564777426914143719394916285,285334240503047360043431870,227304030166014491901704127,281713661005971689616750530,281713661005989285024020421,4143764709392562118,34386910944130993797066,214005550966207418919860173,33945342142012089972687,230931693140550125918074834,3711348761387055059,269622632606906276981487574,269622632606972250363508697,269622632606972247679154140,309520136673969689182353373,309520136673916904034285534,302267762383909433500448735,2416686261009979831313793169377,86238320838236439354591455693865199818165680748517,2416695927988831702742238640102,32173914026069122267113,267204780931709796948555756,228505427714204695943624689,19797870205722967851824703669188595,30506893262559937046592414670403573,262354761052225875018037242,262351219097215336421570559]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 38309374166100511627581387338857271730402515703321813896759551807999536034364518224544197665204999257447894587506843478636993408987900429832990903755031934169054395539975187425686665878577397517671613466006486133142705355829077296031862090101624110684867232532054138148578556902964215467059032106214107150701607611977369020762133628096326865831757988179481766269193713348995951006322799370837723008291170149762623606637215551624449425908043163810877932609548993368690829709854409618495973524377718552572918191263879089467919733850505100626912235530349602164252879830365547285263875320269813287746932038070061384199829929217093761804400678106632982737545972586428999943389884971370700311203329338603943088927701282042931192905042543466043228388798970774003991727432492591989087353303182509210478231020635237076685621130351891221535778142460643894529787830252698479879711489877783851556909862413378399111837455778350880778029519046163528094529371000385502946389601266453720009562753014981548437842943455381849331099941823713782497804196768307671504773295290878654124870276695825522248800864547194428326637130240798809928449363202651114581465257930320708427063579582999728130762950991767286616580912412411884519325499561322576890394748299647738901990033755692643641639311215647005786527816309776182118914153534451301840772532868052671886207539292261587512451117141289280182935098223089326023129264580540732627866752219251907117953165175351102491086207954126503156705852405652600389805343688957372784541087261444597346885191745432240773037969382182333423116671210248913383492433562107772856140821559854091786002867075065034272448524515814249620548221516782619034017949895402556544593936409647018345793668233707079565686909380570550999561671833316805087305153918726396911980496251015545246401218587596703353020962241486236484386812702350125108640801538780977282041299867345104025528685271562953443111523359158022035462395332377997559470252296014547312370931767769000489396599736620948662242422648925792344533794679047871511062573680377857651915535440165766634562760086628706251211585958694559645460716541962161836778777750016625762850313848515648674268782867738334575125273505135812965206954410665416965511315344319600497473569882032661867924253523882279922268456377602421294214125377058277658958631088840040105643354015897490984874880059290705377221024659691224890928581229805527842891154896085650700754401970477550886518935914238839127022411407353596769860858832215605417623134201499818932123533009783472047146313733959275561862353110765738556703529782925208796118728118026299710858853174570906443029779606720725363108796450429843531875099292046142008360192200044787711681105829947043003595307356027581497796632882512746368881930841572246077353358590512010515584286674518118711020766896149444704632703594589213217396318440810848257841501718218615567638690717637202309484600412022981201382386430934642246523083489224172199043571217229031186743994764311809095401747975407913964439186363742147836012163025559409526852922703653640001571616937850421987725255328329713166208436510729350701055211170386278186294113434006727063488480852064391765261550908144990615017045823026738530421528483567598566452644491758592726942689879588095122254483471376007992495227556385479628331837217619624401517675135632665084598654446386560897517984562982863761329656144302595609139626214032933528152418605733913627872254436359239648242683052006493323185097464767762857036120478755321542269795158561622228111319298325540884431936022646452593113569206776475664616414331878361694846712992720829055266146229149960995345917)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [538793986373632,3981454775251777539,538793985325060,262354761052225875019610121,262354761052221473750300686,262354760872077488655480851,538792911583253,538783247906838,327677015373848,327677014456346,393665163966491,340888605833244,3981659298641623069,3981632903651670047,3981659301863241760,4630186457182517281,3981641709677197346,3981632903652063268,4017696910007613477,4017696894975227942,3981632896135477288,3981659311526524969,3909584125302159402,3909309213839210541,30506893262559937262784987995093039,3909584115639269424,3909335605341075507,3909388385120827446,3909388385120434233,3909388381897635900,3981659314748143677,4629946733313407040,4629973121592473666,4629977519638984773,4629964325499451464,4629973128035973193,3909335605339502667,3909335602118277197,3909388385118861392,3765255604858533971,3765464512067811413,3765460114021300311,4017688098882205784,3765460118317054042,4197792511221315675,4197726519855429725,4197862859297273951,4269924863460915296,4197862857149397090,4197862859296880740,4197726517707552870,4197726519855036520,4197862857148479594,4197862859295963244,4197726519854119022,4269924875272468591,4197788097068677232,4197788104585787505,4197814501453871218,4450068862515034227,543207871756404,543207871953013,4450033669553010806,543220755544183,543207870642296,543220756658297,310712679785004512639498366,269622631183768794732411010,3909531339078776963,3333017807532865668,3441165780369029253,3333035376365025415,3333035391398721673,3333035376365942923,4630107283754334348,4630120480041351309,2900529283439802510,2900458903957944465,4630120473598900370,3441156977833556115,2468265085220173972,2468130931916421271,3693384924576102553,393660597942426,3224940212033042587,402469307431068,309520136673969680592418973,287759176700890805498820766,309519841453954130643531935,508035310172320,302267467199971058545211553,37783183744840985622690,2972668238117615779,3044796222642993316,3044796200899721381,2972668251002779815,3044796222643255464,3044796213784885418,2972595670350182572,4215751927169202349,288967807336567059718387886,252695900208841591641127089,3044734633616619699,3188920201175382197,3188920201174726839,3188920188289824953,3765464516362778811,3765464516363565245,3765464512065976511,3765464516360943809,4017688111767107778,4017666091201018052,4017688109082425541,4017666099254081735,4017666099254409417,3585298547746289866,3188933395314915532,3441156982128523469,3188933382428440783,3188924613448317136,3188933382429358290,3441152570391804116,3441152553748609238,3729418120178448600,4161763684406016218,35274102256442300446939,3441134978205759709,3441134961562564831,4305949251964778721,4305826106662467810,4305896475406645476,4305949273708050661,2079920626715704008259601807590,1584734937823747352389596231914,2436561007091750084027724609774,297427630913880183925651696,288960574339203587943446772,309521021829217317921044727,2535586537648440792181857597690,227302258882196275537262845,279293744088092273029691647,34388009956585591945473,227299897410698060177750277,227304324917506126621849864,43390466108055615360129182498214062029780074810080993495660809,295012731402221048802195724,309521022027578026697701646,19960169120815644304629995424495890,222468621639056406016047381,261155132806010540784630041,2139339328978659500904604514589,280502668286327467560155425,170160981231656687144048347234068347172,261158971134057100184598821,17526062023222714032383129681836327,261149820359863701973776683,261156904197888751336831278,2179035627817570763241108289841,2535596211121753634608466639156,1393962747637560196879402538445858148464951,49215616443672878830431044136186681827205326995043007622166842,49215616443672878830431044136186681827205326995043007622166844,162842437937906643575451981415041120573,295009779653006064391698751,355454698479970845678211545103106528100328151891592776999372208450,5811884625070102944092002190088661245045403234753162131780,267204928253599367701543239,32470161141624292915529,295010370038774063212280140,19797810808792143845019493331155279,261158969818808070590871888,170159033932141251440337205470414125395,28041321078955369511255,287757109908769475543447898,20771623968550035493797628031809884,2535603468218824695829374122333,20771663611648611601989458031819103,210650096543920279687685152186088265897268431990989176066632202596,261146573588835516111665513,295010368723722972020095340,32468071220708540954992,288967954964510066754926961,170161143768267149908631502665356949877,2367204931050850553443844569462,35273904049691459271031,295005056259511152869816696,58830838205638429069767827342219914826190982920570,210371393944979154694846847,295010370146974803480033665,3723985993964836054261940631939,1125555037457071106449221045326632173673062644692171162,3451284598551642012119601855488605321730561994775560388515209916332444,2535603468218752640433017272733,34536322565486465268127,34536232504485276039585,11419342826653051267887532238575831983011674538,297429992673586770173770157,5811872652448824060516110550791870574097408662850054535612,34977260795473318558142,3195117362278568247922166072377596160241667115077470972186746446821823,1290433157317732867077861960576318361450945,261147459050506075830663619,4522067079435598276,34684058707055683254728,1393962748205616195613820747478534190676428,4449939106989619661,265990098719082874792458706,20771623995146403237001125813041621,20771663582629964478425108410546647,309521021757291681923480024,2198842661361722366229431204316,20771604179638571621174652308568543,81484425958058340947725492758567557959920558684641,295012729672812405223930344,309517479982480116350466537,4269801719767415274,1125515574058329688326262593106151469727911573586721260,35273453658931121895918,187006651002000776271872707234354117914702277203392516341270597242680006686350235603974640,24351954225629182441969,20365975776477002337445484609944052,19797969277208054009418049148828151,2416724952243531265129094724088,32322586938345965369851,33945288105411483810301,34075042416685009577019455530482175]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2180722079538842915997287704067061093274765752162625488013937892651778528964905409193320023241132354122140982363731073544916584280444883566482977582836164010800639254609251228368562235185508626569392836928721544102937602352192573638160900260005417632257394220425674225323136516169139558075673409475328235791338978419013510473271931879660667205935765160033436637853616235401733051945129977091453716749222946040261269764062205647074210862010590178568600734158999978038016135410582009094683075726031918912824706459219137410599566971098792909234704003327312120693647334158646545206240061509370046251735186817613364562704816012297915913836386928156240755055088861740731809556380428232748420827702635009045457894226752348822242774125172132657768524358871273744873807874012149520845211036057333825589882213953203147001378919434298983031888970598704356701851754215837423622094332015553668629625280099265774844575934693061596658194620961418988246075343001065621605468137915737451963804214273753541256287526487699155592386920248436578964453580996629738375971726138637441827222898792178625913408882104167944794512296950039937033824633412499781393346173041101099107425992162205231815095593737628485107923761732281884846185072815124345728234453816151775738238083005641382539776414428126451294645316776535737958323976324990353675511590185823081778240775481729167206425829650421463141947139858539466408007859706146440367689300541970940401226576807898822625830422708262804074052088731734121084078488713518694719482625452993290905408738605270192699986545010357577069524334876653079993061162461400851340841270513457067338773883441998769109371867170317883626374046190121224485831466102132549279031623299379798151648534999941131945934086864455009815054821450390879595815362811503625613237678596530388543417848426873634549047367214960552531482192737790280652600451515295634859512911278906639426936856157099744949439404645471603979567380211235997221717549975122969367673484813460096831688701546465482956209887452428734718796593275724279621478542333483948855305022015632319927848704537164839270032175176723573108163711381047873540345074434434905737561972091285651020292592472273827229960800723479860352433080466972837637404776166466758314020433073589469502482206818541290950353130235736300385071545954445514233549836550902798793294808921307795603237634114411302033130259976343650553163514600315208988261014016516207700233064819987679596943595209107040887205445577521679505964325511501512984819247240359018950844035549482287707394707472758590589569181473375529919175641478335748674900078899904375442981113626320563788195531300094372397196274742069965117869968967349777065450184874572027503960883195486863894851299816229800595901062234973531301814523134799014647198800915957551287985673235135116273294788459972409858569848687168221595936026482741166274187374644281816930156773793518075963066689342846872808468658376918671250193370763663652870682200277152056044896852713176025491664737767285382602901149391632374785061562082166411245252324706388834007779985101589838691952137651641145971764644112405832076549245367822620254184845753872081585537458679274347560478901231016611234200586770297170936471342329701227308638066084383597297122759916120140571165264911755717840931992543775376025461123343328897588600322570211878572153540916497276896818281891134772231639562134638283238776713003660074204221949182496855854189596651037273951824621554483748921607656098027093804477515830445300523438912297387031039775792503526435864304085334735200734513045174066024016374156794584205669484009225732872920068499363345492300188698708919478767201535329930727355852340896536704324606)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [355454698479887032943815529813456301386226371209264568235830164033,332092513106498,83085188219319142924822189584050436684,287123064924724094276169424281807764047,233958488471912458624851263858265832018,29856974723800044570442618959870547,281706577618392367849552468,10385831768338971542009828029905495,2535598631332954807236491754074,28558900509164714169729300489091675,696981374021534866810227271243581487495780,85080734133488141592428278340436245100,3723878399419406515654096599661,1862244444553102835293899584075640397412977,28558900509164714133691718383450738,3367337155829680722555200911988,2535530923371389792445954538101,36454964027177931061880,696981374021505145368362236227499430132346,2912011598218012602095301137565298136156418330110452407257820865903227,337354147613719981692692346261347277329156604118049137102476950141,227302996751809671010335361,85080734143412216745436443131925772931,295012730825764712262679173,3496097431895766647693940505222,253228318989209752806616308317693295244,227304325025605711818472078,309520136601788924071295631,2265004514635143648297930482963120938236564,122302606976210525231227183333777128087,215211524946524076824607385,227304324917462142935251611,696978714916476474264982386881187235281565,3496068412215102958068530690719,297427631382437072156179108,85080409446566175342656931329540635301,2476175091301586310109243390630,3733781915305984538622388877992,1290435816017202520108163290028941621213869,20365975771641299059039754670258864,3496097432190896545068362775220,309521906696472113339316917,302263924560206647998692023,19482031767178800020157,1624356273226471383263620119231,2297853678904484611162687847106,7160202336488017425745715769011747308003226323665364859598,2047282288028364849369097157541398073588435,28558900489821163023960917284534996,261155132914114527249054422,297427630913871382464183000,1862074615857860480610784918233,57850827002560726186714,27155877354625513437918,33913100087572523981766689873869536,85080733846266708632088552369308711657,1862084287411306759111644625643,1181540140797964283257385003646131569834740,80427056746302973590760540080161864443,27747218061667197401854,30506011840789780536712614140754690,18012364437589522808855196717824772,658863765047480833564429114803056401857286,309521907597321788165470984,1677034467512700373543152785162905922910987,27586226269962689858565979925822223,29075095441968912055056,170160007675944926353579140730567703320,1007320886820101428010386696309326654913309,302267613945190943207275294,309521317193286483294436146,8251972704830270848738650541472343243308710721,5689174235052806355339772103938527711880669031341453261637,421298182894708402114291894421575975204650855747508776028430809927,421299389471537191758207921535380569900670776784853747186088164168,34643504541972847946087474830392137,2535603468218554270910697519946,275159607076763946997125635692680592206,696981374021465531286661823684203573459793,20771663541514236550072381660642133,20771663597138697861373962836720473,20771663597139435731136911218785114,3644784427818549212905823812443,295012731600537790536891228,30830530401702795198805484865239902,11151712076953426178616785884384918095436233570,4152325482303801225094175662971360847299344964553908251617758552669037,3050424500902124420003460168558,11419310161540560920952526444180803385414957936,2535598632220308038011507194737,696978715322273232442685178436080498785139,3387157494051966757516339886964,309512756895317926462077813,1181544793663738137769156596524914416597884,680631866995914133150873128832839021378441,696981374102783361977486432549151962479498,30830530399284500837764638854003595,170160332115212391907878313500628925333,28964152526570973050110250131798934,85080896392775853499801840360631090074,24989077542822864854470064651549598,29074789135630457387935,17850105160760309445463618707536801,1393962748367875472442148667154574142258086,866419994672039,309521317301526822622411688,82956434346,79291638120817755065834043360287882895715547528115,309521317193427235816750004,298631539093010370434972597,81484336727851632778866646383428921008846011153338,85080734133479679407415410038395648955,28558900518836120690575755425921982,20771544740387521481586836091714496,1197937505223938105140222443771181164575688,28558900489821162807697973338225609,261155132914114519732599755,2139382847946568092348486040526,2535596210234580506016970193871,37043296023978259233744,5709671412660775642841675329738924394325785553,20771604173594680392864454817102805,10385851615283154761030480879696854,5395006938627091488660001431078737479799219042203334589403,455783925712684010339974108,1584742191379025358923307432926,156864157677276160919544403385244990437,2060145019929479674795865422822,1393934830117289168279579051821067371822058,1938453072505124126963317885601132298517483,22343301103435541455406415476547573714911738379527332997363383058523408297678598716415]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 363503303289502648889500637098528649049343285451043221987599977744074542257131685422233096180896300402571864777305551299832329144275247203270807297895407994847434540012884729058933412771335536002945957250602237426734339056885711771422278819589540396184301868808797372258936745850614398041608026971314942598220882086202138117782326411297224512078252499806650786033679789007086093705647302060276623300559212855748073719321267596615230475688732916042627299009086268460718467692500814677800469408136682667973740380397953114298383094840213112130437815028721148084750422991420346607117118844881580561678027756421304677859357967572515009727870387181558739363169002250890637026866658953758761929847409959406484113055216277661941647353463281793128717801778954459259073049092551576726005935658465736014064303651568460421921216915046413187476608486112362725339199973195073691461001106420541597979678864047479533438430982333725749652870222478113216367132525738631491575379535511239145282752494559819054291077685799208756254360113642552746952299033712292139551516728729237046672708583182203836319401826765334800252153371528804524575570340968542474223719035439879147173533832076094233208060441702823104985725932339278573315167892851183121059966846064777537857243509266908602858956531756791646108681380237857125942421087769420312591619965141313963224337677310310324317437982102362994940394291203523671627822990837790187181838039967024564933264639749955928116716848638999036680009163067676576667937395317028042677093031776536339823049602054096138062298099017990221296395443842859344929038811415519297025189560281752057437034749055304321251726456206533564472409578069327087593230493341773558492714323101833905640172202579390421573390332180768702207255560261044136349275069390727716677905969598749709980168252030636835127556083892926125675919983790647110109557431484994134625502618733621023542232203442774745851641795113361559329077185272178914527202660763826618360611434491299217789299471238039758411114419947531020412334324926731511998818835992922587936267497324685347140576328228467356638435887436583286803803464586182495652461938714084603604769974700791492514488849423744720191635985113588763862504756280232113926607102119989482255134394296760748519042237637023734485458000646166809874477171363332903632342014942936771197324807578314546651224176856835413794219832822870557052303664116798148105416552000799585090528030479077686829793762026535927957109895083800908725427220595059237415734881886910559376157306628307872025811676508802813138322497052530664496933081381114891402664880370143029475935586468586167314685588676014307573757386010261967251752459308056995652874387316890735353923938717992415818359670564034170043511171913762336292602297136943270263384513364012282635897851357876218999019870918790570383224095534544985051439718254375954002534245319511310656323051988872210589843137919032776587329736486221821796272324049768759571744927873506009328944725085677864850043268319228826330227945108436465933526054801854696667894170680764737447092788072618004022604321258799823086814323432667914303683719690653154269242852818600287121546602231041611639234980337911222584972537239047050940854479336508740793478721439308248345432261739223624353378117843427318159075857292354041068838142575327545315838007788)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [626986654981095842603154981475432044504112250996451584390379748364,9342829212262156975373973680356880147486202402201636781088,3268315253675113473858519579681,1871978128940227150820040260653,680645826161727565198400144518654738709552,170159196122078928687156436324649286709,4103816282623949280801146951076617601673477176,37782931523471180512363,1339510256959229231974047556741453926677613,230923427017410153710206071,253228318989209752806562236530835995867,1072658424582349537143467203701044407614711,696981374021416008849682349984063517506935,33588908360958897509341641985899898,28558900489821163078034899139018107,16949568240544746350290759937575899417336004047,16950363126861350276133911027021586199212899807,2925364863080555645436508958637009443004488942997706205554153192046075,680646490775527367900300855057341879827964,2292418513388356935667512317085259334827519]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 188431307508122072976923630781860510244383081771875465619508513217605575753094793741073113509425536950796188725505072050646767972813384854276682665676907380262000635183709239422484690534193859369092814911496448214718528547662676721755623308969584771844559576590609521099593820461438849479908068806304981104454718022823333836726348579694333895233188013910752663241817829364422962036839550775022444578397273126433434857899998661304474735294927917914243554141562868503339740315822777173462725491172059554392447635197045554329452638894553662441671117235796858401542413356510750058141509166991266988182065596492819653231335937085016409669625608395761490800959121104216893339366937579536983969856685431762942504225739903533474569739299038328363859481858496706503728104714941106551999865988670428133944659590006069684784814076153238395147930858906595089062640130295406517752442702875741175665031728313902341071869187609784604916849851968098635975164177769748647703714928654715001604435183580890485900624124050219146252562184654425701976305339189256918962310186569559576728580216602627562571623174293478425596019680913469205691589100199448522337624435620973267918263607079709275076545499820202875850545632552684087744586078821837546070072385493953751182871226412692276034897227172462163739483533728871776318763800178628572820442153265212776277300157807908727338223135828147582085795361685300092568787222135421945754928286404605038892480525952945408474777509041994644835376458790284703189548061692224915402844630146223844230819547612502212357219096805790149694346887314374791368064240628370921582514573841626729681394060572045717921163666629421122717143127732556918891484827953543521362539250893159259400366789463928708836020452016261635211527853020251943386103194593340051077233396871030234499266708164914315820420624857698687807983006803645523872559761492062529123559078452929561581469110002297523090475719721005373504155830374120016785572936421550888205877519813449465951403549190651572538861327528213920036461619851758861927722677205514183765126795455710149529431980152588371989840536535009220813466168362927739815599596310436893468507519553124925175210279156063429974365050745523747642091120001577471049389900160490662119845040767257082402514061477975731944240376025023355045461480028067395781328542543608561444198424787270336807180113086717437852513446203762968965594744969505818630802963956788091865474564862824895667846391906765332741360674619000749274457947492720138114097928030998352592609670348334649987141903058254586241910488962384016953483491522014058226821409525331568200782663911043607115407275469958072171345074258406183365665152904571575603727964756835988889561950178904274230554365137588791627122279847707176741283511031807153969202084198493792269865248132041733244359884884046361328635186575021542611565729990414721596767968773113969077965871722705677075969)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [83565927869654366254693435583032465133173774312646450940263968,5709671416650406979207696902906889940396293708,46773628239739663095285779680007643976356958977622,5575856052433444746151842925505686254687501912,1916577303737940581727798485243998382079626,357100203012763131908394793229838306458104077892426616511402491539,1600825647069092884302737886734965179763034978934867038342920144338779772597714603,3289468959339473378465757799806017493158035815692318352920406145777330,265995558306801545015475917,19797810808779007889715178863640273,19797771156016109621097509833817871,696981374021534855929305049270319038742294,2139398573428091102713608945480,2139382853850444941256790130537,210649694711254653536000978582103245177609778582709652560112140205,696981374021416008845697781199944704376753,14136461714016697627130573888145904006180169810313079188511353954395111374,19797771156017880778713777266507727,374529175088658586873341301808484451222385990113527516020810393513698630451171,2816286168273183047788384110315594000316089788545398866480236132627958739021217767,166468798474932113838983033486833929554544425425242327044284792452213557837821,170161468237283861590925034812108128255]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 11011833192961257475317316977756705788039081324683093328140287857583160282456420758979848489505508513648981759556368691945581346414221397608276389240412217566312335624161969113338648254036868378619081986134545906543184525593075096703083073744395551921250833010370336559300993215974944861120194546635740538080961519779680803041508752196737486342954726154931448137541521823202535623801315063981027706612490256932709041263715156819392288670098778658639388117900702503404413671556531865708940089787573888206745963444220369595692540159597833442651404696224112972999739373989120736883402981061285488183946740842766757200044055433109646381319097313970694959835773437655422141028314110811534107209864616782636756880339836134754874419062031984109873044674646072177181859475287509766839033836480796315822821569119767143858887543265822212318560469492334773713519011435340073828126407113721562513376561210153382444549223574462699901243938364896643756304364706750644781819650823950133195491499436658248025818601174362339477800538682244177346282139549717078181700485291653637175387551276606501516769269999783775291067137035822028468131841461723362425242179170948394434962893563878411005355596204173767681738062938894651838234337526896448542922912514786634600462062717816452269655974790991237763954951447225826136816440927506831288270850737347517857614004752379746289983168982005663500759884509728769593878078692295420102093671379134379584023965260471872885292451404233248790418440104529517280019380579680733159658725765060375226231713472568169182395490638348531548891483127471562644109481102621311873730488944983598998102946437526447163798012078782321681897635021859781382910324976094888491680094392094797824551255438772889995888479797003358947662274877748267926123790699520018588302950214327161888962277049691006511674216361983331517631989069415102581445786607191923833184563981820847112035885396406305876509689779659589771002648521934978094887751899967801797335742824689426791151372793867332614495045550990122803202716570665199267255826701998123814156543079524206943110627730858078599649071667589564312665389153065402886103341563507716385450552251238635378025795029713126433762983991443801874113185464014262239844261269402169498068819787775080832497833989571610718955765629617808679190820408247832504856220499445894699027806013437248259960339608465380412027482263883873042075224049130002582655573245937510016650963940405574254806931414375982973288121075284233579420090826107278069359192891529708737740021383849814930394894907992436758813058384457231022775077182043891601859402676209542147694155051241844282338198870785522371911215769822402997608155073739024056909325745685729889047373097898443734421370998004032484299785747248266742596980498538836892366827846625892263206412410681307746025856201580791096180833390114894547997154224883059969314318882667372412)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1053669613641259913170790741251963410240296709643845726,261155132445660990427250815,295005056259517751550951568,43391839340823984407274911095661895772155133504008262634979488,2139339329125873209517441564833,261158970233154638063091875,25714074061420760766480614893246876850395049939786164754334062,2480525743071883533815350644746330173902459258914473188744555217174985,17039370105012288577350839655671513686922772944,2535567196014909728527961309653,20771366353693719840076122569884129,51427412447159866677166269925740016761135180593352633702040034,107432019024881796083929796626235258128807723406521303266783166669870650261209455841067519]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 6376094710169915442153276469206250512139997973704358688349849958324178199157997256894010572069832198303514305707884140782391880173547512008666700243860459355575585730241751066249243538792956991651512958371172579563165612055748369254017643135833833670408872371267736219677404621880531053863019720961107085269079098116153320219395644133748223365087914379457252563898644344840908249395777584961802910030878866074540884901000461194024132977414514231321625447407786630922772025592549232896549450384024580677292091744792649284998175155370459298922051304466294622307554964868538714052045026033935064680414401882848850286055958176621589087828245997391972963271461369276449695885546048212807089533199004314296393373373187829644390254355280367604206774973619922781500399808368530828421293885365271188066005220449136105238713124093131907880266761012472872959127309421465937500959899698134849039198580648660974158459095413618189561065541920927630953229714813229375860006180017943341608655051362843713709052705867782130224128117477282875697283127285043060348010353798032446936742038093421025494548293531458119934975369971014870524799592228091826809939554054761727386163980983017885217796551802219969115132061080396795330165943977700129469792260847824380260173585486279543025414102068777098363045003485124200510212087631717811325541855138161651600797801874878020706746691592377766116303954439020046029354144186019867643943362603968147200717805626901656749369081741729698307120895263747228982062290701100795094597819245802189384791418595466749082809923347432182222779926575827605128778855062422912940677544409301982400256954526856027654128984495179827466369787780786775510478574621632586145234777237585563130551426073305411119755849243492992419493332768251369530760086590116657972496907023679958171777985072448870146116302922592605066395813354628183331167318849366102374010424952455399509709035114885926584846908235829964502551296550091432665780515612694708655564283747197882112493095807702874519345177608086924608731467464948643271578437518645466296238831556234083057996259192875523924271826185182891976768208770162965503417541968228265998906180338995484579599352501060323863169395498951387302667003245482130632347566995088356991741273308400287966892195496446367188446869937792768265827511318494152449808677413551531170525593738378669548571193507805307091628664311671446441622992140173166600889424032229971876729943838039653496889676885495063094503709553329512328999472150242412264602138357873239323427795717902878974000557072982541155683936917537822213950658136031013412154387621875387213464842109424258334216043200661919445849151734042827500455136755044750764423956353312111531385328815865544285015402127583138464784600755550618552678908379584481047720844027841892306482344366738958697)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [25714073977612410875377317951774773803112516460636369009918526,309521021757291680311755353,309521021180690184077525594,42388365009856058952984241292279078079973869372013,5174360963117194696409209141979780315047674479,20771326816993160454655685795005107,1951196625802976387225718539025,277818063226809448945831058095985017637,25714073986591876935138385481218213415321359333402418553963388,83086648552810605845092713786143032192,36962713943013469987307263807331964413023148135617414571246470,696981373372428423970251398235828385760137,467349008353113326511954604855143931609338777723288697116471739275,70710570802779470904683159459286960208802003064413210331071445,210649693803921512006403014836737767200465477665577213424050783226,696982703573979869861404734578542697792509,1268655750043102907436920335412204610929663]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 3622345073473959967198620244495146368208658849608489448729896682566233859370493195191450985681804872330807287765517885324273969954541482497152549969154515780915992457423306333779848844403220137115401307542090357805541518693658111529619660932092251863963643126805473555464317866367705590854420656563802588013935031073793611905320268796009534207232303814085821553570556915271391384259688282131980218470837052710543973439473874716507175889062779799581944418980218608567666025867101886593981984325357157140365502144339016848930205863947017553148436052502768880680500534100178837776723628724404364530017853722732201049298472032070128670391021324129571477106832233942684557732159810138046196468340585991600098207986511824613894622767864701735301946646678048871865584309914409518132303709729452648932659915649874880579356287940395497789063994266424108521063833527860469522469719753398007626016889634445636374223568350374071304306580013064875504497176395178596116993360514579323567934443673376983099649774725418837246410520595565167163015358499287220839428629762850719403464438933924021458875404423990538145793714467038668121837489463065754866730398546030068782375246399315961989028416989114673298913820704604705184260072497422304520787165004933294971257280085631742179121237172955213383400939301189209246603810231018544308648532602463299371219434588854224648359613559882145856110827894477287315764828282734693575729829962819797700432743950071848275278020324370026350016808406695034045602169315554743759844204347373874920367141951709535590272524937860297986811089820047406583030584052708436519931081172091452773287338157340931592855230882208254515658447377904020529079647433508927709429388896040416779147970743560217383862889244472374811726982062848930013063724275054085200243664609887057832568669397654936915252453438572084397391711148437173063111341102017182912292239954732434513004278215550370975865941820214362560493174850876420111076716496453016930758852498803684555369568586698533264169567208829261733723334581571006763780993381049052139395223680750081078703252377012111968468492356672363289468600952570561429716391826486807064948115034439493339202486008828739040849341720203217312525371102013551696966985370412701510073404506029208418860687264903468942637426761348530445578867748017509919369426277297043049973687141733651174743342001092506873296211682176947614494678998616319511078869222393104308524530339920334042098107249561772633018058208828331235022314387619242980675473309452465426885167109008856692733044659593252072703332275946174499713094363376729007350491540783446198571104267255979083411049105640875601287787524826405395589094725929469144461239924413101014297085209726112922467655669401605133833980812155543450180382923589397425955152928275228294790771201753201587125362587381828245375529949190434964505011678826522885)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [261145687928841642823140494,309521316328595364503635163,3763492480676610742041685411036,469073844055673703655163290,3138925035499333489179322370164574492406235760743594477045,34977260815278487684599,153106079552490230966001193143524507235306055550463]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 82971756237554056155841571090086912453837165734365728969496380548541078062741129681649729962508746123341697755054166713395832201580669065073237841578710698515572574100263386786449494137654662824413315804166194282839831238942720211007360249120285075239000204737219074938185178382136398249171089135597274912398317519562182318720402014453170438470381915400341316459333824854832249407545240341554370030732545079669086811909571035310813563849585545731544652585674962006950076024508752844681643837581319318338361488670855009696446508245485822437024304203139857230404019150672803888954071002813002573627394648073382000076487768951181809923697290084741790162161610784631104197892559215033865826782859461479612563058927628022953120726958558163966451897333521802780277543518944387742527129792770162153350988054398446137074628631801731071506683524706856894570362636863795497301658565416854609220393352807566676315678985583154198771118003733614499927981860738788255063284038931486037732611138791253349361108580101500199002463789465310668084954153480042066348841504523661321246928448713734404719846342003393827977988196012435372505090133108733359780120790545148408906423819050613676658095166037318178296755514718754816656750229001881649853479069171235208358978470263477571982838243830703817481467861783424758458185286161373490389622299695001422709241878267664241440220808551205096115047323896654039229760500178516627880191669762046626052847853284440918650620846362497459004117666557701730217101588799199329475851124363785012141700952387027329434762728194999857022810596924577214092340801658294576140898709922686039716836457701600978833537498785615897627354369779228120663885037848733951908037894232389477090890729911413271144922617336629457926595315618599958494760838574494408176854540759366973471709781938720343732938423732714374089916091410899439829990084147611835049557571841879225394956018869656497676248255458042635545989512480764388575532412561606787101559531991296416317132243620671653790741071608148328876673262051287388299615592169039007739840233910988947371689241245760159578550746559229337166482815316587466443766768792231733743942490206693368818122649894082974304365422176321293994857374572627771297723455834376065334863208167823323640405511693963429604904166352730055592753969937047500254142511031556401169773042414510123434434827756611235142646143684511957556559750251502001044223853555353231139378585974746927530576271496429822502600748804604817979487094512394768833947959760934574796240604916781661708657599374752138589655151011687950466623138188855757695591554092179188728383378261463548305001008624259208294696599139494906065027050268748523492267133645668204770621027877671079426404547680594072225941128145406444439246270948185828517973598900020854237955292312512018238017769577763560501476370554164)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [80392269273597861670736106102581399190250860627467,2535567191292615268062612571664,9679220394874853754292838518669411318502311452,3549230175824266781,1499411668953476745422457788115322467954111632487924087310191565971250656786251945351097763374,49017397430244399458362375390551376640251775540631780943611446,2178996933336257329013024507533,151275232597508201802004494266165632487642573227675,579265416003336250928860978179176209178540629570454473150110123750,144231623334843022827551643220410386153,2535528505667036179848013301482,23965343841799105663760902994346006778788793121627668835753873421671745269,1822400080781674389104430434052,10280342164262843490171180440182032771690401387618657985654868385330922107442222928412935008438054,5174322843515676861567346148466867138154088233,2535603466890064579184571402029,23965343841800110907275925055874424653237946421237281914918547999886296965,166172729059495779901203433767468189584,23965343841799105394014749038082642961554744809372256099374782160493234119,6277835138839203726278978996409780940882912530005119092683,1043071838766839371689137146685299499276497859381328937370832634121489598799562417922738898895,5174322840856977451371709639765039052998985682,146890079326378998599139297842552424404,658847813987012860914494326462480552183771,46772379240111544385831872342090676693216059082718,85080409585220295445897991634620663778,383170293290853103796066174689722417140712127477663740,1043071844170354138084754438411552945309011009744168973955864945747272481369337800119606986751]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 48394985020060151253038404165549132759776649192268323944090427720859298137607120302396946921341973961324756990690792034128731317917952987521269100765771055269657135978787687453357499239998061696594741284010121165973392268747478905735689310338093617854335967791692184490222356016630714793150771215904400868402197372860245346423183327289311335959294593658062954754249450232607367549250518049041930344352008494949233548824657439418025753829659019982534838901735449221788572087621225261783310942769478266414633771142466582037889303328642678011643004522218308925625139995546707970879213381982498711876984902872534007022528999357460791757998116126476916758010911845074632716713218581383006020017666732384711904252571913381292180808121083525005243980122208742212501771168483338851730473732297909840821711266252509437440295712948614484265082182964550214014185966448543665947245274995388759866461621057066105434335704081753961188503815527767807510390736619396698512433701436333879341424470673258155116876243370476130616143205101126463891813926485553075349537528914930760115598606614826135145491517522193516410568641445349199457100658523708753529350777670991149337807891765163607612463661375726641222655408419886275370710349924499710321487357940347467572758862650743229806815742650198970673537556087031155436406468420539477654370178909647689566369304594541684573169994691272497578163230828344586675039299362075258648558627965431685824688896159527039200249275855552700526927696708079993938862906865173197321969854210361216804324839755315034312219657197726084397487728916487460475708588578896551256406586848537737993044771322813569898098920285811418556749281762964757958179258540485163962962339901964883705637322176742744340837326914651490752131783266766858122285173950408495291636313775811983636212636298982739225963029009114071047391379428796440219745246182763166566409486670892886562151275226102438650127488168050341635213686275257256917556095756653690022085451083245025277268477289861659797817949619403532964608970364110464710488598549489710632760879530226060719000714336716897828890262620071189796386296575498599393948617257935208419955000941382192308374982255845653085457176911707484266795455425719640223147686798121655221458594778411330841936053580271096612385172243777730455645435937811278198549893989806007728351060654827240405709403737508355239586354518160198500679700678004249530780000479870632445546033520289985487613408332304340480280179036785658133393631018014622000630108584846308265385115083438797260421393384372114790902490141811030890185062565781562555230190098284622629650892697720846550987281986812448557519695462862537097501041545442900729623604461419460537408542758705365218520280006774369635103250313877266954826181437642451554622189390499519591316495471657253894981032037363262683120377874402607073847388684658936441674725537969998173)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1363683448863316865251285668318078491281006388203026132886750171129793511204210732,2480525743473397293686119359906133282827108402981948993920654402537589,11419342828646487454839128468262709872783313109,6277850114117916709369285306512331933640334888129493649624,146889105433998333223252986406489180422,23965343841794083491944086826553278373609077865451407930942747418680510738,51428000662048423869513719111693999651285972193258676947405075,24795396738501280450857,170156112542091316681658199807118723383,295012730663685696769378619,357111451652632730801886252165685351899536574127082573926062508354,1862084285050087471287615637827,278081128415299336834926926,162183422479377574523268365508885367131,10571228424747354662625285058721382733783386466,4103816282623949518489261861678327824063547748,17849778348214353804155562272737639,2925364862276473556247728652846290422315462193425470992433228596791789,20771366446794585816978292242794997,2965951250061262073532981610215856500297565616588007429595793906780671]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 934398065491355892953268053455421362721430880663078391461241646654372706672537066590926761252112502421865694151597106799303971020106795470676933131827431106452301087433703479197441994087383332391473514747386886868423166030582691015193362307328394800362513675783923726769196559780181390896609064706056261303224381205101898805716106702660111275300549358119887747555021894130694736491745617033827641486867485994676344599754062089305303912987233943493196454918315162067727865868841983569196463628619912257163411294144763128318487335111853281989320765374274753724323046672497632559007247971790808723191183310803621706236222360818241317737365768636819103177039729202175615182199904284473319948623496382112260737087113450167948921847130231881406436361375527633748740717725380600269761064302433105414031899235003741756127478090652862297955001756352682649886269239361449710721784086894500176745991762455667702290796160627814594172212030461361814152552618785250969696431012766652171404282683752837489734576504396806372637003809991502745638323296585545841036601506352141423103997282006180436551690351888344304682787667788291787120751746716557073609882805977846887134855173935325339676324649714378448170728492021820045638758911670488197018731431704775732697896399346701046749537578823761610448163036863969326486452574905827372889511153333630781721117824130194332359746531734151112580024749209132997309769386463007439384071668382705264436427297830099646866101750150402524209767663697418424662044675119446733096222605919544888189838680611178537671865590204115516966581865101829666617923269303670483463198089768445205879895077211254977644048120167797818945988033884914802231551864750278009258996990134303709677327367401842778091466176533394689662087498617061183650958271964975111339632830618231346328847680021725289126404324249747660393304302534128326273840683487904714649713030607718191458196103383002646625792117958656843020947302150073966588851868919014251287332144997453544333402421371550606018643334202652631567775138326629125760434393136335586646672291972709759731324077548868744690996747684303569947348052750674369505343281191594175842750731192006029955289986915296917889615529169641352692339664183025858474174068045194835318225907065146778604419794632017754882510203898144496294895096061236483538742776334246306169618983507434473680058445986036996344628513927640158205452142443213847509828203749012966220412731386685400426326991577844827751708501322778430912721200049275168432758260704814728615984584345025254630217861474213745508421635827953369855556710924628101672976752559380778059145354023372675990911202678423331673823672175232815892679320468402579292097552531381424376548832036883059847816615770897268291711481802943588815963446125789341026133952708672706618888614984134020537947996807692308992690626984521910327456)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [44196117424809316108058162411682325670917170800063431872137730,85080409535697858171204295729114794515,32468539656637070854716,20771663601974991489778396503755333,231611788614692074133795846450181986408028635549208656285484414183549015214668,357100202914512807072154804468268030152887952235382050142082714364,85080409535697858466352200908467620606,15254035992299359008612283017775871,357100202914572670544907519795374294298600381078729864747275406244,249914092160051262300564501499555367845,766339124098629149746686905576521884358236611384331175,2925364863281422859064707797528106233811082744671714840202104424254452,231611787994465189308295821922288379262612699424135220013694657642165849967607,5648530126157604286645732018270848192638334660211203670928660015500287]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3752552851519081164166988873815814046962543830198704474487420920373665634063163068253135591614999820155059916413412481577001164970930052634811553849627145875024917485358817862477623427505342936684212692780272318769234328904724626542352446630479212915481565938546168159087410704132898502397226713510113454889043194559942735828190851748209458571971113339109826837172908147243065839451199799192351744068847589223580924564333986741425183425465812949988744001786898776246717395631892729460352084901477258130665139443292924877169246439735220062274886234204686592296510586354962533744808130823899342687892299600485094341606390228430066936026243948377580523133960974433939955117319632039062300796641106763095702882641255779717096780899107321872742262090711243604116487084396472715263998489115188104988815539014227262333022084897173238808286449670881873143921372666964992898163874481553031581524076813684799213130698414387752446993126525891477997906288247537855880776422208621032209303743591383538005861399400143876248093192049035944360929388670570535173946111329452607370469845631644898794036241047092021543091255598870251897915150827907155534849370530600562538266495296734460317440221067989612179771561947688966131802588067457017029534724106170677661412422583280779162778958491782852314225274967357630794355294526072967642946047921680475781619813170586136756182819267377149041787106634690690362507179992220225147192948725707960430418260821279522223041172619471338157937178806508129272622166199859387801982054871765009572973591313686558843889806185852550613381172362140053225900539011638080864854091645351123492962467608969098841139552327651878248568172091733556274104975693202508602717053046461275899293408798152159782301642414648743595802400854210153735611862263185917465911973782349219178769229563157616804628627144887933293655216518638286949898857266214377998116738347358397877375094432127414788708550690109481101675105496844545061016973911525281477824776119995813999102932841645723481360038955197875901807808277997976001143928261910171468312036699070563011627338019680290294902139462619637981124653458573995062134285107489365404185754523352413928680998290109492334168361331948831185218308108331377436511501445500847245694618385098302603543503056239503036042490900634678193065348762300484771932079582899322155460530220082092216103377412352573105821393765026369920018693071572277086718586081571838416361749839869570942112684448459919623700371799702582089491580850124297237500181650257040689993853548650037333063894466405882292992565051763691247932328669591573237126739859872328506444612784028179936113550263789050729970385988451446818870134043932547719687068311859252346143561838794423518924021266219940920377005570673811310079446015525765115000513192641628911541301748486448753591266763177763908547933155080331360)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [20771604178434959040322799882226733,43591333363587989144550144371199614018295371945097599859969172,10385792179650617452506596967992469,261155132878006552507337885,2416720112407803767952223390959,210649895578414404572793661730140749918773829643244996605847686471,210649895578414404572793639950739957803761564382102499911245647224,93547256359714550323128355225456792172783081377163,1043086765506825352701886122640792467858263678844030181538698929619686307291999745241634327981,173312516343054691920076470178461293877955230566284953716790489787617164491206730724615658520240236684930178211479175446393146838,11475251828157075749847792610747979071956481108630353489743975108270748365688247045630,212794558642941538871856639]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 89354202850176565886083444777389716878304294895721671030708570156207245853539347139450207421615071478622848973903641586028233806322547561131121232279954901879197575538250819967933393692581003769205817784829426424478754399022723808290138251371488563945510171053873456974226912299637826736536082858008976467523243455298166701033700643222336451979246239047992761008202862645796994164925913017272173909298972095811717760972985131884343208822239986075142590264050436487483687936135653191385663215477170244612307675499067989281234274090425610578423393806005617544033983591638618712018364732769190423369623139115337808016630002175247806924858179555274857472467410150931454256380315704927611791341689868773967636518236097170775433964511293355792082672932916864319335369941807787390620850061891872272757099020312597067579836739388433365531320448014048033658734771972239072000946757569885870778855213218650228228456268985319586550557124749439308861139703052165609885525360199380790316802595050756840367773225982775387337733378348493231495350743527298277325909749107763371746429828573102990151877135034544691463835147119295464484302936321051089643056277667794295172323733276803813241296056160203628332305811736994953163297612774489817096124003504261303969170098200696010011698293781493526938899499106159629742651483226229001271625374101762994405725480909167565031655982000715529603060997717315722364544911985445687335531564507354454998672652335188476646057686150599217652062379894802485470570540372384605520523950041264915332294089962832443930552997472731827419613404752579482890118793699459787266668699963274950183772656607124267352532030090982593435174266279524727965321251441887849698478764153858429841795360370669801096723615427301299502000151647564301883195331667327779074886437197032972786321371873323150088572216036036044353386234214190466004573594276155537716731712246905875858403600706622968840892130683688051921778625248442043258694162137134821784980385678936466438988329358899867990017756046947650950924372542204740847954671747490909849207494576836852764874836993778845099978196321003573177383553387323306255497766222772784864893315798155219783900752714515278605963323895133623336444482518400152664080324442873473744079978047370815701301140733842803466971214916590851531940742009835783705778220247013471683766537275542237693522091146976035932281335181354682687927892799841619958637035880860862018536826506710734289480037543371956449920952141166896098234415068908968758718394069947191316908104842346659662808099758555328832678846745495183489880517341385826837262025377278091559741172745741849218450354963607414157003526822311360114236953548701882512188884809008948047641480819729752244708423845930114086772179472737012077900769921191188895434566862792533387870859556995090271706325458210466895669148971436)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [195413287063170013754631284711273407523877687654450998551814522999034138218097,5709649634590590826517084803425282407560892022,25714098581349414620702348626799311255341987839612119691972227,2139382853850444941243904970374,309521021829408666232442538,170158709324407545182366215014141841069,170160169955086836293912956040779616015,46773717442717133904182090840545723638338717896475,25713975811095924526470073922178456622004131752723100832518011,696982703249461316202534727445080607346561,33588581498849345023593159978274691,261146277720231247856029572,17526081815759922472238680201908166,25713975870959397279207180429234717346698236243034400627249148,17525863981842897887458424536190975]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 798715652078404542538573779068100435517796131211311000879929882948677277304374312029337394363337789657387515587271395702198312077008232267983189489435055450948376677245589626953599199797310477871161575789997143733504734424899702054422030460409923885582959191603186793753907440314477555991688924089053158405898058456715077727244356936110417500941736380702882134965594885602341687564984093525957228996700191890436033415123972475314489887022318030292647953782404877984760082052739619389560447011086763242513214472727757260200180256434571211732055173431087770355164875290726220099703758546309862797883153770177549879489565990269861104182583588425769422241153020307639353059048971081900916633485224735325653794657912350817977293510045792903194377013490547388331692014528201671722685057808871155816260758572602644541060423093328655163339202876752507557920347906425357344041708142134637329755711353168555689150024822459637917620993417370285502335743101276433574997036589065833323029953814420828855654374624416014152713455372583880657463301068747638945866371303952274989609795854430861360111944675686708630065158130207537750528496060680381983069582217882253739294067745807831777750706869024471261495647627035064354204914090020364917047006996855150183114942792751719298572119170343899788989840498870846897577524171205691479803721338642707895374828646183848229962422414253131626850059858624492866013016123918014764242819023960194066324830424421867832550417408889952206915139626541580113723105899914063401112473444394432435512250726340482322063271186924366518495905691563607355625288892708296031056646677807136202711951012641071260760527245906220839601724441323365077131972407473759137160293434748927840379488043634507866344479224183904142660638819415339945707630474690608972502300086200484275893836560770346978699726051365244340824703575350050452339030681866992478214182783764122621169322712364475761997053396022170277068052636655444947923305986484216554832295931067641661834236018354805169637867187630801260602158373687764652967966056321019928172727894990613649453526533513356164236652993529070381089687895373077203120528889970811281871796137263743907060390161710812459313290041428284956065518139832385463946996575455592396381031068721518080881891262565059588968788055764247051747307212151998585172204999602111664548313029162609973158044902146940907303856118968767629315691316095768236433517530402374309516493975387554797025903970924239003763627025357564477103046992101153360090282934434400760155674334705988363119610408835454669599729668530966375744039420547329590701003271010942728152313709657964732718199386245213910853611679064704733501550614660094627435654766000659880882650902005065159282621529803469689978138770580096706712200394023935399047739216508947027068627526112106162165125438980432162460473)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [309521022099644417903317032,3138913062877920474422616445578424880615738739344202420463,25713362872743050923663837090423857223024788747385527186379002,25713068573735731920287705181530498651232690601659462742069524,4326823743913770590786005351571038700541989166,1393962748367845812662584252497439267770674,27720594813064710867752199859557614866055565312009077699188718081774342515,196317912773809936239982095254988148925865324986709193090989804677704601653660,265982276867294045696709033,362036715679239065006013486088397849479840857868846732704834015713,14328798795959078757726706185915885098044651782400633818202875890156840389860632449514,10527138782175449575354519910884590409235812851,86238320838195228580648430410825764322227842994683,531989617781419357850653312363716983284681991196005580853351906550207345937297618164039254808610126830372545194512895]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 42444595873066427613324414496969832333504956833493398069998929933687967805265515208580968992535285739346040308845533885251187938831593807335335402300126655915573626513743178494853687917836719680216077363925108888883942925286804537423436390209659588843925258577979082577807900814135559589906897368539366741328247025994648364124688930047151092957170138783717262892844134286324380112883074182623877224769697372410311018932274944561635427941941632944470079139100200342914137513770116460412273482299435102418412683629136137915214296866939757041244050872643581780544817987989691252621182220355432239900268780733345155296998803614513510644028364175932297997018034824671759760537329103628524029673574824297523480061127330155761879600222383187081248616080117278801890469954402173932833662703498221371595043589334214444114019668860386693636440771503571815091024113128800112281134332236980006997810534334925443558967071673145964198667810182786412140417230122905872770816299129821535869745617224090167220858211957795393196149318270868447141273494706021272815587939005074977512845617769128565744589165315068167396238817034516704646848002421789778732061432977811298023097859585621419751988662091638679894129154283115068964304534100309373123361969580848728076429825120877007052906780207789010546800943092645405480334669665813173714286891760363722420109009952052059315994457542034780874646818432679454411169632614911700181514531906954075189318390401336266069504162459658176639706547651477656878747025317525477835266861523352570779350345228082248811630565071716322605983484854752028121856491300672406990812075407394292101174711326687662508368437460927891778017403291507493689344819860871067812217282938022730750643554056023429422479179570140886682190567751142385354176026993442756137643794105364428607585388748686994562405572071982443539019731958222141281941750656306273718775526415068417352066644465325261685858714600116649789641648398845035701883242963735143759754781229544946106007527607906947675434119390575574009632620477224821053724602104523225597052179480361702216961272364244413271184008096023788087159156509205468530662693436703649749010783737538627428077094936812625839153109150827882067750756727318318870296181835058083720480805078801690361936176278942295204073729258363615202088025430923982113995470155609160806854364324804214728584371514714466619392711675674772364467277547353874779478382674070515065420077967192878002190994667571793602053181756908120351065173116828470096016309666342132050501579527394372617503077278477610704397258256866391782036284613402363615516397488892450250095207908085767702943473380348383671539153772778231889706094525428248394576222550262007732333706187294986357658370468298253113651999783640074618896821705155103622486350690971974641969465296494085461024884512737158816853)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [143572607906006375960495949702813733485,3138802316129850087923086643156540971553641291399825871566,25713755131738039838474470320206546977481690654289506393805708,1328619892881912108783016750123855933526928,44193934959574889674776553519760982397903292622503597603967899,91515246916126775044879819199266079658996759410241855218553001578003683277202434552124331,357100201516873878089304618886209916288675565566648747376257684474,93547078084430703360664886522854663051797074039807]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1005909423845601413412556339194583369290116005986490068361133891347141421962289478295228026705824592616237093561326184239886251340643886035723594533333996183362468303282199714721906504411170192570103005138071403496424334320760724491293031809811287448985918922958471695830838836975774762843415631402063701974476456150762931207841520678838713060846780114296251690659353139009390654077208565050741720129424917916775567165226984372672011225700338881020314969853413120709066723093904612733701023277854475075920216625814683852155905376202085120368664165387024504653545266472730890236139039459555857192345425834825969132898831594723116596385164722344317889282228818478868974513240716671960519664804845730783932874061424210210724716314175539563813194076734205316962776907340506112636590686339206299628391134314103507797645980793048599035029831751210689854599303823839071343067396862247734206639818953205293394002502583341667399229843014733600328352732813719629678031295199579398358024147093512938960015330174955727688063601766927944821232720130131485329382813692661424432679772195606422461570662375536730770061290263974412054077791263644627703749278612734979134588670448472848471231880825772640760656623690918523855954976869602897937883477714575853720717243378678522099013644831626830153261515717266098161743391132657627018730587584977726731774468342919171342710070075935063391293236011990781133489945368012784043888185861300185551918418210689187021766203069232856478102196698198672858285173015028067581567007738148436438910798973976768779034483346696028316523054300674610427188989407177436171318118141568722804140767413698073650477868279971486082700304449993502085730289962456682364005631826057269866952104945565314515451628976506866361344438623750785415508652657805352919550560415257637298018813480804567857259941537693614363937657452232252888785489004087272323597710037902411461607875165725791621757300511000413886373321018918088531511243961780960980048771400697392809063875124041812976010247075359793215102333314305604865011281805917936693257394626484219903776774887904415301353122613433592475093024679623270325694077285114389440739557910553677748150470261431026612542685308948304035297290812118544861198061079759191614079848275404170173466224757074799093031489209933755124623760600930376326571956693178385652855301053095783418422979777416825923408734303144873203083917993110350462787550613417585772090315867880614264994464030467680044612590196348517884080757628178676079283417856155190182306298773792036134927453580030323352846712279047276275088319437998078095881163264295495022338121953601386852621279016357087698542053836418706092120073344454123466061305971287562806137451949497104610407934310734595258872340170540983599259698206892479044451695854909222385298915014184499890623932)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [383147272052868328957102000353493197930804561121269061,302267762383839047575393606,85080896432359708217188662077546976587,22717170371062338806881139238262096,236630168396481928782963299904695981399,4340533261757804353357817531800730937873085773523148232024,4340551220689923875492876418679955355558831305622236321113,4634649662850500776007257130363638645734451957942098220381,4340410536542314402777970131977958086155359225555649451358,4634649684773069975575481515801871947559006195982698698082,4340410519004250115199795882840501828080617864979231954275,4634649662850500786898951327825239308308247009879241676132,6473644314812615320303760011674909349149948706871734228325,116069276048077592843965800,2965939715056970703425275126764333508129939956762909189957816347415913,401550519797607965076196910865099442522657334654778381077508937066,32469494366986883978603,31879504871771583698284,120906750213967185659745647,2965819593224286255384197814014006821543076217044717938627791898957168,14758908595999746708854,36012007788691680154999,292930747899454689721075451028337624300488275691516650366481880440,295006827147074182463673721,3723878399419478584238955844986,2561484574323299119990627256655981562972948958841308410070389618005375,411052636774753270959330688,3451235228192005753576025624622191311540518362751167548969520206337412,265981981647278481251653002,297431761831604795537118603,309521317301383885305697676,2480604727894045971729043930041489918797381317168971642774086249502093,261149819783396355015103886,309517478252862543549977999,222465965307826231103477136,3723985993964926137249604326801,3723985993964836027870440347026,3525804364289945213765622584723,3723985993964836091648558126484,2139411868069124898237790999957,30830530399284500927801447028807062,2535598628087192530390775518615,3723985993964836065257055868312,1267801729533547841065360971161,23123214749892437849155330336511386,1524572014448781904819577396587118719554971,30911660032861337989466492813596060,4745241893438545873956572743239444642164849109799317002673363987355037,85080734133473633892225028234083620254,17525953113526168670173080490628511,10385792185695836846416494389253536,85080734083956028040732798194763060641,2047223800130499284337253994523660445865378,80425758533430589018134332803845346723,85080733846231645060448787113307690404,249922448552422044208484159472370603429,4521886721676137894,1524523496896452055903302544462313851508135,128621779008942860494481291656733814726587713344936,28271710042837416289998371382990998915954798769473824384507740135623120328,855424878400970,57998473091917868848588,873017064445389,33950195517559212048508873382187613014102818802755288300934607,287996243194291525489412139116436590744727389998404561426427827666,303472260372298475667936724,285339111073832814094210518,309517478252838351339836888,10385831803405642486952454503814617,1267796893830773849479407359451,10385792179650617488535393986958812,17606389428134829904078548920489438,186766919199930102154062224684907025887,10385792185696870026214208710006241,10385792160306032874743317551568355,2535598632218290407786259174884,28558900509164714133658722028541413,2416686261895964027211686237671,231608143818553175577922209605565227784686744287244725253181072050837738903023,1006403702501563273327054627091986689357306874008019933174682639199961726975514236665328981500,309521317301386068491064829,3289324143288030172811732840761950331327192464411469331091312855111166,20771623981849105241601236025693695]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 266899783222196145151018724556446721275616196962807881714040842137365306597558384976333752697041483134336957346411763232544131507506721321120961063917149381563157922388592506302961258244345510751956922717641347706003877653927315294646940566405683733437322080546967812749169961462238975401789189263854526743504907848038281930160126407852559400078859510760719866091158325449532566636213331986356677575238120366917687659092033917439295625063342225226096052272825711066187160526151826197769563219699114031122931094256518512118672252261469894768154474653633666330801722347993059986646457589083749346430449066588850151544282288209829558944903557883868809349593409592999109731965875563236445619064879997656573431559579997187171650506678385279913698683180130385831075071381926646782643814002184689778249512899529540054317974397973570101028909635690375833483976237541772542843169593279994810589489483966083004155143421559186309356374875627287278088320794432600406870033177189826189062345621092645623531285498332878803121775384304991509700611011349510653144432983823982003320533118933700759444696508357828169907715095106967000010205246879770086183885528461649811236709706226588993600824607926333192716517536481310675861259444140009280462902906452916246913028896925540159714437925952978054549637040355067294928962614715273935536452789373362179015924918054288054953414043104348192753931938263947705551274334062626493254721988400782798887049605394246829339851279776695496486560304098694356748577997658908167641175700484965578583621502954460424542111305571287819044676880973434175704805828611235592078309166635916153817709518358193678790187101426545634078878719901867372725694758841709908578145105506907722313367998499758713605282086325159556059443857592750369690265424344822379863804477123150677211344533371344564426365977652289132795698757887193084407370412564594666231948857709335899360951408929144922795518719349347375808776602875263002919254381870283231953480247869194733027645588909450562503591359506446375628186351046615413100379703128927190555892905335485348254392147795194831611084106022062403431093913759139826872280499672490655877587215635008130481947204513537323363219175985396574164253563094412337414171823912671005938715896296966748396518074930783766116960061124109443506981531530380197184539120373030945288012090178480681191698530144388333960772007977669135288531369603912425707352336842167619870235531722578779335406084136920926727875132802157543731484614685351535074610505345427662965400628034197260944418807682819756374244783710472986007179901522500174857348511861826771163914870421941921299638963602308563015213724268345967529310971477393265037610871440246139113619216108329654747376985296841100126692285664584139867672332887423937157621300283498924537579093248770091818157667583043875979811116364372936168961896441784777013025106555778083425801855052979168714288822526377442489586668569443574094997810692351252956530006432690460521933295696802366674402722048912301785218828135123655780174875516216069272690404119700953825717417254515325642082424291736995230978190375399136241758765848)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [265991426019929860462761514,130084529629554368532616076479283733368514079249970,295005647204031172940551756,649561485105857106116966660152633786294489291019835079,3387157493904302706545837004557,282920816586862700989273940,294999743326995349807454038,3289357053780812884610885448325533019476596390260204324866057348470635,10385831803403280493030093083170710,3451083823290835931865119514408027533975009965523122698816148866488218,696982703574168042792595524353001270564771,33832327020620519832999479015528358,421298181423500688339056386962997245143349191464620447289364076503,25713755191601512591211576827262758174902669562482594037520352,16949590005323705854446662890811864595938858982,3289422877980647185532949168359520254040978487457378040520580449359868,1125515571024981875574007626456438307919415802239703039]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 41785636970277903920350510908232627679562420131218121646816736396177768862543803648463382473506053667081472759370841648182031186756362165923807638594202145749761930996664106721055605553696710469842707871795362006253224965096963038354992121495547824728272221144847938099703351170303085045790068339469785867884906462282315496334999115620593968330626337190023561001593267297344124692733867276163097572152432002945845155932012203475772067011018033443697297318847406458070580125463240963709893702071023306051694260032743980236171543372470353882244455263944967352190424932848517793222358964107753637939560007474628624959492461688306990874636031264442545551884946187284387450523167967346418593102937995670087669561659558270806511494797088287671078132643469341541255040890950943329121054799376867028877590720159918745187657810433782563935241242312077478158148740998308966121532443950545499890953979742838878714061716524594668379428717703677221283604372945506988420023191114642698330490820097557467049874953242892389446013917113416872272832741354428978916884375727385844041987703764748988658583113339329661462667475101258180641516616122187665585780874390873292307882805235591166066905407205937498781503305199657155187128577778123835704961393457360996539348499231372437479398538330606916815156871510367601948515815204017082032022166178353120611134228001805767876242857759889624157125731691119601296645819529407717476885052251460750952342114940611755766318160823563584340492708198686758803161465025072864570971713700281366741031502328092578797198560242507056702100606393333548702635956355026205588995571495786574045364151676841471137942069444847505828795480134586014578105025204291211046960971797018294080042618070298762715426508334276649538207433149990875425964667613814046726075506238391360355533055060254818070543519638919399644532728232271376202452612709642420679618065693987177708235191222639683043926104259946294343037664278254264891136558640977117597171354912234149895962014598375864154701757020547697280487400132545085245705044437738311590196815287948042529305800829774705002033030321952029642727574712758604991331125403942861707718070840410216828979228920566217754568570119467281572339564476749080374423812353741347128303064895965926090587390227126249743154275595598393709023291358027629657483898095380646327024819330248570834337075774580671764202278178710869692100520182026119787502759331820002110234730472583896615421790717014723469771843720685615740273542181481093708810225851167616745623900776581271862967850668604364800096848726195108396622111657204549001059484742750738427750456569451769590131222254896383426441270654123988134195896894891490567985868891721944180639931724781266423695964019078174521072843117804457454010524583974232431079778610403145681188093154128756102881425927877678961238908051605192462929695674692820243647221692670219411577168232)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3451228637936306413535519377444175312441762099800379792928034016090302,49618552527035790075035519377001780680624605358308596304468262,51425156218603818667430710041560310294408923860222558404499768,25713362872743050923663837090423807695751663165267315035363725,210648689467643850137480801110430053963935380974423056979335731599,25714073950674012696094115363444405439212862260220008226773415,25713068573735731920287705181530449123959565019541250591054324,521544377521391239060672970781332035518477780831395976665068934119656327966480391191025572351]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 746819069840429311904044376879414901850754818425435376740408921631664335383571278104471052387226726755124347732190298770587508830865734014672071935802363069657923014934572548157088620777937451654224270810142403143148802294449321359639214201016624730070798416010196845440590900865248243341515534864281774560882910947564001313498437408363975993515576650227680658858458451799559727437170963371287051203675956689618667987088398611197937706431327357517820225343202348372404750259813793931784742620113442179585379871180999957986273109594509167199462033824422110287316299852088023444888113722963838450437713298241498676888694268068158472270030033969979269025763366824034787213090510374012067931453970916138847898093913464138123520355143763683705186643792807727374297419925140094371406967075492726488182694035680946119139494858579491395766059396451412701090614788645117982125513018828783029032218309888538623773564522319382947684148270365064134184894389310705729759587303725331410249974035269909013311264914451671981141394875317787111126543157250339717058047494591564929320926896408729958284903674322303145628355627401810646022097628535192843784712736411057424537398747226032237800765146580654784750444904195131223976468903145171887618286742734496882373356613068039410753356834580279849599451805777778667842930889199597843769084783029801429020176834088328476762429608364054581565214446165271625181143795067071030101359312087392801323045145396274025403774722454492263719511740216879508092504971930407558621341929058770880471773745679855965042364495676400069315175367868343009148725585598967573944687910085762656484460684476463130409692708288342762892959578961070599295753420185898324629757163431596269557982132409831341903122791696831207787096460422189430922724943017384200392646937303998813377007793237830002040300461719524232788368724880690865886305139823115750157255131148915695617709333422063655095337434368274890414712196442538424110032856592703839498607663152183765959053964614815414722028638907994699240675237028208707787028251042311656808223367476206007839465649500066696704034242510597103663386895857209626668720466599809351121704324034174644173078096145573084037212111626543571631922017626435846732928048587358569525816092336894527008865807841213402931835185594746263891742917451496919313117629567652408335096567926413113977561287580974944505787193751130545704268941097553278108690503649360713977860984278606642649644098569681432301666533841883715608699343369419563690526964388262212437312019231963033044270796616532613723023982623766191596223938303135664280747453542160757393009980417826731790669172005917271133958878795972577508609237619223208113241686298841661749489967948764603449819164913028758215769063271085972357908495743139515784228714914968381662500260198870296173094287593049361426827300)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3138802316129850087923086643107013698428059173187674856009,2430885762668288947839609000014486166176067075472229734606531325193552741093759565,2372738613152379081846049786756656147435168087690015039435795109141072,1017757227535476151114794705211347600997864769497750103,1856687604563617845159831013440524493937241,199031789865316117994497521994858854581865957072360259026575734562275476265713,15542989097440544386298268286775510302077983086282885557010945674682950881851086363382,261155132878085723250514679,1822397662340189757831845305081,3763492480676610689263248235263,196317912773816519664282096962371585963288675359154089501027548187031991900977,3451279650788496321736103980992289472653032543495928349749692925893427,25712578172168403356371343156811961723993322186502060040936299,51428147967197443163818406562915245110476781658663565841292143,28640030157249989430477396732697468,25714098410739193797600521990732694131730956812231357971717084,1897358339718086599791445359641836861979027142364443280228112252111190729255443426,15542299821501580862472918310522427022057823535282760163873422628887661859548609010678,3451274714877426244457757613981795629803031722626813712197130713193471]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1170300770229915618218435711164885017870993590110718854937757519036242539990869910269424078401302054726041816228372818515320975635395810682893068289957206357341344652812806600614100097186230492447410322104941137824312613283248105505415650516748801019488068961707012834494244365452194928388583600176139095461572266596249270306073806283353746601172874476796885355891720331522848942469809803962109745214446350503517995949717623363739476818508223040038616286121681124060237612476674530368699294451594726165674361235805584094304837811066125494732731905623796428742599229181985310595602053570821784556782591273484641278757808883453932334576831760407933648253427058818339529717274408358913831015592425952394892511057495948834714918791081683559458601534057100282742359246801887075094438280465605947883818839904389904859043294373550270747489260182651334323855390526585707645483633497848398218941826787385646254074854184247278689419299345244928655296548660867968772128051097853367492108304164322156349840112443777649735985794246906462232476179800859017492798244418056401964208921307492340661897210757765760255310706063777737702351405071755586791006872397221554446117323411310749193753822969095369858584040708650918002191831707919394069258327415650785647194239721998361957353834869376000791952366048262080339214673838014082784914827019608387465765967968900633666396589418185559943374558837516948944087851636354498846534857521002730773728077155167703335167379214754418603108765174778556066287888599940467801943284829909410666877971759032873452702641537827990893181020888808791600440530535206460279104315462588878346138987966905469342629697473867928738053207814007552670073343868301591966139643209884638145146330143514635227377697052078610641058499572828246348230137427047117916569769278998121763030306647503153352118084841125896399298715653161534337903293181354770774262789191706845951648575482275078064073925209731707314797139598682924381289243058107879820207239193632247443593774532762139755295571098858241760985655972514890297892046086638933882124122569730185457478621735015212926107374947888111502255821698956647751573360187375461496659789899058690787869482321277616757339066401925475679008649377602627561867640598701496621692278629264079470143230225351425213117028613104538330344634994216588707715517386265333530737773766074065972482568901526896387869229197479008181602425718069871246522508232379810895923747780214473159854554435057385283671356525853612876110729506598774162499022355151542232065165694211028925362014807037110935315498131311486564732314575924639170787336977984641625532166862097350347444525920173555148060106141498500571638460819269449301652902890713531556918262708824990014335941167076063729240540207822412990568006932861071861179140006771046342239499512958633045861273848828208128691836138155087609432294119708750441119762115215900)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [23123214749892438353622262155467960,309521022099574049157307580,268400128506448524370337058,383147272052868328957101950826220072348686348970253637,164170043321144034932062507691821129034,426769706041932910147034443,25714073986591876935138388139836474165502632787450316317941121,1725642299074598121766920194994112168247278155001430678298481012399615]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 7302940949692300438997358201634211677428001892356325245713634590868841395418686648494367696214301861502007250341509879197937189153525599878102503099098057661990504789410699806961280343889350199090069940013185811152508150372254509772833362978620666402881570437548040615825920115817030318981797893294321669941990390084629200084424297444187652959873514543542044044521975642178191544765448272847412747106097190367856371443179428793914286913004651247310915638777153609572603220536735359541505569969447537534070820470330277751122383200655012688004219756054078121564699880935774512424956603929499522260181056578960530365216334825420785616695810654155091898535430206808820024496478361525721396509684901109679967517189329939552102945246877375020323427403998814085743323329063303204391360156738704686129637124875753410859751758888768798771815466322781584508928381826023659353624359701644615635651458325561313268165120535643547395033930622130069331720292880039130144206359761847737605993573932391605932388884968131736753420288820601793293057454511245017401353238385982891998159616785455134209606659652725878996753735744884039378461502011243723230938857330539090428513418293442891806422495768792885410856172417209687290897684107192610925760860097583733725356842790029905645831453548291773667064994358221770181455949812785305430850645199275690380424946516670571566111145081947609108964234957821741552351371747576779660915362488641792249724997212932585561721863858185857282414445216251358870570332024651929864093487506437085447751189138307240345594831824420615201208792243608772971757404229298310216486753520952257641126874838024545314313742158079167761327911980045708792588197367111861559877689945058352027462139250568091581102057966054580247676310991604284311147203763417462951363550616608293677974681705397650807129431904746909356249123900330977869794992425481800169852798751915280678564512433263475117569131769410802593732638144920843741144011344766144956754903524453638474378469530080846474925756947568330980002232381202869676062927190374457425501488287356416264446977273255851786516300894618877976537459208539443344175282616870698060599889697933037457216028229103168859241061454201207848069657081287068934502937123851925765205782791439225976732737025314575399030820619446428978003351643362826503681479324609751789446323884529663566032311127960340442422619776504423871961143640484850723706828107335274223241705279003095021097926337904267858692180944899179667358399492038312921765503164165801633869606820702928659868467578049989375509769779026708910206902833494909932499810665165449937781465363483258785656458695757606252102842978431932371830173055687518586646261829785475414698478721392062531162277931976578856760329127592093649010405262246962035280787140931097420615415317181279503109182117937996436)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [227305209928726561501765206,383158964110606583519678273543147281957952907957919432,28271278678748402959242035345659749801213796169373690662399211139146079962,25714073890810540077205040843079246807572320011240845290659587,1181545458359034043003007769203844200554246,166465264740356053444504170827343474124076467885984094619339634654050372706072,2905332106295794177116560453262357662823620452091928314583689145635938697656557398,51425156341344014593803538983102414075061462832831310739169222,51425156341323188150848305147973825221462163279628857522937809,127325919815717564831092554315537836643459835047050226772414843140037584277699196113805311]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1387345366862206209729459058304577455111484380496006294487176897399203627758169782475307178216200544366421022997789666925842895817571146681729424902922835679201675651748658767997424343381943092141296741112026169583601192475711241520593347601396129199310902259812187552927673189447955769881228740159643233243452610476652894217802521071963211094354199753666145617812843205403880860548649759689199476871674095492572144638173563774928388152879132156068477822697111309438525463447878067392860572341591516277805147176302776407424618206208378010388398123636981928626995314046991084840873501801937568421854071826983913852964934232015217039168305517898317426974952627720304487763059947490287465048705208936999699153679380354436390937540053166862565691129509816615882236271940266529615031524422090508590742116885906604599100880309701711713985565130735571396619759899479753971459164925194465448868474783169108007247893780979008883640792114887683833971279925912670373130740288445037738933841783879521941077962698613612282530627961303555488676609195559910658085066752721689608617524949908998062550992309730100891316994293647898779885505476006523596697054715231355380550550257693798731483653311212220562194485983242370496924187669559772744801265079972086186921711476546083479975624935457157896528629680118637514431243039719152666062351608898192864372050527239334615002669142288676117215436585547676637822298426759008477660698865948700074052506159720761296619467941266107985704507339306351361929713682285495018429104022987837214131616224309433252475009369873650823816381898207443808104967215118036530731805000041795919132497199815908084346415861913260966728427866768605398930680801490136493570786792825609456171747622069498019192100730038825614203914922216035772159115558951807337250336763804574763968282397930239925565491600234925781956595993701356245092429454070565862426682220816975924670374371862552840638674012352765393229725464800994327737720789394566184016973972365344131104364870284963388807737872166364958472677993220360899544466152088211659180632011072598862427586787022821036927252848825221008353852288557040270662934613828606474433613515513923289822128993848392096871970063487221385759298124428703471309070908782782047839687799987685907995351330322116917095054269326138854347972701513862785647688506784937400249925717906833285293348480151267401710697379593581179413004558595320017222177383723307989504344647366250105679714568331431761310675207854884138021839034051217380153643096397328525092660946843198864790441618352273573327727994341857970327190154220428077213907826354409005311203012675265383388205830075293917034764824539838749305283391223948588284010574077003057013500414383029629929060350975901115668432258072124313370868109936067221936823090843962703712803339862431026010191648267416705306344)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [295005056475738919154770008,25713951291167270672270119589418087702049329413273429322654067,383169559997477232565835250258184475009845413468856743,3138928039250618253124884238931537924900674899698329739695,25714098581356722173528610480620973390497923017701498730996205,93507939739852978232002894035595313704398811888105418067841684373704455342848395880849919]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 691833408860299896613376052141732952166536109643354328868000312795174528262004424795972035236532350539622218418577699267166654335560884474845714573440226347891538247793074837640156391415113293606145241258785837188751617635256599353876755876344142768963711346740109805178351593182740435270609186680099773271425758395630703823386832270531257217882500500269873379514603504539983515567306633126686265834587976481117038400276901477750384411221387557720451811532474712987695980812197979194844763498148090657970130670487945971576829641146886141730539062623452302766136646781370014283724283546222982736645930538134706539561061078029906283002183344609573298090852931373995691786425709791757404966813914587625703897318235239657432778839794327001363534251829468773598530627992439025405542940759296815655503581508641247135135038045771669680153796545037679007925586808605806952876233879598134657770256453549048706432465498930091264867402714465813732060806885524242779944683637830802017700781644443104481737352953548635728536965067410985069750348260212877760556146089165207833942197608637985336443048978426624392585451676503837419085524989993572928897704986616289599957250855319804709289553377340592169914829925504892861841813593217136874543647312579175816312159006569179095421995326905899604086331515218218565101401376792207638395662562597215956257960661157566307828944651926117958572355837842483703999666148078392174823704496031218523132528724540354867139722275483121148918376255820402028028958234346077802137674624998415633694676444744368015002742928353300795622521472867365323964148380399175542560476916514802508126492419421369048901168536204306096720899917336635699779878764520939112342577120657218893238563464985530078833240214533875379445044570986188760721449185576522443991077348705056928726788112135236571297458463641277597770463862469605255335346161156309870116062536199796968529755266634772521928141208264027628250187061205548489612189669835746649142091582093193978231680474557530571383249430232568591793622172195358341214482058031545460535841159438841521577999562944380110080313532343021366819144573655637058955270436402392107665219052885348981816456177403919633219400440257720155953381452578933720964502409816929896830516373406433537176575992780894731897865299799415874023311647383346941804725996928492077843441080788591876500583477232539204838314377729759531651237371261459032966084527718721087230343963514197750069759680478841314330477525841521470946274266331056594234719938924928885164344472346860007143905213952278253889560160418572004638922105652844210528757717263067122245982323464243748960049821278810321772337434493632623819766987516250407775644213813531126092069831315705927518964565867303043927476098394411818042103123546452639479574119028294758080811568407064617254724)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [46770907233016153437146234231716317425374872363879]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 360 s41 25088 (Replay.Compact.unpack 360 25088 3442746886616670266939051010060764677273884261852012701145076418137109579425984780029417824877907097330054856231052906886070609200129194024522576493869576877063301891814228615693952313509296938392085398665169359774890730836445175854995289925997845350501073539848556042990682380234582422108541449665988604425349984774737457781831456991032731249968396424863534110181033441503435963330607564994869427761446521948190645736658654431450681097083426179317261156576014627260815836168461875101945629144559127330281757022363012293909057269167819427408713417857794072964523607963142691496353943286097999278470642418506207405181421467410093976162109358621365413050111388124866594699754199647877761141115375216589642035585523247769951776187736954808613654186513448186965543085988220197098346342635009732350598772302080995632893258621510422567970189358889467971519546292446141538075721676729889483138724777778970208086072412691183456641140956550859090989465366589753706529418876366963840032728944794049021733309339686196207121112426131666584771244212992783215337380055119425483174389781335101528597091399987884736523011990062579295007774239253512134427080347447564310745803730216988682349897353725245873222879374521884830604495687188377138443104442717036222987950206135826108948706698493263504308225373064184909535457137116122336339155772717423712332059955835942528313719906268352067510484020827544169438046996820788431312418819158214210155716386792305090274157654081843217949311527925576119414042729188292201185490669801400789292202415329644142258537426206623925426390369335739943561991195639515720086702319992239624324063590927983578934865646704692558313131654976666883612759959047073141725211403929386880795755702106073418439868512488948040599423431853451436883138344594112604855023176502736737202492597148080748367186506450101193660792148132740197776593971699078763153689927949063481157861162729598999335515025257162564075464438232206473435729523866346089174292)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 340282366920938463491117134086582571008 := by
  have h := step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))) 25447
  rw [show get s42 25447 = 340282366920938463491117134086582571008 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 24 = false := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 64 = false := by
    have eq : assign z 64 = true ↔ Seen z 63 0 := cell (x:=63) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (340282366920938463491117134086582571008 : Nat).testBit i → i=12 ∨ i=18 ∨ i=29 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=63 ∨ i=64 ∨ i=128 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (340282366920938463491117134086582571008 : Nat) < 2^k := lt_of_lt_of_le (show (340282366920938463491117134086582571008 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (340282366920938463491117134086582571008 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=29 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=63 ∨ i.val=64 ∨ i.val=128 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
