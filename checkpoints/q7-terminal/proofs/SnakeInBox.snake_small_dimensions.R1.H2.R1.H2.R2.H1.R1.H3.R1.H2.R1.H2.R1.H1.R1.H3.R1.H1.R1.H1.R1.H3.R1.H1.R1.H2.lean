import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464035519238163,14765297684,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,107763146592284,90169885888541,230908448903198,107763145674783,230908447985696,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,239715280654402,239714206650435,169343313154116,459650896138309,486040249208902,521224621297735,486039175204936,521223547293769,521227842523210,486039173369931,521223545458764,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,525622128906325,490441517404246,486042933760087,552014168559704,486042931925081,490440978436186,244119770468443,512434434576476,525629111111773,543221297156190,512434433658975,525628574109792,525628573192289,239722258862178,244120305373283,525630184984676,521231601340517,521231599505510,525629647851623,525629646016616,516831405510761,33021399147,31409672300,31408623725,33021464686,31947067503,31946543216,31945494641,33020809330,33020285043,33019236468,26577834101,26576785526,22281818231,66311590008,67385331833,65774129274,65773604987,65772556412,67385397373,66311000190,66310475903,66309427328,67384742017,67384217730,67383169155,60941766788,60940718213,56645750918,302267762492004626020765831,274910391472264,266113224183945,266113223659658,266113222611083,274909317206156,274909316681869,274909315633294,257312835670159,257312834621584,257308539654289,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113759547546,560817778692251,560817241297052,560817240772765,560817239724190,543220759761055,279309511921824,274910928015521,274910927491234,274910926442659,279308972953764,560818852565157,556420268658854,556420268134567,556420267085992,560818315169961,560818314645674,560818313597099,552017925607596,552013630640301,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,19797929666750622442888318721102024,25962752079892577304330685226324170,305892473645230301950415053,468440545136851,2416735833167915194936870965460,25962752079897299832967334202347733,454574999821002989960433879,468433028944093,3723878398533656513549465063647,130083280804198016664320581103066182614669075943663,3763492480381300689685440237808,27585315141255268490995351576252657,295009779833293012843925748,28883389355891336869634975299932405,345287726633211,30830778016307463190435649757548801,111413072130,102286266627,113023029508,102285611269,112484978950,113558720775,99063206152,468434102685966,111950074127,109798592786,295011403236843491831714067,111412810005,3773395998924552176819246731542,696981374102783361978077160749058582122775,101212262770,3733781917667420008022474756467,236619865813851644096680911161841193335,32470161148251430588793,43392550505559740605572997166602297840033292582582337235194313,17526111584354617685492660662866387,295005647095979992025797076,696981373615926283982748220930853237166550,5296942204771954904156441232024123909227431469229189140968,1499435544354132633759362014743776204263480791602406176878926063609563561409031880546773111293,212686865038479993867516918712809329151]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 170790851763637699826677720880875916514084413444345264768140725168082763780954368921903208664265625023483383585162367918123207037178944142125441126795779811143726922620857876974765917167893745953569372037837446490916119800438676382962155396257450390598412649002470743602346825929149915455848373152328923709076541126091316561310777486308269362163034533271932489793548580794392937350500913001273834658549615946884075458119506627071710947524618049932369542130395919417685705757327751040603012428499906403868946019216830604751665135739941319715048527090885446382583753462207242142189668682750453839756798020514765386306706086687195712824325325692984757085988973970919665687402586840825828045687213096616795189340418844995245838412144624746180973371204698507348861994725817267433382987948032361846609877201266354368469609092733016192570995645590452022919994209464159450453124986946494370530314751702616179953140059598813891673209017348531809328693570886937016364559527588259557791635694720964955914096288342606679932397921493320098523357949523100803909147214374881341358906935881238892799911209876190990292934271269435485970205215047330966211406878259737493452055976139794733950147057698283653862587192781600391777349882348679105714192840663268835342689321826424185386905126192852633779337992251012398939036062368210826682729350719378735021948944217396097656177946056250932673889407035294904031563746886852446009387510388618928063890941423466059016845967170403722569897371543775657409601357484980019934034254036837444010209737665935609370105774603094691187104665756623788689065610622262502688506036127134808837125427181605835570400244700063380186719800062762676488637040570204325016842626245244891341664608502078944763545578556225954812030866723559141301581891940916175812998602790770370374256780144575605226667589861337352429608782978108768972030059844844475600972419704736744672466739876894549385163945279650912969159939109044132177416312933204535435716698107533167743549730696472372501411060751015591912484035085412382160219250605044804623122978140767556557648378913062722691933673201244542735802761403712665941895167360065257209054923097437056256248543555123403250923128261402362011532437171579840959991518739189593402208385018065211340465614055433334312577615398611416134175507818516101900251874939464395752003715342985325145742664917353888537562517631252421010536129200973409784612146302652374468032819056147014036481643127936254343051672285811495186816147664562134264022045384771039614137117089857383058561128726343108494714754760393836366995850213370336433603662873110374460611700924337429017310087008406146312117183242444430481318903481230684941344869076889989494631340695834597142035995204318400651056065721023777473772450619091616216835087278717080788012905309965887307669415322495142671797652355216126642497640900818533201909491164391564992401791177921322804171832193137814154088516290480894078982627425151305979165401153696814939085076618939849932559784772891800263338613718422582691401088855388575224465238696848547389629022810384115180987234707976059959019182111467868846820404394545576004430817938830093185305140156672229603979635956762944214326435443447545538389853595527930718955649054019623187440526151182803298171234305216997852284809680653963650974123983635092654646045008361362023046599721868767639323123396587261585311908804129223558919762305822531097074593619407426833704605581335309442131487194336385340206144968314894172239309707916606508588016309934241745572250081950294729702244960525229290661085637375725074104572345043772308046324955044013658571757452294068405056068169895308017479217185304803236107416986714114)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [101210690087,16771336546733791791863159814827680542777676341,137390788881926944998404127661442994149247440425545,2828570663971066442,101211738726,3733781915305948501027127824999,3477198968457204328,3763492480381300689685441286761,2069153403848387370242970064074012760347242,3763492480381300689674971222635,409051883999852,30831174205481346995383677681537647,32470107067667943396112,3050483746679072898637832459025,111412286234,696981372966780231897218115868670189933341,1911606726309908463647973577506,43392550505568510106127714486175851542983042523473010548151127,3763492480381300689683561157464,10705577402895226992347561985749063910454367207,309521907741522755330184168,3763492480381354750475570648041,2972668251002508267,2468265072335000557,43392550526511828078348821401970303804485441380595616081646574,3098725050708693999,114097165296,2828570663970149361,379621450422038109478523894,3369037809532736503,2416686261009979831326678324218,295012731510465797989471227,2179001770368223919152820294653,261159413819828897054594047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 253078836306869521249569227856509670689826410818111124325987101119116164974809160478779599927871900896840669467223426934474258825665270248048964609695175696518845445101755210003270627157767370797424835675854178686505775652654874944638411621777443531105509757720202896242040544805245571763360673447919416278265961885875394380239010253679532316584404943688478643812654760234692495852360012926366380884364910567303242825043659238412154918586078811054618585863032926389942111997778007414775803400226745190061245086443348673158725710096008084477348671188990276038104914257313812868057846695603779915017745347497271616577294893453422548387762121522944762806950716413533213943764336811653954763438784418371428461352770058279876102615679648877734467388939910707940025509293601896482093238767370734024185564894511870495796833708991841342227746091646477785815029255051233336967101724554419172606313321252030429904918423705760453031059960566416277130085490912896340164845247395582745918548529245209549122115146196415514192426818532666799059159202825471888330086933617075655362582465713717025063556210985612296722312466911841938087899903067329141240088243985151905755177868618723177227613397283971660100434315767219667721134326709243551292151124928518652323368362925725452224854357644193304466564596237796682736193007741742979602261668708106295188875817227661234684171645165264490341929719768658519338510071184550587475689092622814159597983037612818130143181617408652310816099849494932485711100954617203856589173814109153173563487640219513705075606349462863626538744637994533830294066628314725976344198376593165416576071622553568137317324122198701093461049975748044003784587388463649325205553358060025481717730186629706642302047381366872248955988991678087069649616556901137961326893162526773091627564872577845761891922976229774763797908426694641243595339087790789805103834630191612517567975541595337083144106973069928909171762435700943236063369005179749014441477673134810476141941531359449219635740332927357012543367104580747480526722559072013424628300104438378067436854223657488055793044508457659930434438834402558618421750627981972102191516712675546432374778863707908042068698610588153964305851292165965873755462616379915065769893550888358493045234529827443912269405184431744016752721030145517431652077699874696511766763945265961059344107689537746684539442330760469861371463180083369720452914171037266373781566806290305143264912661594209671305024930979656020729376164682323427808092359566192814401670466899858885681864764617731736522599380446854634599080962681839371069269634407688767158851861420281241823741356092812241380593370652214778006114751403980295165047606525408952097351142132349715223870777533642688674422655562066568230197096158878485045758072150719768162967052695296901422312321983859999526391846890647101273160688031740223335091907834719382572518723213177793351994204231128986834776202297296)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [5296942202943338388467656007338251705363486081694350578689,20528215269236653302680787537269765,4107722697297138695,25962752096817538851023880478266376,295005647204097169408267273,37340101583710752510987,33208030911199812949005,30506011840789780536686226666984462,567352831906834,39195907094,24795162540335207420951,29517817253581004346392,29517817271173190390809,29517817271175069602842,324003336069786156507730971,324003336069812544786797596,30107896891158669956125,30108185121534821667870,30108185147923100734495,3711348761659151393,3711348765417247779,336094070185633119124132900,26861305980577678693413,31584104822205959607334,27451601799733551109159,32173968282603196322856,32174472690159777059881,32174472690159508329514,33649960036470056162347,33650104151658132018220,4143711926126646318,43978947499132458472496,3351060798986622002,4215751927441757236,4215778316257694774,129756600833079,402469848454200,411265941476409,398071264023610,411266478347323,402469310534716,411265403556925,391706724319651455163307070,33650680691584670012479,31289353326164871091264,33650536567599693698113,33650680691583862576194,4143764709665117252,4143782303461774406,48701314078768254817352,4215848693592888394,200133935993931,472847183615052,481643276637261,468448598135886,481643813508175,472846644646992,481642737669201,235322603574354,508035851195475,516831944217684,516832481088597,4215875087778288727,2047375332365407694500056957029581749097561,3109936301521524854325854934106,38223563444901229499485,3763488852275532137509664199774,2069153403604909313644324564816465576989791,295012731618618168333964384,2386981745581888718978416481383,2416732202847744546635873948777,899405343495274,19797870205724148533510801257305199,111411238000,102284432497,609134273762420,101557443197612856434627701,19798018802064361204413032713819256,37635699906033354151034,2416692306082340262381890442363,4139811735620833014505708590204,3773381483992414502928971338879,3050424501049752422387882792064,3763492480381030438512956445826,459410703171527897864082564,3763492480381300654490598872197,11374692338253528000999674354067571808320525457,10385851615283155049269660640613526,393640733709464,3224852227480261786,2416744296976998177242364417179,295009779797226821958440094,3981650504696468639,275160580959274943604685319674409391265,295005647150023187554440355,2476113429001218344078231377061,251482546378110312668206246,272039746142385536235869353,113023685802,468448596137131,295009779797226819542521004,2416686261453242209024809800877,2386998669362771676685198955694,309522645467146318597035186,208706645572185471189752418629434807481,23762234893601007637693,27894593875670116111554,2416681425749873643331191477443,2109658994280714175353414522056,1388496958548881500465190639003944322733260,2139417918012038282890023048400,2069121502376488532262019579972065099388116,101553901350693110162789589,13737890662200313272906749523541115590641063126,3723878398533872666537954481367,1334050452236177809804507944801529506174210,3405101791461774627,309522645683396082896180516,138856662036971860673801454674907067695233898452266,6008103949565008064409441784374488571353729367411618092426,4233764126655845771,4630230433353635212,88066000787961100660617647260485692011685762962836,1852891467549703075942907732467354235824202353009674788524248089346343786949383637,981958775344629273858583266354772688247252699381583510112203885220581059316125925147628672511]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 270611786546230535914788482575232921097635291058876383451637922949887354523242785167932072420469740565944208082882647068448980038756432842573967111259473694222929450678555632886839590496909705615488546111470584875191229180494034084872594630103171755218768722587919209993246287800857894168036814849985685028795071052813985967825364180837790285204781046017134322454032832842170803343787156010795320716844947471049453088467601576180914487631063897863957083958392371448791740697387947840741423683808740620648180709260098880971968681107609276526502649130446324185125137469224729926425419104636759647368456830071004552459855951919119082416561592920608569958169811389614408887453586674074279097196083224323067544697113541889075575676006808765572583350753024281628464757039339810032451764993617816251017250195333512388015225526119429160353132749608464435630558208166483304198156465158040084519652327968661415457388707639715374596958022627474445489653809156735794329137102230646067741971360859375178683272378524323405633669672121856476073335171332564819187225395953432830116400256675704284364801513980169858590114320193475554779128457798436340564097358326343268189688333564846291040627420350239872861478130559635269189817272405176043750573458617890472635200407478701417764629405840319670141335207756429783710755085254097659408012263608361346433747042553418140744819513435834197953098870985830731889872842830567928462091450516279553602571856390104970213581752161502362562850179946100554293276183086113307559068375781927344634715439368781721733909407547270579322789404510030167557250267776785692785923855131724758794698598968342462893557599292499027022164421970227432606501631460381171894947540348728256578824134258656261947513023213451881794727455816240096951089834026220710980297420263023965317860177714400887927261726248152267196449077798203823866894638743304341797440420260695735321359774332735032206847669997976978017660688080297122889213439849346515204541240169979058921028626613582063818194169270454097696681165552545889385251984022687267456019997291935309108879525702125686335653222639200959367191296867302908474246711957989119098988329339912214765741336017825683917280530923852407202893540594567730685443592525170676644231020631204351427085465364800646018552374353517283755895347031890778639500152391630705828529284554286509381352864557828836512962355012966714035155891970842736581271894413933138526834009942377140815429466703855506743223589885356084115721154065239566516610946676443270944183992420121825123577778499249149941388713136521872338486406443907331923253046359236186426453685036494125156959098163625654639626179571228222893462242100295029634384519298779001331212621874805209690848673011566814291682393737969466235017714851903850284208515057250304517378131640468252438075895258000277786432227036298364337500043883408763750988769345713160025877305393616654598161062282622905890996523494951335826925065893189706329086794554025230639253964067053535599351868502611022435631273712882916884018063345541179682446405998659672070389176900607009693685530509929512999645791922738748120742878388243595380951880958993080254518073827811123027115632078449479169415818808798642742033332706897798903284914909785215298290389592727438685467832313910939576)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [646599390007731736873492986684035508147909769295959691,297428516934245611226207884,295010370147122172668810893,44196093159322252912555891630647031978073675956256109041424019,309521907705489559727773332,110339331737,101210494618,110874171035,4110115682525797128192438310557,2535609509748563508814213519024,696979375635865440794415236090391373354673,102284236481,2337513710559841927693408278331,114634299196,309522350427347328759076669,115168024382,101209380671,114632464192,4228957926297193634582754236225,309517775202462680950511426,37783526058004213339981,114095855438,85080409446555293239122726224929232721,85080409416844732296273599627350251346,3249035627786813218255904364698203102550751638054004233396220363675502,218038648324027931264090716877919264961141857430499745961164102253060634580923,112486946748,3733781919438559667069225146302,5983404415876318075202868382399116503391145548577274337225,212696033321576718561003085986099107789,3525797111177821447951516571601,75531384962498129181355072063979795619582669048610158486362072,218038869220416778186573899547351742936901677213538085976177772980715355379699,376350906094160766956969792026381852188315151768082723846031152180547228014588,3179184781248341435964895008767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3191029650901361556388765404229334790889018694866142950620522932112232329635360263989715389069850179659569466084113577393379944871018995065910427151612296178422242605628839776317439596570941948688943642102578837283740026553554385648497692531736787427179530669925007634740010155955604920264323364158280059480075577855740571835221376444285013139622675755879108221804210478673430708983567386146588534504217949355076713362000579945397177721594517975492320585702549204360739504790030879631631551779222008051359721114805707132496158790102898313143083715756031001285466711685193607296407734849391113020815826258546352165150047849246811857589806560055086251606082093178126450049186199046244995177010768601224087575065959154719324617536824667917255818470358722963688102738658117104228801319235120065660853361269283595896701086943965421539594698864256086353152642168426000807751307756292698323590972761325760720436039185676335296638479532203766471052822553566382533097015185964872364307307036474649780420559908846079783449468869458953179345906205654338884820637528668496394430489873356912020954697072770857215734439608486573198703639057693356029271648565120912009373701389491403836481367683465049878501063089396461966152529149826691410991962442429172240315369435987118704259041968629466174580731922537492891834321196947717073133347082584124274093999238979230052711405634330227367480261670075684501033091976585812755006884767898871639996046087921415103698655946083484897016416942818835213634385047474625623467606909520582487352815019541733194735666954162025846773699611987022095167753610983150296256763120126141467070120373198379569237954486008056574906287912090158246439140476679903127427751851742429181734553158863026307274607500786853620289336771111481794846810018125984648467711065846926758968396624883742955866397390597518266006019955274817972695476656330215933034197260412019470433457160241410661272826170057064458100497706478446392957514868692881615975233306332585672892604059564610651986000690971022770556008646173780714521504956490352534325416608544015320569588482883350080555193166455074029317343271301792630944239913303416247236209877434353600108125624105717472126268853199745685579344190170756488959119777823779310401412854162308539457129159296913104987220224943778340339964215029285339200182539774565582421074017295453274551815615642375422293651222858615600055084946549515815859991918993426868505272157888186558716777343975142328808878634469991369375442186760656075969894179706626867295242366424964387516682019367840475876591940853997408215279574355578457938748376033055778616116436236967129211722991060340432499343918606761560564580951611199069490008505503465432221385953894389701464108268813522186105130096778050547366223340799744984794973034567655577462299751583706146070505760710968297280321096482802456657347271201236728104797990917112260)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [169494257635361510844028435956245076066,26612432974071876165585884099516616,101211871442,3535711512562530955135843834067,20771693319789193640304440762833223,2535609512109782783455913777484,261155133526665655663466829,237277583079404843588110059891242178899,113021458772,102284040533,696981373615926288814909220071280999536987,309522350427347328489658716,295010370147117757171964253,111949289822,2047375332365407694500056957029581750147426,48414305525490775257373574787735677377088028887116384978475417,696978713942792046971073328147257774086554,275167477691614204853775309866681637282,362054395161075104023150086168283769238849537749882020967189977595,8296813756007892315278115900262416372677122559]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1183865721765209024118141821991099176329111157687432358888868890989393361497256712009606731332079016806549441250539960017340579444017853646707895832755731234579883186899858421075595120569267720430904804231138546114327719026717587335767440784443697226013887758619778636332362529126008705710085776100792235423623094033560215830436700711676598454072485509958075379862439757520174082468073946724104610400574735010808790987928490503252631858515985092873052300925716274229263743567365608538872847572850720219379194350151136622313654419408820029430296837290234858709729881775031147107945260967808095054723255888218265470990596124499929328930599967999497792122740677935510116298550892381522452283165311206073608669208622591063264379845525701618870611787972159993517532424892281291879644650455511369535174289768336674072847254361997593111483833412533567482954896924844396198887959035755928922097661498910575157961988781299723371665847455490910254436141682420942464451014753162629916438409121055604286521497721846863064182985421406283629545775988885359003863808546563614276963210678607767295388887220924956623536757052312327765599823615811787966842931715091274752019639332671475142004525128887954186601304259485368592899498518079347667898551126031563051277265764736532548197142490672843754744464517561627871248291789756950335090033837201552559718237572098791225607591842873791133074436347377621564238071634179192775174720197915305103041594779100847450341975584993038593530762702811822757259697880826488540926470961978051208528761571639454267070313155049908690238578634906267601532020183292060444665858071142893529719343759712750170013043564182996115528124761945842291692002641414727382987672146728690263729097124493545774150772574666494820981610096253412200847857509348097992321405218818102500807774404113965676213298225231209259294881617777437514665668400275854110690596849273712351902665168768505459303502770582880595563208654694948423115339577683421915695883467348617418704219304626224580010826097338452768800032001824701481302644434417406913073967164112656229440602478690027838348344687367755297934604850898612464411299509918374345795646918228962905944477828779829624275364220092681216686012547662786104892612448925091736687279467212332155078035110133107784304900106681406864341651794915284433816012939418917593902340879162809100431354514454933940844823758273814418171894794343121349960083454513347271604081471719154851153715985445488691364579148397944286632863972276483335953398126678901533786964035459395473358674355016128938630753326147806638223328952371094502320961619240519883852501107650175150413077783218026016816106778522133526794006930063759895384675102012761753321012899569495984593575217874020143516012001528217710540735182504811920521891576622548107410876229469186103838785161660873495647772469)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2900663432448317959,167502200840368185860079440819627006475,5296942188693206671966755958153976106663699409750815021638,30992789678531565876407676505528903,17525992690126003298043480203369036,25962910554358576839116590825871950,302259202013680962824378959,308312096280054001072413266,1911588588438081488895001270868,2139403405146746744934171712086,3621230590160050776,31732021037371931007577,2139420336602033732033748539995,295011697808224134318660188,2179001774795568617424694123101,2911983632475145831887111037977468573671348973840892288116762817469028,30506001942105612290022095569295973,3763488853161065929439659825768,110876400233,113022507627,3441099793833663086,86177127023,3333000191993846386,4558164037853518451,20528274693979708235415442967009910,86177913463,115169991288,111948765817,101211347578,309521021829358088429116027,2900667845796960892,111946930814,279293744178296237845060224,111947717251,115708041860,116243077765,3441099793833466503,543216461879944,268413411711560621195205258,538817878432396,2139414284149948771611616123536,538809288497809,152736556182827011896477696010168569419336030362258,525612734585495,101210299032,2139419128709628192471013137052,658863766751302283940482779332308317641375,2828601454055201440,2079929089491877701312470162083,26043881727981985266321210938628780,278081423725371495029709487,3060342529211794655077980969648,393664624466609,3367337155829644656380692011698,372358007887384040822151860,411048357058066173695498934,2047372673909416101696358834950747172674233,3477168178373073594,3477168178370845371,4630195248981482172,94767061693,272039746142106232361491141,115170384582,3981650504697387719,116241898184,4053699299419364041,305885389230775280165591755,2386991418316611182935186610893,30505942512520507894589773817060047,30505942512520507606339600282032848,4053730104537193169,36601799413621196593879,295009779743183624014011096,102285089497,3377255188124370147898277370586,85080734143383198393100473984323558110,309521021829358072054553313,116241767140,3477198941342079717,308309292032646041167403751,393664624663272,85075865770813903167380887598541708012,516230216621349077870451437,696978714916476474264982386933970236349168,4110115690790947402684741458674,268405146561409287078222579,327668424645365,3377255187534002279944459918070,309522350427347328490183415,305885979526554850129713912,24989127021736596126433122361940730,3763488851832684163550658042620,2228519375481486008107172141827,116242684676,113020541701,20528274693979708235415436524559111,3763492480381246611295070231304,15659604967093457588579049094683402,3350812277410798347,229719520333741153487624972,2228553230422868340097043962650,115168156443,3496097431305398779741196786461,3733733552221550857218802981662,295010370147111160102132511,35569466286038946716449,114094938914,3050430546416612128104173411108,18256347678913287934654244387068712,1125508632103991030462686182256869025419969172814437165,2505862676308218940559023151920,4125695326173928242,15659842680596105442085650321677113,18256308055159443653868521228507964,4017683700299799358,2139420337929748923379275766593,1911594632919551361721002007364,3260977809439726405,658865094681134689894542967947734140197704,455778612383807453159627593,2139420337929586730020476230474,1911591006289756746950906518347,115708173132,2476164204180790063686679862093,2060181287704392399250813885264,25962752096817538833002884093713233,558584391506770,3763492480381354750471275682643,2535573240645719407059767663444,2822658049934151910196073208661,696959437215928667055878524734971201330006,229723652836803212342008663,2228553230421985696149980945244,696981374102783336584288512231770889919326,538817876073311,3405119383649786720,3050435380791725033106872867681,1677039787589145493184710281564888775662442,551988664081260,305886717450398385488665456,3405132584231770993,34399838300349620723728113476442997,2436538037502888989450579155830,3367340786149004507199608331128,2047364698541441415170712255066095569476473,205376111140952779020607747143664016255,35274390528624593083267,137391190420599654524171460926016194129688696462218,2525669720331436369244125240203,276875892503038181134441356,298640689741153570307316621,272040188053505202720512914,261158970233148043407825811,464033369693076,3405119387944754069,32470161110855148247958,3525793482629348993020049103767,3060342538067312797524101569432,253902021312825652406754202,3763492480380868238557358758812,464033369758621,227301668694507496554765214,459410703171492704633396127,305890112173789270858406816,253902021276796855387790241,276877220307995825177271209,2228553227175755047148752346027,308309292032635029942901676,2505885651211994240328923126706,261159413819881673613482932,16771385549384738427408680128539856009919470530,168165922382542031209002784850960849860,276872497293144161027922890,213350911158652800849216742856032132051,631625224633317973171051116414000811088853,29517763210385475902422,45803153812212018874504323989431710922491909462046297550887906,5419550830796021552959839837841738820487604361680977533933,4630230441943571438,3763492480381300654496773184495,2525669720921750189614031707120,8609116764865172951459555762766826943852715002,3981527350535789563,268414002115584923433704444,94768241661,152732630750713943514553672816523737539425365466111]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 508812120506318398221799511150647704543588287862720450237891688782737850368659872332438859084699751457968160478012213680219257180954834716246154442198243373640486233939981869618194978316325046508822815504974304146450653737383771675398650536652911538419893149685124118296078062824474663560207096918376233967802118744138358268673001076219812604025216763940271973704177532254870990028962917053955923447637908856453124549327987608154498838107646140976511639800429160522238337245862026973876774151344510979203142798239795036270636630917462053109924590458474095129022658837226582399169572514266698255972098930096849182498247584617147225504993741347736450125963192675047478400594848620199001192737606457398784230251008982799178182773965043741148331583496253260962014057231141875186028484180140547554055691371519889482162218443545151757093702244229060826671857392682690743101637380462413351994659279980526004809332096727219056102608333033690327234904715354068434697557275176490053772502101874327678357331491038155947827653706011366738693225176609374805095749018960082998912032855743647504643682390881586154454573949271399822853495306666043939319972734135286686557452697971849787834791836376762652599041963693291184307749721106816710033233067756542885546953072586525181484985635858361543220376962165779213497381978322958882439882223848409762151052274168068555231938359294566546939368582371735355233745862373461872286846151528106799278777321968282807191043204188234662947266955341175281333517095879818192676446842701099977964203704296813141731643055075508788823687849335329894610703093032506541474843431434378786084800718779783223139058588284149768001797963177219667605633728921163476657017765434940713314675821533752393261711841399168623518813827493397434653902296674466799325801015237311171843091423338468692645555079323386029686833505714887796810237543453514719667288193921539158964966333426430569083429996517840101253827801585265728581353626907731200959510221222651917192180190469929400383502822001355729729054034710587629335869767134019739037561151043409075140861385229350921863908860646255122808277546643628382947575988794437839563472873809213552094145373971227164046456675852187364953656838489822018640448867763877492966383684990086791336177324562911191097923043667772703390103790519543545064458388712144962614774739458652764557943049821446163148467067561230190387540470427694540327550406991826177043855363209271383331155848324241499575841409095863816439573673143707254662764808055472933259126644008944941970545381290170970111506706618746788371203324039509904083971280577199481386612796842515474946291934764276245645990509651352314996046691988488645270506313004616222350947536798668584821683532612112212596200610679822223212698519765919676812072615976109141482416405703485337801333208154389198652089556049298009305878021870638734353298099514148574935429279741574292166976054201004541441648415562773448768086082126791355272672471995730311948540458243400957905098063281470768206768673824534570202755130126380200275415661905230839235170324309739445604220962335426228622005092887586837994440286209759447911438748004629260522273651532745243668754440298601758615644801413699800938095563284348488992954960654346430575159095752781933050592858050160404137249444946895108563607981392009252365118657058591159144850646393111243300310165933892339088501205593390313061522716672716151137586722974404388743204443442072342268348073531438305304347340400254712090710760591508913145167603483468953922985948696617232650893956712373430480378754819857324520)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5709649634588562268607797672161985380414725122,102823140355,508976661703661302822214661,80757600544266084901756893431337685036722810919949,85080734143377154207030551772196117520,295012731600610368238525458,277818063068330149456789276096889232405,305894244658814945802492951,3733767402735228284338795322393,241813648884704646470442011,276875892503018377040206877,2069121502376488532259658396730630276258846,189425375231147869802389764286326643748,2900654636356607014,23762162853617411595304,696978714916545807370400921198742957759531,3723878398533908695342758239276,309522645521213707139390510,2535607095586705494855033199664,275160580959274943605189786606227823667,1170677028085536417465327225295806397324351,3367456857047807555323187469382,85080734133502650473727616095751117897,27666474501114692461457323891498065,3369037809536080978,2179001774795568617424693632083,295010370147117773817158740,309518217924320462598315094,2828601454054284375,37340479921228655139930,4125765703511383131,85080409446555291025315261403993480285,3050430545678742395942117088352,2525689064472805861817578396771,16771358326800495731376374384681169402238639210,32470161148255189769324,37783490024808610929774,212694735088851355949498863666473901173,2535607091159018465829089352825,3763492480381300687475947510907,30830500685096632955806379701869693,295010370147117758515813506,4594096082678389891,2756535063925169284,18466323858228413650384898394171765031155408021,137391190420599654037205455089185902875449371663512,295009779797226819542523033,10385831803406527768505412305591459,9220178688644407672103708345320031446973709866446662311096,9318321265368873911149021615724841558600435135439221464259,2387020436816935488611519831237,14571684293200659834423258906030925466863873050334760533302648973446161705535365324014,2139417918750556678543352044794,291385068013400438760283387,199393368086580535796344335724540632318,2047223800130499298846135365848633000631552,11374420037250576941008573260420202792731090188,1388479008453439567994210386855278119034126,2535609509748491449034037271823,2535609509748491449034037271824,37635573774458804378898,169497097578791463902748732990249704732,251480184870609704674925854,37635663831053085711647,20771713134087215055784415351217442,302259497341747723753037091,2476109802223597352983478246692,2900667843649477976,37340551996411657493852,3050424500902124420003460685150,35274444571820121529695,37340191303813672115555,3367345621852282965716307156327,3723878398533818651938318458216,3723869934872273547238477405545,696975387951878086046353748768245974441322,1388520223608808888814313585386729667239295,3477198972749028736,128159419940173977735011713,3367308141019678125708655861122,5174360963117194696409208404110017364249681285,2436534410725430145578361462154,28485213716484782497163,957922257187005445258817212218645993211283073013521811,6204251408000324397814782242410664904905342085463160266190,92450550317770448442128604820011189468747425127901,11419342835955294181759889818527403534814977512,864220971408879,183036322728316610551158212667247689407152091944261661816978838562375083820853899635072507,850147472785492241859744260573502644208815850721517055]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 158819563638190816705028374939435546140679893942812783364685921881978667868807907056150051476252354696152737350622775717035023673345223917066428808485378918171840863858376575490365522501686434734593536036848158994296971458583248519884975302261600693453097144750969687552809807880656393225969463458077149606214521665759610607476280797144311535882342595415756941329566122676095420282110701908156270510712637238424010550335022621440786547455847904817764030563610641209060351365211494574917937124037455838282444635572167993236336355045381436938041598067853815744712184709377990607696022519379083098129226304830661632435665977478672332180761071507350554996823929133495332351081249881754341827061533076052339903130586879843680737536165751045028522809207232668838791307528958938339952747834589510233220517260948025146253137639709746615699246461899623520741088625006794063006940631218023720446983894725241939921487961643671259582192503564990731340279104512155841180482811648192833940708959547989192276099360078261234140080767608287198563548665276935527031812218573303015144720696586977741948279056829791140398128877445174777987891065937684382772746350828381931521282925165994904240628150819615361644742165793869325336235266466481827747403517921881222482720949327495924642875255225685750328303304139046300973176204325375902771289567012524420669263571610316491839809897537389666341569017219684265381570878054754638019696219169219466920441111812914508361988177792743591734434201507571724876200746495128667188142668807188711355206169391974009290864413338266668228354604972371176030723079679191348332853104128826432082823153683011373199892450038560191655655410489087050629947389529116917228410994714309416205201889286435119828627933479130503028500891364714471843539724897045595471785199919572647615362726413346538083892081019723565970053444698176632613594262912296926575928335930329432604924061941924495960336258074966112053399474533793296577592758267633260399328925805101118312338041988989595143560813291937934066229092592872125597669514913183333382968484191079805507826401949634422975026841287124536827047576561605616399816609925742984426451849897243361176235438238324327504939936256988752076023953995783714390163582818814214823252015973412454840365025431261977378215549157422776772447030653851448067330405173903279870971987311128480438239516013318357062451017257916719735232674530123314198947443420370959150145416720202353505101805328337020652375643589027797503961788102399774375484729395507668618708299845761526050415279208718250937140444564138431812725264267208236149447629574182163057949336092731544237484540367131117059327099725804326974502703744984580681783919962089737650383973270658784695645461174342421137911007366293832325203421113042016969973633709296216494200693945424561651744650739566093499634748714071307808321770596753630428392684063274754493908672912988687880732390445543204507304432572177071965979815537685311758740825854601980328020630431504181384787801060712540748285188089139596008288690961010777655910831658584281343973627300787751885292)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [279153051892372743503566364072387157575,3729330174547205704,153468823326927429036201220528070230088317988904522,472846642585163,225993748123297664182642430146966593102,4269801720039972432,1916598574063458242582298936233043015179860,4558164054496517717,23041728506159402222755218484403798,23041728497696921485452814261460567,2476109802223759482598521216600,500954137036009880975372828121846432439946,2773168248785530329362929950412,22717170354137377278219939782106830,1393964741804221002479084519859043618004720,696978715322035523773821349377396588551924,115706863349,3152895787706752759,23041728497696921431400822639992568,302259497341747719458070333,50825227534347791852132012943108698142154275451801094005595979,58441194949686898073420,512428528082767,163513948826715592325604758328233828185,2535609513438380744113234321245,35274372443847674568543,82218789905788782762706350968488053650607573999465,27941464329188157024728837222640585055551111423959105286274860635130044376,1377623212498373719080254356883194757390303,4594223630059446241,28272963881132700189469017886884369679507136475717643159343690496826548194,27747218134252147843044,265991427100954327112654822,308311653612226236653707239,45200429436981564206730030388236283394825722595932688034701292,2079954478262363281442927648749,3723877190198438995841274093550,6008020132810411898334807649047877237786631185338753753087]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 113333690388136275729877672159515629374561913321894762135942654693010617582760290006084245630809356081124875240756419313294595905599420602099732078452943343277786893800319330824961421779896098932316282361241282731913639485805095167700124484509408687259477344398381100334816104465892818772869717563785130723133671385003218039822098691022103755142276305081507989110626500582305063561752990982582436252467433694175523587174457669848786739856974528928598631304435572027492919766937504795041304243582262071321281668872684465298840269574866501640710276373847877202195956301594825566450687359788574202314675679595244719498561177083898649060899467567039373204851657463327489668730347858531945928260113860009198956609597188275604288756799983847536272838454133434909174526184579553042688128446058386041320726695483150110750411204727816451245486847316083140875291719747006615204176105910799094004631116027953815817559171128405564851498335443254686630111303698606451695445509915940399656357017842545342588966711868741598467391242724087273341793066571695847179619425553056837070847305627058032549887610552418832843971718054329656554797101762860714740924041842108724266233235840389278376299179128698405995541229586956797558104198909753641124982434804968140410708527419179521968346571575058306875587333943506697360521122019056587508988162016543324096418710544484301081935500489088321121704645717732962952412856613020744671842311545418845346106923467207046702722615291583628864441991291859587567336618394986146197369513760731977131786558063294479439512852234979145919505462483399926128766336228802401338679721918665829167986702097249861250360980001586263849853997557767541394074387059222529122345168047656898998788138354610441127853772349915849218689209896472938930904318537684345217337802138732908932221636755271983922569530991606161733261091689721429243637629290997550604030485369586693369190520080342570135979967559658522497467520154310762729695244460657005553652891143144437475687282639085697410499695326975736400004495021522968804617677804912294499774645296418397132364437025990742037645502056431708515110083252435591224440915354871365523305132673243872607889371141709842397142198941952255609833019019181042537670533725608189521801271478724310028241138630772764263894433806820010180625786902481676493327492319510991631540476747716144771345905078192764019264500145807601499976419916155832151532205141377049119858145627590162597271895964179689061928301831733914991304395738634842624435445626107301242035555618879615073509268258946728323371695345262910047334887104328776570505363275552295887898479398497539012591913196462211432946992773742976432317440400196377458108086036808331725931331968431264632680881120103400733446973457899119909562203652285035653046755782932871657905045452157100525100085483785655569996192955765306670808493658679288659137761201825767816485419273803934693287112233180)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [261155133526670056931205127,2139353838155034741221621407753,3733781919438559667073520115722,85080409416835059856608916077070032914,29856974738307892383735692444311584,3477168185889267745,1334050452235702405765407402756972270231609,3773392363734387113647961415920,696981374102783347463882910898697907347699,2179007819424666690570567655717,658863765777508899787310347042164147003727,49217995235978084262093908268055034827095959946428589996646849,4110191854149645906175587262914,15421757584352821811272789302481229766676130656538878464237251990808864249017317368298,1897368296674845043860307953998543801930699798704340396012934727083915342069768703]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 257547080576329317158732546442350838654449345211368320932269508275185122023790821945857568831011512549974242819780279229454704269579717289441699700240324039296978665665535591687649863608822163508016648337050822376709791169076383584574266932467001192344938658708858895226234631648477641260077038772957084188448962013887602321370948534862362498571572055553463547577130404601737980861169814641875051116066428622245939967550945112128383263569687702529731868401835151627844604124239593490001333919095357764217729441566627136986877566146866456530974791885205297261568711412433309425675484867664456514132280825613466138251467238349315281802875715703789689674463017806757478996919586833457452442248442371186804534306104698601553126320751629224016097664295643077437821066043950568654910887798954249788214063599768785436885859513095394840871256035190909274350988342358290762488912995636127071406464571681486926988064302774124847544011135099284406958489598042630225468002341324084665310743183649268694212247037823024170117521903607340972948759842673828813254454304630268852839950678872336460681631964993084078595064661610837306804807570883172935160436757251786370357744937311734124149462667994102787162061981733002140112243401494477262933543669317830178262254798467449078433455700434990136845391650817378023322457684257584909019292505580563827353581235613679916862935136284736410777039309263003840407255489159287432763004076620562598779175903414728771843107515265972611050956730959584805404399186168629645958212564385089664372859817295980654528084878164571157023288691236110228353888514063139345940456809491974832035891937384425681046078683124746726712848219468502336861256044503303826488839890665575929387918571139972456339028481597873647947704225562659441302984244929099711352030809329308162133817719946651293626960772988543209087659570807681353660407951961036566979928147326106885145324120042015991750646979065634740726613219505627095566249863227812015967126893641199848814457194967280196907660907580775195626535296313043538819615012412557504595921788565728152552525456211033770929297475664220948733226024594709587595745498506758049305604617073231770000817269077110441250318366326810232521201104905315846444970204732492228142968749021857981773777457951647879493192631133445759087072002698716852554124200009009936750708687180858300089782564839469663898524656286574172145379496549368564069988364951385709847537584264926478266435618061753904500002463648322971699024940820837075838021866720325775199791629935075707313023066654345485340137310207140567132851460044449078972926239080813922546539295814182626101573230052012282428733738873953004862942687931480035937735773028249154912697753205696773693058419759723461220877576487412083791159595372626981846874935757562894439559582001485725063520666379875986365571718455293)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [658573108305156260400792087026549086087634270669152869,3050428136091370625695794995814,1140472581814790483009385267002746874008118629785838192,5395030903235840085204618004917285911649257956047773672052,502932032605588156948685429,85080409446555289696609179166680162934,2864621454982062711,237277583079410889398664550437978120859,696981374102832885625458337764288428253852,696981374021653717518251031100181190550176,2535609509748563508813944890017,126951659389628234818737558537022481058,4594166460014338723,85080734133502651802055275002784916133,5709649635920062280552764076766525960737661610,6008056059079355597002567899515485472047994847008988996391,14875226307609604745114690283408467189805924940932555363675620010477315550315840414521,120903798879048162997314365,10151633632257964753967335595082892006427267026009473557317,151279871043618473493724145106590477321612292137804,85080409327713050205361769213288129359,4594166460014338896,2535609513438380735317409571668,265995560126508718927520718,20690563683795981453724519863493609,169497097697633707674127224990917895149,1328619227943772035129683944087328678749171,295012731618618159744033788,169497097677826666158333713691425317885,1393966072005812076959637661287840699786239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 119790449811012595879091707951859498013430199093248270156828869166173430974348793813037061514033934517342461387541119313604423607515772732537848416265257902092746770584400442478021163742513932225167621095297900214982309894429857294085064428343777312573933144645494185610930678945721023041626286185745849457643784442175431909702049659699910558197661409234902152604118323045499410848853871678520764338554614645523687820699592064802521291096705660002580416264676805001393828814295749452147647024131612092184351905006196376212952325435438807532477473143104711477106774087381435609363399605125473736480594344608329781763843513134023656394202161385797713683600318335768222143693201878988557836480357770721233479989631896344204058249257913366871619717046416075452281561687966862601306165938073990609804163364524128923244750149595731149676353646969559492421734112191943562467632909605526429835176968818117570219980051188093976969218042122440469510048758364974831330143327394807113889849544909021724788518698886647148975053455805432515811995940756115978859637801103813035823891281080311154347459880772881298740841877332135317263026586535094104199709170527670414943991323010051135626841210857150505319458559068065167561256246622925228945778451839418337490479671472619092373471876728683356678497542232946693889370716500434894628549584657143833468572103897582887028507283596970745045611550605430180199426214661953728258950906336637460493654780448137061489094746993582496963399018597070360004670423550294125605786396020632372395872134499899810003610383086850091345124195841946468049048126418400968540165327558559177527162097904387859162836040896877607462865643647581556685627147402241675307419920707441524820778646366267908777433430886057691399867595990214921961016897125494694346273681361664505927218249434537353224440777945450801402796903602626547860062021405916004598032202128778106977517630391164790581763767210791743921039592457685639709330137065843232650016614052521926380162232713098501143606187737596893949634698685464944366380621200968499587942428544985243217095708386550881522826043965451400478918243578772837898843380009612170365492888837661283948025321300881082665274241071493076504403972772641508058101238096993597017157314705840105835706271696545418568181405685990242644681162509596024113637892343956858596213986012279167765390747950131816682489178546089317471911696999538012439782940543657563794948571266137908894199845442196990436339650867448544119419709461721934556507894238494667647115043004384101933816962145335866510030113599160062597425906749126625425372654206630832795226495173689024519616888035185460238538800446611772424480893681284823852455054744038935898828220183876656689923438356807899360005341353248674082549227166801604058191993703831668194584179918178325977019134372434767764489483326307360781133369888591666823451917172516)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3525801946881099906468214350851,51227354376243621118792234153244514509623707019537974311396529,19473341764272217500552294321595576,2864625854103823545,305891440393341992135468227,3437809557915138204086505494639142366185969782446550261411008775071195,35274444560822589335005,309522645683343297748870634,15543241093600097225668738014901647573309978791807041608385691634839889063219749332479]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 571342529629615922146489574076396969593767333116043714976911241833310059254818888630576287498472196540143383135129924972421594777330678494825273198396912601165747752728766539520970217748075658067213724259841702696753655463127759232347586743823814026659407755354022597609357574116145446458547112501820424103953413146978401326203498631879166894330963712757111477435973395593770196092618396165500544186673953119272477091113852352466988274735505513595900231378907769278882932272120245131667106316364594826197662797258132493251737176352397501430218590716874839657983436355328583712041984964537684994818486014523114461005785271501502046602369291395968987713350501753431477410309233700904397213982171620497853841759595203975043372108870679335075095755981281037228772851758695489831873226452472454405581095590960059718816469001913736378278855914870779898876910274466568382151881683935092064209468600658782579163582722653191228070744205465247747470524631863211396508275345338822851595005559174967134493822983840129350363361840101826167159778489806028794041562336630692931025933178953492214224327194553969312727601226440041100397800288053741022577988077129535242164628947398437370647292724921599376362071296887133640846727169400036674927689498545068366567110701711898716618768937523147257941769358174425397014203062425238615014225841515714958790022239969474273048090446087397052669099831369227074259469268330191753570462056853989464766854870389516727598410316863239604647669673601647316407939093784300277843399700608786867356587544390779969747676858938513130645007468069849899022337611040470149600510316734532343677548279278334904878040142201157737244587691327983049139417476800995007832164188670260885187685727708925446488540841533465850171681837080003451872023356236548390839274293107130037478836544586485997135292096111057786284522846651667007061370713295717687893854334147837052005979262545844300678187391105444542089264463671700655608510864552624108206583182970234577023068129002154934671823985208233027490179606187087849082588206012575198433368783827589492900771627842312490833571039583687548221133170664639477898549386609716982888397869759711817066889509969050402627015160387060273668942737908215670944140369238783486422687267005567352386109867404548475892190394976442680606554665106972089618994200287245262174283760261699947128974020407481094907124280384269103522161087922587124914483884983741517534501877702731491388802104678992914062701803128110699786205222514836251254323114699032705736987119494257696856388703985872971720609105375880590231372420085542673597932500410458466356786744859760309813129754718248689266149034240488821458577234403015298890609444610301552926038192526008434276650566587895429885041513060613866789215875768677308343883583762473332337961775409071796662127440008053940)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3603145814046975498,3179141250915274771736566310411,3260969004756772365,295005056854177621121869333,37635663806857926157874,37635807867068273141299,20771713134083672740419935598290593,6253339157256301406102567645659722311881744940748993865435,36011359356102146696932,2228553225847157128276899800805,1897368296564417099015024824455505489258374097167043276731836756879711729392690944,261158970827684766871889667,2228553225847193157073919125253,308309292032635029942904582,5517630535910651772382718169798828264805483869811661252376,15543241085455704875137665380168800767816282488908427424301634940848816985327616010055,261154690570570116933527369,252570844993723508733944868938359678796,3367452008653097039534465263437,15543018744741609674927407212812648760306615492184881919620570792847094661360308594541,2864625854102316910,4594166460014339951,15543241068267485345186736448781016105671739683511736433434112041039567592452159317882,20771713135295107641551540827727742,16771837385879624552580341709830894660703004543,1529994602086104729265390968916284338382725,5608090207160797723924309772154182126727634849084005312544020349528012,85080409327709419738482046385229801421,401548312415811247080607973175390699060525737710583630902392399824,15543241068266821496742504863495395995992923141968165036374572959366493275658909788157,1393958758980017196874310999929143704135679]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 43666293189283954948028345308409991111689078210057532155937035509934781210569817803413955298836546553631819930101905787244785622226277161128308856006536355766164228409614399121414632553945865016548685503142166865953415241797073442341579262958987617440778267534172310229901516490419906846056254416033254331423953185788378021998075964882319651402037177807909826089706388519317147603145288410325234109188975639528258307414573817708873091062430299786061019064310018342296272313486765031004253308856414417521031525858086287636769477249561660374035992817983890646677955155409485345557767996377600170870006805868383146662837016898272788651413792104995505638309917257784679753593126636143047004336994759067252688170878175923840956100826856963309691032202067121940695766144081189883190145615920630712116479551342669556151647628219534185752911053011516723642857437877455048491040476088865374553963447119221599756526915213731500951467454676414583747442157726738624743099200496887933611287636202345696431969177952779225422440391220600495314380998855761734489307949501047443022125038478496197423611992857223153099265244262828309451659887589929933637292137151414844705028173382261879721699150834434066776590101603486080342065821738639116412336565502416190809302488739026310633734705395549485188654406461502378315479194405171856130790405342588726234759302667585743509857497870010830218159882329997678117847624949952372858227680158942445825144558912857313664699169860873306209093965238519589735515319985077703674448680777984011137425030780632200254501612068816215064980704541537591296767946797510933228180488831196383954939492583784858192089921811404729876020276108004180597387078521921724484581152234650766499408166340436394662671646481270540163372958572275283414096564512153636829507226071461057074068683451747242556096811928527435560950888920738300216284643771660656404494547441169168257105101053588564008262014805844753903535563397909175575398032906854504746824320198168170628246704334581838822733366852268244947373208189902591267739226526672643782112124636724721622070593924773497373855974062880338442559678410308240190216408058901759826565807875959497921322843808388778869677624583846709170956193237863593976518981195500065481654679491192135300935552684606969200608801596886827300472830505704592541385170418947423352677997369951094021097528113833278732176233619210407392671990149455913560270934277378855775683434396162251625014485142127225279911734433555399589793764913506547463532846870828289761266091846928133504309215035630326070545005223155303041147493914927268432499248647966154020131535888601213274730731803229771665864551139630090448750575366929450754177535163930625704394751457365272211591307070311417923558085284882232292716419625931858533659620212397640954782121053599546593053700615357917664452582358695838271669639585866824849260)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [1897368296564417099020448951253201855557697777789879783945714368737738444691875896,275160580959274943604685319674408872019,3451292826074526781696164640921827043244928692496925019128456145938651,4053593748449208572,308313129117545159704914173,20771713129248412454085742837115139,15482480807717672524053730647633880435938878595296830498383194767268119621128232773962,2525686645587860659281306331469,2525686645587860679074663115086,28272990831202523518326462659184079008972170169614479178060457949857458649,1393966071437825365387176421834016080832996,35569538438201992587750,37635880019229707381224,5709671415985387214280922161650049456648628713,295011697790203145453447660,3763492480381300689676313405933,20771713134085296324112199046670833,231612340633076749693490631308203414121140861372163461090238048748435406989814,4594197233455868407,20771713134087657903736380098128377,1897368296564417099015827729432464574208948480979813725870957958093729836034042367]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 22332126040677843714673377393214434001222290318270001801258220801002142829571580613584690742665556650409987694074354623087869075247205928955289160720650583210943244923721614181435121831201070277075562972966454905651984620600461578631253595780615614322310797111409656216384203404113526861764315346133953191814777219341542220406380496127713937977530562671988246889798482607193133883099121930489622687260576197094446134227278080101845729790619929220738671345484284191127906192831279261373207201086434201128162064072292437117149622185196425936170580680101271618868545995506786696286184113821922885836093967631378638978952929484109612247069265121215811099590776203395952081769247533497220102857753839499216213174083273718433098878420304588983135922170993224433076251503695743114482062660018156505089598529378815953968591884142928351570555092330029343741082259692412055801108701096306903897546350999558225680235590997942372221208585979222579786569096295376282132313630536969181104853768434052780417094940500467551486420211591601544396563010905586825526195799057063500779583173226102664498946467104094685750480998601944106559066827615137196322354328431292809315507041769630866872036981864985471471282322433956824289941519994449186847110550701226076426417730643887078290357936927718146173498477105141656356071417356312887148557716187527679358248310893068796328005331871049674164011532572412240721764089789168486759957972754843876288053199980889671953516099370739410712042912947450753092784473111134797164053039245371534054794464037834993594302163153315289494304482996715426903867413909157976167259194990152364216345426326376747304162265543543612162112316597629086487912536242586810891850672973375305869130361508815948673014207666409843812533452732778954384994883272389893074709665146956365189940164918082831070394245445833899294276860740973045525110806243813650418423342833879204384959165330254009985169777846479447344435864334216227542115526109507195510939440821831610878939377174979085814413180208798174084743408511060792737804399994864851605622251561968523285584041027237408857429009161521248238618710142710352846857376538667984285956074681798302464615141775863211337070001617874470884423851537028502828476630587137028670535937308173989922648143904889676662222265488975658741774574192033587175484623017552906953823741836181384688227117030399458339730150459190840536265018699525612477898566120794304492691629245976877457179916359099271252399200297124371713403905918274523823145815135978281759314994193273991663896833762585835313060547121888912321974271055555661047808122598700958699054261019735272434100093310625232289340689624526281626574074760750514750230001182641954489547097427325275090665987728507609455951704247627888760119551988738790172018273663549465902510213091989810995720078396589133939344060460475659258680196900)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3763624253738522689202814822918,58441194852920746945031,162181069709958823165982806009686141448,2416724947079145512409830959634,295011108016880720856885785,2476175089826243235139169102362,295010370147117771401079323,2535609512847940792173610347038,250569863037253999955964889059222497823,3773381483992360453135567301160,308311358410288846150576687,3405132584229153337,9220223585974483453653818907815788383893974967462584396398,3333061792829811311,421300393807925632531269754746871164742671801765267061409669327537,37635699906023689300687,3451292822257828175384891808755722965124645671641945697157765453196105,1393966071762264641311226637231107669404511,225978171401102459143261777304692009826,4594166460014340963,2535609512700132568808746330986,3169321156518168462776132447189,45941474977060250397341119545749227801753976413516526677788164085078174719]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 98463753504015091796260535798541114971157834771534280306880191751275275316838894609599712484375197269603773345606974740971527467687639156683921946584029346302175443307985769141518990753775076473252105242505085746260002896238405017888644496865706292074502010780290432392356026267576958752997993115374380877383923372885023683584307859359239272815524155071942556880259908271463760483276637300083492305207568037665942401647412058340583383647917085155980807159464528869995981452984535169550057858513082060344813373309835635610561355605449889658070821840729103649367627712637281367504908284191320029054087305247544860510360784252428193334940658067241182158861433039315337959409307976102842612382734866355330581808289701816411719916768332777541940257129426474818216941783249216199270459795937925810240973806989984869813887520681173720928969734694370393419838257840516791382172816996227887530982748857467763946966369783267676785491157963550416031738322003477910007067848089876563761664314984039979068089596566947703089627058727850478455244090824903840179933734592075707447387932203827326801937195323605186567059099100549327886759927621150346085242111260111099352781327187880982496579380137571244295433732068352072448995626127643269283322996709110121732353401206123099520144633831627019539478499465215672821866621555081770327118759095233398977280376677021355254357079722638534751395637195190674969562916959753302908573181073135286044959111439523673152695913628740179218389938451200216516623963092930469481494378333603578527279482240541687686541471583790754412435157419574946040401111131679877418992709257469839668676766676242991822333609348124151114580708943599772497667480976758681932292058199939072603204087172544748733660333729581723420999283242983778200144580570726882109587111845156832819441837634753958789305653174647083635997476696183690557638172726401993965379471634928195322268370391088908183209081021478438763104424354250248577093624692957099813603017551389335579387547741509248738253869690442923627447527040686101636687735334588036154431705626820531335586874310762289574506726780387254303192643126988248968256033035443612784952388021653571642534992880229764661514732869368507988542994350060238669917836316295994587920787394287737583388112847736063266574110559430575247441814448849693123686506849263981007328474252883756907889127398894671135871758456525007716992481338265900562336150604503475358966379628158438072096524184425209854222990689688814534950931754824645030430620032523406593344355886250849867643737700685179222001510277527671731446517831112603742228409389042413538227572101668483840142469601768763950074548006956452291782661922532174898669388930969576308385747236568249444385972657651915637695683629995670788353495019592836933844672257208489118722153759240541588227312933249366119380332705821449311090794562837)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [9024291647878874309072431758539341037675227607172770180190,3711386148812598367,28883300214535773545686455465159839,1137490388571315917745805659114979001291262270352567458,275160580959274942571667651546674277540,51428270671633305778525828520054890871151755342924745843813546,4594166460014341291,25134946398296895891724237354526144026540156850194791206859285771146242992267174489267,294999742732520198994537655,5517630546505467967664895902063934281777631148530984955065,2786624400043946248936208729233732600454667776600176969664112670928942051998444731,217135016518841074703301620571057919109006452960264391701061938437192148987090,28383014327474626359926215703578740728406399210944256283097634273342139616,28162333710361148906826156654568907007986246881915883660149832478173048130,696981374021653712680776631060793294466371,82219102023700651114921542552096072805009541967176,92085487140663859908561476111717763484257663003983,295012141214655439283826017,295012731618481803121306981,16949894967450083475840103564243658275897093490,2416677796463207175065404616052,252568654493521373645191966818897374589,26713858069393739001216,272041074794409155326160258,41967579004537288991093751526395426985440304273482931533748756523844906382,696981374021653712680776631060791145672080,26947545461966873725207420620208705528833993417822015532101554396670766502,173989850895804958432136949862437077082343785570851565340729677243614326481051799931369283714451422268876215878709546609363004927]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 4353682485868123109591256243957397841836631685635987889772107935830438039636266112624377290232425945645568196144353715451097118441696947956669977445668378736694357735147515784115372299611517981574886412054529295383761130125769078489450150214806326409651968496332219406287985934880337457777365689616220550111352735889167367202622490066666780756229711192507725767584859946002188708610077281031600679171396345531151475259037366000105792592305313821871892873156371935901371815427428469909185410235248506435129377401345925060896779589772630982249528637301524478710943442374408185764159984545165745207126815274701807512178451290659293515005477317121894313950207490777942480008202662664051199810418355935289255473474238811341098294935017925559737262336745121443775698521827898905688704284680488579234446442454174448460370845867566623462255112379644270658774498544735921229622179685102096984475881524292536747597655241773707428877781721880454242868658842429001990764065764479337676847385111927727705771929619288475760913783098505512348882729531685199389388757757677724697760369303314115605301243459755386801771543862715107792387250930110828581453576253158748633429767317785543512691416374753784304925800732654293090553975662501265063301736638620948218243424548442083667160741452296026747056217948742111107591879921212756232653172257772883024505445038987151151429819714453216069096246886251950651346473884065716780033619636833388389885050421122158867224788862086212213797300924867571757496896026636936990284302574431848434388558029337714972504487689515378765328221226867023813920530758644408884760265098914685125103689078120069698198075415748364450602251177554363757479154811764008847426777123034583131498017458770990365618110195137402919660728587796001297879705648776252689545664423876408616412877866760464852574901220447407475847953249815835478829072396258656026843647662319778206695061538608154829379366231063514047946540087203802342306134417040106933011535760060804005926084379348436901192849772426035638058229666529298545579157425950674391017507199937833227506364802598889620807270441513882304111543111549602570465039075040589276374928906594611363693332132158365482806477771399304890777142501221391556235446449095323392628055361603960026351938686892194594164263604481267862456399617485782635213897893831011050597317192159984648045082968491416651922905099294359498806843435021905723366936508738423441790153859214349389903595823232928588614778841668486334010721772740838773925695506897638192633247699288897498696705997001426244456716037189694098507385627859254467912913700025049269112714487536269914609754876181040457108484248636050314560011377039970542825090791061833897450045123195627493266731877014823656506490436044640134299712892784649469226022125760534155761462590188647283007899081754892597011738009424266919198271390636879140)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [1239249994932720803746507193856525703910140692605349435,327693661154943,2179001774795802811204803112578,2254113484646190218856530814700524784463494,3437784876753069934907626275553812152765087618651515345061793564340104,2047282292328552606456526789704356078858128,152006206793912006289231765706030704359278681993107,1694929325205031355774613277988947465726139189949511690763070236056406621978092396505686028190,308309292032646025866489760,189004443931923924205429270251868212964424027708103582021858372041402070091616588858011571,33797804233626825142196,16950417572040057576789806998971249504626454466,252571899154132694743625041960933306318,3621195402294603727,33797804233620110847952,1239249992925435925917335544497802065358987324662362081,80757600544274061323891967377606375058472657891312,1039003740582463581692339789439378961847207362905168486008664399424413128913224995895167299580,29665121005586199818239]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1292994207216095970118444640236991159214143321856227412291235290988449949224121961667582167199557466112098895100821908701758841922435580700331341356704938957707257043540783882111351556517673385861450839390612955261448688515875362875368309446148384322387547572052029620748649963126053138828662120236878062224508373841716247137879378966277214784894352729936903386105195921774611705102198583700597552919283064455783120660728947543765054241058519338327074401694876485320449562455192042767609433279254202499288651878155973633480546966834395213077699346041287428253775555314455191915512222205846816436840075535143741483061662261501870776376556413224864229027866705119647855105273495494403305800505205297418395697150627653847234676756099230278676650462744236840020033187372715561653403136089003152235365805902986585772298817647579919596216564965910028327819969220010155189739928836582636450725078271792424362098030830800951716538714928096584293854616761177268128883458191588980742119469799148510482071873820430064648704039976146920931246481770319217350877430117536047558006723447392914673089108000588671434442560919947637910410579818878381085430665476681093127211495155551031468147122598929036174031559465354499183496874173259246874895977531938440747099546792856185809770212384883974999742608161338871904342876168309398499199383212442367691582680950660007193815055400976675607400760155153738332464610378398905313586837688085255794586387269259038696002167496418731104868439121570542102104588379483368620620177552722858269649707987635800786868096506494717066384702741248575332976511232036908410167524783789417610951755809934491740735389627278126776807296640129430695905929258326663390260421723042634537495582345220233854977536247485057983061458123980918753444527077304272619993782609479172927119267850024961339729894221019075879204528830408867484017190184524653783042903916097046802437019984509185411013733833093549311416045523153229344977315247864360626171839009545952205147853872570097383452033535692839601989980953593987245770404009867504971585060120582209657080867638097185351857943936381034043661102958640680938693762848854086499603731493967122062711960514251380668133761207344825578952912468759574949452775969865873971444999362298068366618097326629286811430380332404416449838824696480113369203827802301729166646465118542408667667575867527565453002786787579884173605532724665227196177650725424103283935419484117467171162625378993549495348149539829613729171549612764173792037128846532145802882025659817929880164142894685745835343045722100813594661767215790738032253526915511831629159989439157256619182066102900154016666209859352316476400762704689872780950780686896091178407543781914194810379214594454245361220556648513688498453794434861182959376447111921387247473672736)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28162333710361149029434779389899776748171785567532493236101926791252422837,203565078921635350452963444200694701086747168209549910942149207084809221976260,327668424519879,2684411477176922313,261151591571659518334742785,265991279761195515935076656,265991279527001735822717233,17850105204286952136353837123186995,16949764251165813772858667514796628730787541302,169494825770623465445363693231379788093,169495880515330683609313323183099523395,28162333710361148906775273013563594295974400464759699594117690019603952059,25135168729964733796830446712080252286682392063234786868481986682113626878643861074375,3459030610936639944,169495880545077516459326008310153359820,29856974738309073029393002677154254,376352452179728595076172367685393025964265900159627014572929159464990932087268,2416724943979461872136325050853,38633507658322932633430497484153420355632804651820954208898404257615456833250376749370258620277668414786690494975]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 16572883649086023328437261448384679485680773837420423010695748758184785749540332928718833721203795210565323082354449124097833348301563979981892809921611002281010733079400992805736685385203064718310460356356971024754912390897889382002278195832243552273944811943232329168923489690401255917745486325842373839356036357180129069030649457014508777793183714430719750942280843059149871131050373498421311319962319484555097125891455419460172067298657840966966664094717503943269137039939798489872109988371270575250637047191460861775038751139359107494916088980053628746666324528964940504929890901229950424720975972182056550624371862909699191409732781871735011406889884736884918051117541602939192865648703725001201131266261228631404868581132497117210696963305733444649530206221542912775975534762710223290236098857677513066180859255422777801201967570541338877161597016083199242671509072699776536447593206695561179422733907792810140060276498878982866174333868943013917653786090938601210615521969161976392858934417824212152890143089155555655408526521489921997276482648393810674367814648289304090761470979483121305282963503579354701671140506693509107296008724531383332289995789124690596729230925382747284954063089055698299244234444576171715321941182868293574872242985841643038785732277991919158124384244340523980982877290794667001226335821412940199244495841222076461319583865089783495499761174377381391088724808781135674393761820795644539063287185867700360159544291690583921515732467031779850820502336358534749860920450489865425342482321436835918410745459396816360846819288902831109030194011819244423326448756906995751584111046494297747812682168230167641705091216765139578024644120849023048295176763809361006422814418817531670869530635177411848701641237907519135245662166127877382463660537950550641545167227505875570498913067048785360437399953046956299488406727736128115649716279911763907518308827648255627472277492521526825155455604649005453534746490476378487173752605260408771481040079523911282896029775376824168484575213654065090476324890182386885803713409414243394440639531052206137020902155099219016035606171853543022122816965973159360030011410995036079949989533445593239321030659665962273452201509199220318769385900298894543222965377169508489332233047783860137284878551052762812233986166885451879456717685651613423269782279126136135389981267329561272929212187007951304367811510881670764973264719940748477893038093542117119316126259179774405299067017113915074327990560895533098914593203382589184684817269524544085849112377999763034075130915766402485801893141940004492367691756433056658102067538306686140347321722857851771905904968222279589144746418804891678490731116376851950347273756453748534131355025799771208674228784847155390310448622138886968194226344732659942369)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [280501931785687406357164598,295010369138117904313529022,152214131589349191340581872536205800129,538787542872771,419651474213021232288528598090064960054299342963473781652294087503,69726560971024944197241461406066657000479989422078842933174830517596224945109083674559096479904052075,419651474041354784542977292563615354837743877038954385470132466658,3437763481979654359717273340157193380896813594042531769759097134658537,9318336232972651068844007160698746324367480808822454236148,2525685437252084528058115994620,20690543876752105810274801710052350,299849025210910239412761599]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 39021850413529364450886862513643037991173048896244990562415999647074934991412725623221540533999797211678689993304415492710156816775308325509070767346995240284976683397215504288949352168333154297463319789293959418442906151345565975607414084060635843563591486946089309457183333225938763959493067616042342449441394925637258054304354454447678517522685237652229754783929064127498241684206855032256801571121967532010261601779057406809603800887207416488093706616429306109940605466712388706279072927647104250256852022336700190518978440340179224018031923162533552191482190278984837528063626348842556712185550844372881216823470707165168250808597352075857352844265628530981020217055425047577289820724231826210248565039149573180081765829803094460475984282817700228910438446132200839211052048744023192702344290371483664819786289572507358203457035394250127557516658132286320035334273264470971781679982115942483653438423772438317145284437927416378614600301248332688600010416582653999962900770738934234213420013390621280520063177966353653752096092415996971299315960342497992457437250818728583744594337155528727792705141496234893216917221205977504089626241564678278135374468301606422367667752344857222995926215290479189108876483384126788844933279905597558989940601576492922912822021497983950386585840515922343805501228852345806743269592826234862415512135093758351279322163328944573993015388002089205317543943569897909946582734014187854716167643971647177281571521709136336896663031446145982999170564521487319172776440089319068401137494926384405396760901336894685640355658987715396944230352813977470966654623655848421891118443674870197079375830596778271377938702906742819602325448624372086525305561308354505824651076484029311007702341055595695893549929144843521279840859540787341466452136584955879324041170933289780789272725979580356354322852881119168332726166658441077055334940284138256987318039929363696854211977203848546841967498797612152738933825056361172723326764483542784199375223166262614309350178057812313427129081581377988172224301560958824045529209846718430096496271017729343336925484762385290903695630822458669260957337751711029788523976014605503592276732901337010552456524468851618866344593887641258755123341982215359894593468829895322223725449262451366553232293377204934604096869192076583585337820367406750352176733070462048693797889148861520664164452790717110767157347079976994230199388089418135246099134854371920915308028479065671057354675916211506113684711723776707718130380000400421050052530622905127969811354347669883638057645682498204012438986380665073349398324329685444845586255711905032765602921659565189804272428967803841156536527922736659963419395751717909062459878254396608112913408698723932492338774455237273342506361233793319060528445556951649874014797936697522808962814)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3050424501049752422387882276066,299847991454552811915326691,265987294813891301225673956,2069037098021378679838680594260784024794508,18466018935978713276849992267578224481392440727,419651474041354784542620480640438864867479305546592011686036780490,85080734133488141592878647091749598668,1904778989613037686231041928107128836999656221776716025472288337808185614508635647]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1336487339704927854541678586400083300666354538943666513588741351819555162152108808557885180634051555278547414607537716739623703025160500934856196001319573544330823189133603727553576998403478416943869261245222766551739205679508742740259274400144127696432520612496621429708252210278842205021716027519478264092362025655622567758527583776548380218821819615353860912008407462740870402186610512681059846964336393840665333914389460742014282464528134860541504381907436166348278792715974771513492263607467171225997499833059655615991823192882317528020515336403832561484911617622237047948708017102647347051132867576935025954175829677448462198647282653553488385690412756454039753086774420132845360436769085852808188824155112240637343970898303719791422566942532944839700102010611084528071463217171863880619663120471871046897078307934201430057841095803947672433523350247773436708240186621298212662692827542655170924474103794408869524684018286896748391035419796804911338587072023082193051085620540834317421353324391947139784024395339414780171852568031698189448716834118275486337463240997924374187656641559753271861889189206826660091247805612808054959806050850001256707597388211780387229106645831452252430071193477458301432556568571178293176802924022034014393398271091926730538633543908454682171043815676280125972856077248655431834527462414027617042984592575348915365260710630359442658165933090493571370157856367386116273152041817993150689252932332128088262980008843463076759063767019570799206519278994381867004837801726895732266285400302139777987965715286300547781375709337303686496831258002922148020925347671516520545601508198921285903187187157874240308996288798173553715211157062610621608564852160543933634913521164389797787987774884676584328867435305630233188137153786476259173486095060797504277083775820450592909762731696982946013825694226543060326397853852841554566439711795164686982313727624601577317651465250933346933768913136112052515800863118112168319328599487390007930885291545528480338865374986156244204500923858786383635752365337040610964697140561056969648897523125579666085009440110619308104578465931608230166293549225854812981917869688283644569121064524331809432530912920720324532986356732735645423979582181030071136240141142761815139022512480125453622479924369157099508988192448767103376289588800061007140936240558087594106255690455904444589089520110370840644796974651248922227149223085432645983911873460616855679345076440599985290625451293469594951245745055377486650477816212826637098452529160641546571512689133173969515495663555323591529877566388801383153817512741772533029169389889638729746552268198179830507375187577063681577251437695580096184473396269886608375838339313781359290899260013103599302518008902700109313941494137357054095349091926591343847117832560)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [297428516934256610372695555,51226986577313816472313609788120860661738535671660662799611602,754366503934771983299778256052975545143540426641159925,230704402030263905041933484008296121742886149591835901901705077887052208551776,370283123323030429238894870460892477483938750636877184134054328195,376352452179728595075951568575349654471031130897772619625871643239728105535409,2047343430893508856515712272018072604030900,34831632655246777530294,3405101791461586872,13738544065498457930364320006780606677332408253,25962752079892577376412467714373569,18466193160548954174859596292389381954543204299,85080734133499020891787108883482064846,3723965442225992714942181816273,332092512810962,433248119994323,419648862644433228820462120359886502754397546588573151275321014232,51226667803275536434315243731857643902590204869364200673261530,5517648507997847033642522411468129570564293073132275939315,5122896728164016934417641330441136847818672134564454548095139923376124,7877397493552057259756966897793083724732723499927719641574718696179677370062745612745615696082943]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7692882690305048741168596900515886372520765099450294913683763155197274324548295493712416507497599917813279895058985958521205142755206307950068038890144172038652873504562666720910835314753253753083698003120920851778952488076075111535792457431472054556307174515442248620814477476994769462427069465971108205472664343380857249198477384578452895586529707156020361546176135383546611335696299834431704651062237844821435021149722839046937009067103343104306874781364615206222468516718283676436023145204458228597082924917846158773744875911447386211636172693883268330552545479270580052733193210410642009537932522859458664048119111963093804202890717490727725679753011938552514165797930839327619253903882827810058340319068306443951352765279576012766380818271669710561970646987033106183338413353668297805434831910192170432590132070086336900991114256200802873103500696683950470017678766003955406711644757098609319663152340307102525173706639916050816118004183042398662399214408980074535677218347833272777863029246454556692905392228845780018300638019824882756641186797050812528790260159154386997876648839245328869859778883188528884434603266997030713577033969585843489425814174141437857491066969401003607062005809768710043539416542832477045923226793497856900158002433113445629687715671763251493980682360526892909352982678719211352297567297765860848749697305975636085969531765574914967338373746915979247332154256345302342221381266581347684627102564413569381558410032137246462975013180469645560033018114182864110341007724337556031084714378305006603304519509292974128893217896814264501469261728238495136499369781961186348496355218863510781480061521344543264639153881943619698687073626149624666537520125795266411413958840488265120643742556895944304798257441759526126708900087427119490853655011638470995228455496453743229447089050499020745473678821969086518659743812362475704163528769341905205877731054546669296574745714983442236982085213808656810471253542412136641041079486149334670122199154162766896710022220888836135782576073908159220222456897896509709543784352595936454751676446798148571536942877724243260381895557609071897105599326951048080088802208303239441890165306157709461717288627543270500273420377083997609440122098730842906204065685086642667601992805309597046395619294846182066960349888506335244772359221648772167624536825679423603480879369351851300936700662836613238808552062082979114647373057919927776480503401912015350536807311830725115071537403659245371186145758127329003031436766188695287256935738182499591665310628111748352933540463903635244269217680668152160718727285455267066402345457260957168215478277900369890401798090891375707389390116379105674656016120454562539739195228787501183821809228360976484362130356541479656320675731178876018223046472026306641051342615018936653608)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51226667803275539601162625369533480710413604852646499370285227,419648862546281666049699748892066059889445101044833234290848446790,37192869922289237244232,5608088555629879358947654452615657102937642454785007140430992201890216,272040188702045547884984745,10385792154261403776670171677899179,1252388665944710725471565893497861246728624,3464723428646804960589227590159850191574239239435882647347133331683768,842214296833089735576268032627760657388616501179026085511300856188981564093204482945237819833120354089412,21238945028722306122547345718417758454143883996876406650124079216287049846875747741393959089070450537428676702774077780277740,13818184778957642261163323920134154048518799957720444607541615194818320726398378182838951505705469,401550522347979896060556288679842217329164083877136065675875203583]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 20248520071884436406618376395517128905589422243207128461462646449746330158472772093182458236387617211553520882519572049906045485487171442687456399200223594679385654615315784569207173606091732424500108276362580519133260063804458847775946021711904349050437992914573286925675278698220519217009744646722589791532722256437683172880709279462104761002988209611944087864484843879044000316983210691030780407877770081288204874081416646015090043387955700125409049699293270522612876685850233614544954152644934842387627708683337621393762156643923965394469115713503763082940536498998380412383509061631410035371988670523589334334633548734737149479541673761217112478480974136193766132023116559063622927699090682502663268114264490334392190713477803256232957847518677600321336033614611927041873388410313524119599690850995345230246081040148981552304089766540737775077905758798352496944672308062584807194151672313321697465723429542279949101279768118313560534869869728497826541892101908186549315720457963826414317989506482670956092609774328448243916301161135553036535275286727028599238681764026605700771317315166934836967257556000816172540037294726645565299015503317021197751274023895430434233716124081161443772167471574698134868961982827767035032303890325444597966596040412429459749160826344620868302311683677707893198480231501783562985091377060458009660894613013601309140647742895840865226286293158120999979739220985624425016245664847611243909651413419953201389778123648311352322457319442357262739006052182838308220205347635735159826234318250158676014294991065025083834695643930415808972192802705833613530605789591612866606645456080455031071507062625690641476829050347596659445896031677487041915761251596610793101193639223108201690640413934634779296343025877341954235645381611988666632152251447657787939871955392333075341590976393080176023582979932846381367194087359145371452074199386299374471162726741996270908899202113975809842393141015774754006131420726627280431171169637563374971809956742895664435405142646669512161102409134128882411955699451790126656910872532943017159374297668492321125733067787713364390108317978370476109270570127655018780657347925670559443828223040020808325248523361627165665717956398453871548533711321129489389301224241463216649253547578158372758098501710289505207253165912308596199944385339296276465086400305897262917891198024722030994683501179643290989052587061906057994122278742728748379338059071521020317943152127998222936594723875228462331897615146809937783970635055089873167172623079492842397346446231630198766176931161720355889240344775758919443262869678712381217786515104269701570531551298830696839115552742792032632161553469649137689773846311619889423958934243123600913725813863226499986743204311504050823815322506282647496754926237932)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [6253255345616961183041565137687590441259541875375114173106,295011698258590702987819699,4594096082678397622,2416724952245188607386301283010,6253255345617897814339903423859534941426993106558365350607,33208084960996975360721,35569466310229545761490,19797870205722820133627166364711636,464029343234773,464016995138262,295009779490740135141325529,295010370146974804017298139,481642735680220,4017487970317318878,4017421996933462753,2720464469087763172,3549128999011891942,3693384937729833703,3549129003306859241,30108635386924524419820,3549129003307252462,3693384928871463664,327677014588146,5296702723109156774278824199981001143189692074248680651509,538787543923447,464029343169272,295010370038993982719671033,295010370147111172987042554,261158675986180504375540475,538793986898685,3549056431244458752,4269685152475921155,4269929250501573381,4269685155698981640,4197601170159844107,19797929617176841428231210399316750,253900693057180352771144463,3404994012745972498,3404994012746496789,551988125055767,309521021829358071515527960,393660598139673,2792522055609629467,2792522055609695006,3404848873453009696,3404862071351163683,3404848875600493350,3404994012746758952,340889142704937,2792563859868564266,2720464469087959852,2720363298985622319,280499716879306876570188595,297428516934245598341315380,3188794843964259126,3404994014356585273,4629973125887441724,3404994014357371711,227298716170479831587109699,2900529283439934278,2900529283439541065,2900529283439999820,4630107279459367757,2900458905568951120,2900458905568557906,1584749446703605406305039694678,2900458905031949145,3332804475701967706,3404862067592543068,3188689285478366046,3404862069740026721,3333066162691521379,2416674169685748197033971170150,3333066162690603880,26612115992504192394536138495114090,3441027209422125931,3404862071350639470,3404994014357568369,3404862071351425908,2900529274313128823,2900384138241260410,2900458905568820092,2900529274312997759,4017487970315484034,2792522048093436805,3441091004450421638,4017551756753845127,2720464454055377802,2792359320372525965,1862040760768021310176846822289,3441027207811513234,3440890868369669013,4629977527156751256,4629977527155178395,4629977527156226974,4629977523933952928,4629977523935001506,4017487967631129508,543192569822117,551988661926823,543220756855720,3441027209423043499,222465965343991384744147884,261155133346521670568655789,261155133526670053709986734,295005647204031185825708975,295005647204097173703244720,27747218096864454392753,295005056800169633320156082,229723652944902799149251507,20771604159083880686265386021043126,309517479982482315373722551,309521907705524752689806264,309521907705524744099871673,309517775202462693835422650,309517775202445088764476347,309517775130387494726548412,37783219778036588035005,309521907741557939702283198,309521907741557948292217791,309513052187373504032684992,309513052259448690256657345,309513052259448694551624642,309513052259431098070612931,309512757039468324679859140,3404994008987876295,4269898481625086920,3981597727599246281,3404994011135359947,3404994011135884237,3405128185109560270,3405128180814592975,3404835679313476562,3404848875601017812,265987294922175630145371093,265991427100947726281358294,212794558642941571084336087,265991427100947728428841944,251482546378114711788469209,268409573888082164520532954,268409573888073368427510747,17525487604537522976166258582240221,34831632582670418066398,19797929663126354065530604550765536,30108635455098540702690,267204780931709796950391781,267204780931648221076175848,30108635455098540309482,552017923554283,552013628586988,552013628652525,552013626424302,4630252431102327791,552017923619824,552017921391601,285334240503034159461448690,4269929250501966835,4269929247278513141,4269929250499738615,4269929247280348153,516831403195386,4305958048057801724,4233759698275679229,4269929244057287679]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3956060321442720576587888583419228314189508125560138327270139620402784633953892643654800069028674618547642396885652087029458116934554913114837638619499718875104306207115690012067387759150119409393658674561772102765701738686855342979622251709010466815866903805298792409862294191910439335604034185530180228333355596653142286562410975018259666042625802605423497049804497407165425562114882729830614665251208996438320448471321330131411920236106264201759315838235802321798660485781030793278475081071441117672002676248478148662343213650064459013226517503946593103524929339135950669000933358981291508653460137187985603221474137794945060628417373809220333741301085225485692542561806663844063529749921915665593856320953010453976940354964718774843236210970623294239364271524419320643211440063976996926662540908560171403236541413417882253187972547582405497652732844007968195962793110713238974005909326315848357206753336620219995289370027927824025764644595395484502566324412128613533585766391013525975197297188589183207927921632455475565819753122006145504384299265129515129663040274412625560750471201670297570770784000634595433988939352705377467451794506025787014083344671543389737384601818315912933151513735495912251906401709189273368909198527168305470378935731140244124503236369407500926734700468758672869309143389002426127118771310478198362026052912054778697726315359675194863816193707482347561068613105830683211136057432022332511733569290100808241076935926222319714206717647440954165641819253934568835531898510504555545912733279463715566886933734889473870223496552080986540605701132454734504768780946841557553933809639626638273731173562337777250462841432275176445979548757096918684850599836223035722456507371943701458540395892693619881807992010798261893146727386398938035670966368154379650003418693241354162048070069210622202971699850327078177909283615598093290598554594158835484918343400010656313537482552048656602812240278060560179916396384351511672164229225174051542656989001273019273630887813140888391284316072322090040071467208628888463462880340514029349227813168273437730588188787070938740611471601339693967742558574663916654604349715848051509823863994520180201042264858493014168095149294030015328074658107320132342241720793641411071702311119565753237589054065800186360740536549122005371228904377319032094744372511954443700200859151839640746781439607178481105924764042857476835269855231413510729510786684841602025903447523394078362364582378272424876856585717352730900784144424233029629769519256552528290573467697950660563221912358466051875979521992824007505742757685925761136130571800596714774700536121534250520857586830771882683904599901600645206331124496291670901943175219522737914879682548746755321046785364047403050159454867281290721744281269172566188746304529015335155452329738646339314998915098715534257997009428797820892160233678571254230796111397356091799525883995160165308512366951646987685854440423942443103931600434303541210937452610031719590669857731986848891582529921019640179241934513020030513795506842709363293255440116260374413708747234448828053850734795166174415947418595061495746854997466402217706949886322894315042865178186748541360913646922903418272707413611653959589457825103135502722165912623143814767883723329013887806033116887077511986845824860040113393904919258280428718805709830359585254341270752266806868390678721757369873450249301088720344002527763219074667678008317)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [295012584026615990945004544,4269658764196854787,4630221644776750084,4269863279804300294,4269685155697146888,4269863276582681610,4269863279802072076,4269863276580846606,4269911669321382927,286545526587043738820197395,4269788517574786068,286549955228785302861954071,286549955228758911361661978,4305962459794521115,3188794838594632734,2540322667446680607,2540322671741647905,3188794843963341859,2179001769039697793960267758630,2468265085219912744,3765255598414249003,3765220414042160173,2900529274312735792,3765255604856699955,2139341748600321390945778547767,3693261764239572025,2900384138240998460,2900458905031687231,24794892168196845517890,24794892297952102759492,24794892297939217595462,24794892297952102497352,24795396701117885365322,24795396701117885103180,223678138114762767283829839,223678138114762767284747346,281713661005989285024939093,280502669871779273676962902,309520136601859309996358743,251482546378114710714727512,280502669871783671723474009,2540322671742041178,3693261792425688155,3693261768534932573,30107626648762680130655,30107626648766975491169,2540126954376936548,30107626648766975097958,223678138114762764062604393,280502669871783687829601386,280501489100014571170839659,268413411711666180753931372,297427631382417280946879597,297428516934219210062249070,297428516826132819005357167,481642737187952,3981663682461056114,3981663689977642100,3981663682459221110,3981663689977248888,3981663689975413882,3945494130235161724,3945494157615578238,481642735615103,3945494137751420033,4017692479480085635,4017692479478250629,4017692487533149319,268409573888082166668016776,302259497161586142177213577,285334240503047360043433098,227304030166014491901705355,281713661005989285024021646,4143764709392563343,4215875087505734800,214005550966207418919861395,3134881389465746581,288967807336567059718847638,4215751927169662103,309520136673969689182354584,309520136673916904034286745,302267762383909433500449946,3711348761386597531,3441091002302938268,3152834207538494622,3729294959841918111,3693261768534539425,208706645443425197485101786963823639715,2416686261009979831313793170597,86238320838236439354591455693865199818165680749737,295009779490876475122007210,23761586234516103380139,267204780931709796948556974,228505427822304281140051123,228496573277049315358850232,228505427822291087000517821,228505427714204695943625922,538793986374851,3981454772028718277,3981632903649836231,4630239236962794696,3981454775249943753,3981454775251778764,538793985326285,538783247908046,4413934498418932943,327677015375057,327677014457555,327661982072021,30830738376838321070445464707153110,393665163967703,340888605834456,464033908145369,3981632903651671259,3981393199377562845,3981632892912418015,4630186457182518496,3981632903652064482,3981632896133643492,3981632896135478502,464035518758119,4629946733313408234,4629973121592474860,4629977519638985967,4629973125888490738,3765255604858535157,3765464512067812599,3765460114021301497,3765460114019466491,4197862857149398269,4197862853927255295,4197726517707554049,4197726514485411075,4197792495115189508,4197814485347745029,4630212836872174854,4197862857148480776,4197788097068678409,4197788104585788682,543207871954187,543220755545356,310712384565024142766685457,3981536154948091154,310712679785004512639499543,310712679712929322119511324,310712679785004508343483681,3332995813542214946,3441165780369030435,3333035376365026597,3333035376365944103,3405128181887941928,4630116081994841385,4630107283754335530,4630120480041352491,265991427100934532141825324,285334240503047353600982317,285334240394947768404557102,2476107382894164710101504376114,2900529273776127283,2900529283439803700,3333052994590620981,2900529272702123320,2900384137167256891,2900458903957945662,3441156977833557311,4017564951967120704,3296966987800657218,2468265085220175171,2468130931916422470,3693384924576103752,3693384928871071050,393660597943627,402469310053708,3333057393710480717,402469307432270,402469307628879,309520136673969680592420176,287759176700890805498821969,309519841453954130643533138,4089701713528896851,508035310173524,3765460118314433878,302267467199971058545212759,37783183744840985623896,2972668238117616985,3044796222642994522,3044796200899722587,2972668251002781021,3044796222643256670,3044796213784886624,2972595670350183778,2337513710559445538330243382628,4215751927169203557,288967807336567059718389094,3333066159469378920,3333035373143801193,3044734633616620907,3188920201175383405,3044734620731456879,3188920201174728049,3188920188289826163,3765464505623526773,3765464516363566455,3765464512065977721,3765323785583476090,4305900887143366011,3765446946993749372,3765464516360945022,4305962468384456063,4017666091199184257,4017666091201019267,4017666099254082949,4017666088514829703,4017630922664787336,3585298547746291081,144901349133823219849134191889670356365,3188933395314916751,4630120477893868944,3441156982128524689,3188933395313343891,3188933382428442005,3188924613448318358,3188933382429359512,3441152570391805338,3441152553748610460,3441152570390691230,3441152553747692960,3441152552137080226,3729418120178449828,4161781306925268389,4161763684406017447,4161781306925727144,35274102256442300448169,3441134978205760939,3441134978204646829,3441134961561648559,4305931677227498928,3441126189897170353,3441134959951035827,4305949251964779957,4305949273708510646,4305958076243983799,4305958076243525048,4305826106662469049,4305896488559984058,4305896475406646716,4305949273708051901,12982267467400806311717228552011199,2079920626715704056644019043777,1584734937823747352389596233157,33945288105411482238407,278081128469113808173678026,1862017788374426322114429468109,309521021829217316309974480,227302258882196275537264083,279293744088092273029692885,20284826289905448847676945359846871,222468621639056402794036698,1881862307326389657341879336417,253896560878381844193492452,253896560878381844193557991,295012731402221048802196970,222468621639056406016048621,2139341748600753815682359770609,214000090081355298722168308,2139339328387931393361793924601,24352170440183073259003,1676988604602991792820275881153107396804094,17526062063126710866692425089203711]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1409371913887567742801270208514202556833140983585183485612747971917977175512350545726435238511489742517257721710368309178442453296978145285313237418803843582605379605924373454678711374913605474710862518490207228002541695578083150986553143032481185065785292009177349890828808022062721613028306598710264928632316097114035666731404241690388040354465065900527791620854215399202004781347112210197844684526948004543885820514711495644300585142580776185835012253494596387979652336132125670367086267609232580308681581839934452472129999526478094493526944204170514498546596528732422673529365847611667758017168116013717639820340447209710033206525033889245293424596545509908738860095018076937428798736287591475041551024578815479134668502774560205840424169977527513048389244876202875043804643003397205486981828439533421712680687044999118656559199133853087638032306879859561717744754673397295189833794616131671735432627072949462054967397878574950723218745795912982935144670787489328908276749443369430001694060897735046538189580909294030225843642642492341100412044842299357487643601964606609718983948704859328958839446387171115157180747354965263761017219446665860330947356806872182593783794584761824991802610926054894589290145649250062848971203802294368009168858566656758829827679878350799190093648736646389432390582580692351154113924038664857055159786192255770799945369044462864958761032664758983776794401988786642802212653681611224567716039686980453306360180524886955791580755545471881424684054327257357996151836228462394620059525227626084978193297198497558546013932627693934020483239356370929031520542830792752311389894991445633909171028830580264328178359025207967406103075629727153560474827648115958018481134819070265799149679494867621435687594039848469164454372188509007523827819128430269326111256691189812364359203201748895799866154900266592307683760293516982919682570453727318755491749143545235550473273599161668741673797445361894729671680241477488956426045964385014205518557535315924658662986957614964686329644588408337415188662310370196239851159772698952124211688028143680124130033980185352908338220476469876086347879874195974232992075230811279122836369885548648117017100592211688886511370592143702120885501353154807526830804196794257104193851658850817694955221529575789771481922772431920523065424007169989604404681613541654582405747833637745207604924607820484030751371950412635937266949570990348433179435391688357027415910285821591261277067494297649960366019289626307137293456702189445465821161279715596360122840626466170596116456371994132528294727159039214055695366503529758646884026309830019460250931788194529914773836787515684797217585796480569101850432771831886553624733978351406354649768571549173329662754484503604193157495753988386858913091314108063474026098833635967744668677957289905454835047753292557983049306427864039609258853483090297840038782872622420566537786342760900901449178929381603074667473105891315813194327032965766502977064713707721988798029579171437925631181448773600097615180224514923755126952909613491846607953912789028657854139209261503135070620754451304425322772400635416704049780455843163568596828144486635115413364792468628531597344788099422308336535429440113066029943871768608245695087969646987608042656249947142528126672821429680682186790897576380248764854390172355437394825932939281096484184300029286095478544711671185618606813436192937566843949034219063492926931116055119504589040398119227965901799531313177388630860681530929817051693323547261353640899198005250459346041395974344045049220197491609826532721438384398294109070417594114517551108643952758057043833804222633384910981150200758040626927394199976305846225357310337595604085419943322781232737804809567120013767528059278672944166855596811645239928984371080622048039102103858811323214730476899375418216769312056185991794758177316567846674941321492578302)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [17526062023222714032383129681837568,155969288980203687767850499,261158970233207414619782662,1733309505859761724858858749449,295012731600467404611927563,2139414284445529079530338074124,261149820359863701973777936,261156904197888751336832531,14929438187508089520926071361912342,49217774272227687720969279641135732493757717659075246314110489,6008029085965293911251132768693304959026587900474711752219,1334050446962077802139846807911572365032988,295009779653006064391699998,5296681772118969919655579723692360009047578891370010656289,47610959111971956946785526616349994101821481877734471971782179,267204928253599367701544486,261146278386880552751480361,1039986664816535571641845415115688359312938,32470161141624292916780,295010370147111142920306222,261158969818808070590873135,287757109908769475543449138,20771623968550035493797628031811124,2535598631334360073257549315638,2535603468218824695829374123575,20771663611648611601989458031820345,355466751937449670198369147113322420350540810747443477825202568768,13113956293716567584881728496934207816538601639025925996111281819736889429759264702022,2139353828413784650670588837451,1393954106114065040293544507804626042175055,2367204931050850553443844570704,35273904049691459272273,295005056259511152869817938,3441027209422126676,295010370146974803480034902,20771544684763355480449786313719390,86603829975777224531653655314947952606622786666083,2139382852079269301783479729767,2476109802223452991498623008362,309517774391616823043767917,2079954477524385385892320919152,28272923431335052050021370031818543887889903602675031969011213144892259954,34536322565486465269364,34536232504485276040822,34977260795473318559352,26174401576590432915912173786833391905829562535085421340977004170606427769,1290433157317732867077861960576318361452155,34977260769088261111421,279150455119983010368544866962120523390,2178967919116730649118830902914,261147459050506075830664836,4522067079435599493,3441134961561648774,2535562359131760282412056788617,2535562359131760282412056788620,2139382852079341359376980786831,265991427100947724402310800,2436527156282906741717714353813,2792522048093437591,1916577303738099044098046678018667691589272,23854592375953937482345725284692911006934726431888690157299156235485068956,265990098719082874792459937,116933869285502521634266916852225897351747170090658,20771663582629964478425108410547876,2535603467923100116571523137191,2198842661361722366229431205547,4017487970317319856,295012729672812405223931575,37044827386399963758266,284125609867331494414270141,309517479982480116350467774,4269801719767416511,28187777982694725467840,9220223582685836806768743162725592840011087692396951781058,35273453658931121897156,5296666796110532496690563187449522103341432137200926080711,2786616250902425889251719522988116557491359075447001415117825337455404455089553097,195415495648962578907339739050742910270164453432530264391069297461848459853516,2416657242362676021826424553165,24351954225629182443214,20365975776477002337445484609945297,281707020430324315832630996,2069015164136825738992925721650736446193365,13738544065495780246155582180547462574132313815,34683860315545277480666,261155133094205713235590877,5296681771021728648946975958000618980815540242971659222752,3441027209422126818,2416724952243531265129094725347,32322586938345965371110,33945288105411483811560,3441027209422126826,5296681771021728648946976444907195232541309966295199006445,5296936189226710562034589729410918573104383991536825810670,332092513107695,340888605998832,287123064924724094276169424281807765245,2060145016977928338897092755203,26611640623529107078737551063006985,13738544073474069125600190647202798552849465099,233958488471912458624851263858265603855,29856974723800044570442618959871760,10385831768338971542009828029906753,1268719560208201002381513967076215414898576,19148654818123022965204587353259924,85142328420151976891135912477927675172980838580156,151275946439168501609433335517374969476940289458114,9220190657976862074581751380388404134755950333109069430737,2535598631332954807236491755476,1043079802313745416067877502768993118745215389692092268365555705843714817949367709259677843446,41967417047370223529317877684374507363627216741980060466635082653594566655]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 62143135996934281643944590010940306119848091541122809447871446810116628992480196539790990587587755578173655126968873824921052125441919094216934572149201873651128122249888145164031625277353558241369627397517720867861104143816441527023263792499949648622174555315210002278485620976344946453378961500686882848439071978703211798374570475622742387570333468433576791659220256954031914196834789989089455266563631735535242562151484676041891271412717230138108590608748516475510861292079526913621596848511542559783927421367974965230248998038048957571050275746348228904362016577569665881283385265029971237171015805697324932618553831783508157213365786377841012490026156518611530852746501779232810958558567799851262064802519013785374697446865674315046536928925388339528589442072394065578710673866738490463954886226628443459561924279371038176506019282216646126656282653521257500218012094763464077747117740822170137042855347054604810160773731693507119676767226271456458050309342414748588036080393760607939977807722722214337942909108104750268505685094086928994713541269761587229133119023619062615539501383834663178134607962684635206345671044799864455039144135204652624176348302236288642832245397312422636353585581447637778435662265307953247399423508147064409418273240363847998568491093038675975690435235022862056509839256893083447905554432208988830608090202910533781746651863978039688610014933343911455993568436869939195512418156117126894982358753196904634993084983621123172623793464162164362063970513919084031430168463738961101893333788413743133013230591548366938224268590044705394449375120238139756038117821457584555303635166638800434071536739603172127200590387740279940944952820587091388143374839005516036138186297345904780368188824330990960452390359449642476238961098376890271667221635276988439361179705690570254484070134969703525312579819175875740510348369217583975376492326873256450824901342311977168779900307890265361141644131097646749932865551931754799142136204569962016955629585222229551655877074948192743720716544939012253794715905358690295101864176574738761252573070923930985517590768082305574275221067361954480489377996639998619095626690020324256239481197588740470271071776602924639473820979010159936116052084475442831304503919092569214981209757878270329081796109219738922943919543993750113753390501654492648787978569920231132481072403554354314383240945842603372177307452808718249192806529998926757751490684046807097276425571167075422520074553750093393988964856149303387890030044469506692878079992320011590926929723846146723904197275292196659619487109448028019812041560621747801935292843141047356275161950800376712321391255105510991027714820416545517103632596415579921659989553838046199948275433967370394628519714072973076744400250610244852293614210610383682379610837550680334132939129067319432809882992180736741104708994773303914252825131248772916162250076737481652062216541441906111918829674541285392112462124683457581187054010298028552851219759431659562884127485157201574844672764170649338670468043234531264832136761961833009247695486309086618624068049264667063253762016353976188025705062853594198178358214476270653048886961038026182146572204103367825542141379610437899879821621723068139220638635517)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [696981374021534866810227271243581487497344,85080734133488141592428278340436246664,2416744296533735573023362302165,3723878399419406515654096601302,3141197486622571856760218736312236789869828568665029539488226483519715,2297877871589615669211180843236,2535530923371389792445954539749,43392354223397984543424014283164742831780552977633894094487782,43392354142573655575690595987322061335786505330153908099760359,3783433712218764044866278080744,8631781198605703382041411465639143395224512543541863334133,15254115192653627510328088735531259,696981374021534855929304634939154931466502,2254113484646101083546334440602290145607956,28558900489821163078019504096723221,28558900489821163078004110933934358,227302996751809671010337048,2911893116465660388306851226938786051653210435653576106110214291472849,309517479045548845933937107,3723878398829110705291095982548,2178935265721947840729555288536,661556031496775177603317082190643787467554855410614750,23855010268291314775832188402681759788185843180382770773302253122046018023,2535530924107241687664913039849,15542989096536139059744019116377655081691926011751232812070079987908161517618026660351]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 35109235532446773062622789304463982310284628489202895148510206469297595188379214478439570561782560099280905557009625872064219533434240843624109048411239486694228520916100827963270227451579115404389105803625081175768269820120309920439677400152634145232694012657550565493797813045261864689292758554230038924369217361423297796976051160941352097100028244537668597290505972260878610826477042466136067479740799143347150107645526433969107538030711554729838407298874001650539559160165221454429791350721231083346261008025483273238241070303206245169002444071997371129863134603660268672012360747321186376890318295161456163222446562817372459513752676443973874247534968638939810278826032958857528704647382649199255665233147067661099857621528759932891321472414957717602705219268380352068134528855623995256649663946262850087540744559230988180103025859888866133724784256593068086408159858188794750459568777765012945442788328752956080327390651393260319022935612455981699519720498070608547130755275189167473143330503210170462959337432129791410570141452104886605386577467994358938137541880256777579067672704444248486584571055938419179786282055318109680254177833933930736710049614859639109793186979769259314001101852839334850778217289941933868919586166793983027917746335441257710625986142643442401609223001974001916778018001563520157055074933638218760264863954713287064541105102095280875725702411067043177073216007172336300410534301255139456918513626885677743276266869060718522878381484443477533520184008092425757238772425002132021756221730959043970980852374015266860680518337231857034217426000673698018454908776658976310763330261894699518259522948835537525959782138927332652981320743924282352844707163102024097282268197791236624470406052048769009668952108513240236440821070788903659584905347057591246886435768116800173287852991712966339095292529093433865919240504602294995128749106616662000730492313047446826284966789765911673335282727131434551877024275255532003648342904713480085671354738403408898845178403896052798048576230505108525391908539576809117211377510282077841536731184695600714806787193494699320000770491646755491617693493722204352438203279366101633999843682655105839237040414446176706139621684380435697634343693384329013197936548765566350888923043422896006580197840557899888071677110115217964798498759046918607810862270870163778596752939054878495511190740613939834385802501684008813755660663335533795600467071991909996262284380023236945382957023768991818524038920868375012885806849753565647957938215040937627296490489295851486308242830409809132320016430757280937259793848795528853493758803739204366070172852749618243370096462859132474008246655748040106838844169086952696658198975217734413110421791147517558910307720252504205149281667661708318236646044318759815915448831012198627635067596721933560098600415915464855310674933057078692072)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [1393954103679779698685740509165739033641495,1393950118429958826380440399029102621770268,1257898213499792208667982185051,1393962748367885433997987246779476648936029,10304702164991035805320445764059746,1862040760769246302469631132260,1862031088180872759231898337893,195419913521590243289527313613057631716908442926512795757290618690003397657192,83086648750906405624236197271744299626,309521022117588448206275179,295012730825764712262681196,20771663611646397596335467165925997,253228318989209752806616308317693297267,1862077027363117149589393523320,227304325025605711818474106,143567333855484879323976891295719113343,68697178672112576322855961288889438056367640953479,3268315252937081563728144908936,2079954476638653338823041106570,215211524946524076824806027,215210639214476992512410252,2535528504486444589916928033421,2535528504485831964019036930702,128623563362609897829503705203651732124660272775827,43390294390741038124030579109670794189369754869495767874290326,2179001769039679858728206484120,267203747914057069894877850,2265004514635143648297930482963120938238628,5709671417315020788924804910981684245255307957,2436553755900015486608018260774,178940502614072778361291670,227304325025605710206944152,215211524946524076824609743,62868275123024976572203987,3763492480381300654491941323733,227304324917462142935253975,295000774993570393043649504,20771663611646398244932978344477665,43390392548280981461085573590636560552895044610671409696490467,2416686253778423729694073832421,696978714916476474264982386881187235283942,15254204377536866687000707178316781,3179184777706098137872320185326,43391103626211943233515851863657158296356243705624102887900157,3496068412215102958068530693119]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 818651085299805041904747284938387508152091889149722477321582437196807945203511269593301335126509136231141942439418264085048616634504881868362873269072179186250473872456230339088607102582669624572134455717149713658841225792132240722856341354047402418836239905607001789875146816700107858327630069430775136853128552959787233547221871867022084616295985066214549535989797456873473635751659954322739154182963630591720781640931549010582509914199752772951017393974646439614368443009336674783849401798687357411038783609998829629204088520323540655978411664705102910945605687009396452064654550182835188117229010403377933250649546150512601478715989082128752651055207859737857730567271195078037195819313381647785737176301900555614563643223271276672976113910576328189129420245007789668331975574361028065731846726305640924059819223211943927784340475608895599561480087844145862673645613135495947150390773086364116889345012762816154547847935562498744949407952477890637453496968273508059103563877192855368251992052910128556645905208866553571119668803662443282263883891769963293064869583282478308897273649756851352128061916412945631176044967794420015790704537098242937248539350545025315395900995951531256819828768054454956232490909473137035974804324647256271956401912704008818039919475587431861796703323784100979284414210137524378767862917482362356234823298734535536764573424093577896997876077797908372454926428989588941674889947928093818013086412659827356875063649142248286237471451688798624048349668792019689918398837917749884390821497898251847373485890527305002279237473433426767875161560806553437606826470223812590301949772789983746978495183561575513999585021574340311004834059270069179433367394871924950471564541773149970806565273783450479428241164659082941179688302561370386177876642136623191763559198230779398818783681657085509824363935014094543628734442500598059874163603514684819477392032359822915203654924144371554785183339985350773810885713459416973973003094401053244492977085043058822572419258909782905811913786050454012055102985472429087630854125931399290177238835811219525950306433173871830830192720290513855424155387206966116182005754853406100022577460510382085548223459023950325928361861272713200132648483978595466053413952041248996880706473996420282143340010932704899471830918272886020693901907565773075104680903146922434312812392487003733684372484985988684515926517567151394188351760423553282721032266170207728705239606294975862511084411598660056008955963992886784068368819062427800663804523076548712445249059367144553149512941480965857407594346193706279156187334713701707926279524110617037225671072332150109998708088172109733310738378141981247178772736414100341336170337050845726895757197370875641107193359874709997737332340940604715223026332113134308820782851772560099468694992942521851457547103085731295456472583692193932216052172514309229748132828851263868243210822529412359005902785945415291347192548243422735316)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [80427462394490207673849234980856185878,297427631382437072156181528,5296666795744755630366850696701134966912662697902468121737,85080409446566175342656931329540637856,696978713942881193163225410263440180167842,143571390723706983691033610798794294437,2476107376105762890976389383409,1862021415593724234675228919026,2476175091301586310109243393267,3585247971820225780,10710053209135004633170454707225857,303463109778391991545775363,309521907561303985727096100,605611567831868535036008148699592690417246143145771672422046254379,278081128271184132114957613,85080409585234804917150802399112742323,1290435816017202520108163290028941621216693,143569605752784550573132964345301190070,2535528505667036210634339337655,20365975771641299059039754670261694,250273620558495683493512640,2535528504485741876639500748227,309521906696472113339319748,309521907741557922521400773,26122913731888301884871,302263924560206647998694857,2179001770810855476200010040780,43390368028352327606863835869237849792511852587206802988484048,2416724941175538743136236750295,261147459068527080536557020,227297536119247087384544734,282921259344760264836662759,1247959625923871986751011309048,253228318989209753544558128860113290745,1307417020159311497071568897534,253228319028829879873600300564335445503]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 314117044065737585702567061303154703568435182486909293544784950332064105229175788609395378006515610844749321879408325607509220098986541741469152367798246567244413191531595172814695689686365157970398649978586661953232323974876423338568521136102064100187397206195637076073308035745259445655639542495495447759493382997434535037944663549547164847155473492789897427253765313848619524725913881543102890782118300924104854190846748747831959322709443814015559184633809207737423466240624673291475725400713852290513814487141639026972697159298384433860520477909536137439101418126315668413058216165855706699229358608239764279628412969656729440671030931921630092695979798061770601239568642270214952063491275109720005707393885865511337770979234346389804831242829078665961078830032090122271644888239173161494833445826682202484283397737905342892068081825712289303469682397895260242715990736905536115792844877025979736226819297542040838045000409426065384993495215970602419026279117545232134380034918781778788890095680258264986029520428002091445870575364663582975862584260510316988561786895154081759683006933697418389335818593257960557441782099428716236771061812744951774709779222713878580129284111882952720928653009542601853696121311204100589164396315562222672934843189664508899641912068443820371215745074756374732273639788357841839731423440404844225329047442978024433365699946516334278450381447653571351159126544641292517464860992642761137411437115816154160290118916159315553379530323060891463240213205332548471764311472712709300022997304634625443374274641045635140728262215588945291295305246182182323376254938283750969305917931301910886757989692969876278832562161796285248534143226026420997706982233359493685673670769403523338522221317822932775298652683279407482442171457785675585598790928936396664034104169312769867824929251949053814782435382546161449172679346654368732020758764399092737698672373310069158376447716983491088815214672818755839225629475197041248434180519566397859253709802812006095560134327205050631447538787205223786188094276664827187234943795142169825366762688054162362645224823157726900158235746221359179828794020339634775693489530026635735850386330315375707773367573056309012165795299510952622041891226062128227907070014703070322006591595057202950157373241111757582495563882861229506200536879840078885568816843489882766835567955663805537357487527383973065137788995142804512363015859729834695237247339054017361135333548449312560712413144425364262339354093364647141905287480049265830849203335494828443791538660453070525193508868703162887449519838046803705379701031972667507835058417731849221292478106151497483511524282129888404177474513910885962526529296959012329315843575471643292111031444582373220119399800969306317783198017721665700685067986838012649545793503679596397584710215385908130855506845916886144327499220011177705984993170197737322299032758424556171125524782737511931384828506220926720)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [137390788555235932468236178149551065898082968028712,1624356273226525499034433766953,1624356273226471383263620122154,355461126403778402385973257185814490508298346650992357308742387248,143568632038667250707668285384700085809,43390294390741038124030575121824517833933500745857116103919413,2297853678904484611162687850295,5709671416650406949497135959607394583182624573,16771336503528364846028014775937052101930927941,17526081818172608158343801437374280,5296666795744755630362862850424779530658539059250697750495,1862074615857860480610784921568,233955243335930953367348563525986174949,195413287049685099086717011944047800164749129398121029508559761718920081459194,33913100087572523981766689873872892,3060336488567661731189392820223]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 8991161112254967529303611381794569686278648914776052624918404400875840161514826104896582307349043072222825836952699486923333128491034118304812412243518105456164377796866383375276412606669712908955845643991206911975451316754507932448216515140906927286113650425345823141053678734330160777027288104635059795278517427847704324651529103238416013331658669289986389076132428862061812397095632075717377366502884325131422037712015557635553205294690841365286718186897547471986318471470046233866954532708696064096053052938757536747620608255173674937428090172608347887323014522873502351315677284351727405021014271887624225371392456645825234675054898182911630628123216476870234430036694378418595669664467053348800883963131208907949864448116908573667273776371268420200937012019520601853165371716034287627506996224977662617847894661233092479023799917372169265975026147635403868045335702509234250135074825076500588983467282213134682203099624668444423250948297500016727078872768843769601320680709337529588569141350666421771218751461777892316968140771639529251853633889809908325334051073142252653358803224341947247080068003296517864051444076418786809684490455929637278264665741981274802605301362093684037261008198527034492373761373100219200664641890485568334642935364744882855925216846359650720843985893874674800245153263625899238933591939057873051962476225454358237252595076799100184350265629111406735537040617920514912245012431522995653494991998081137359962774939850965918099971760231981570438328562054718489139858103815897306692306324596634576151274106566119648676478406441239258677924290882613903716989118847590729830563992709795882597304642505848958736346387727080594166820901098362298549788396488330722183189282092978016113989338243830222014342324063396976829147320642540449574056969580897514388358776170967159922332911850914451790232264795943706724219729518701956583801238388650527801661706373367515047261692537801866480486217307616805038209380538101489193558830142744300881145662802452425607763357714114767212572901644578938894226008348841075343614157255300141802034977680091651714932011737433767008828552337054664985245922113971740335185087571532722525553837190947885422541274406563744144370841123541748220103750468575963992443558984751939379880144756407464185415747701370010909496941708202513092495137992016237530740837548428171609181666935587474612383775807658060580924412630578128570313654885144349969985505581150910320277678611714738515043651424283132625504757834355186286337604454130639333982861030724578025987532536030551010547099796912232592266052676512026706748474426291717211934400769608422042899977023701133057864110355679432318474004024304119208465755882581881368169104214611240387751442386451982748639939220441406434741041828392493109418926341985650198522532381206783470921686575357907919938472964971446869401030573)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [85080733846266708632088552369308715013,233957190397717168468999838625325598726,1862084287410189730055487113229,23854161016807263072109010247076147481046936226791024428604951577292327049,17850540996659252407963183596750987,1897333009977386536073950619527202370083880344380729815141548932052351264372181142,146231631844632595875175642670782007448,282921554708838226303338649,19229903306032594525466783772100766,195412845283957873140592217569277771262688811692090425974195936804276571097326,1393954106276344124163386473274206493559026,309521907597407550073161971,9634945601475743602656362699337191668728875259,36453720791757076973822,1007320886982410251457752455051406848182529,14389492377445427887716654618589880056252452039436802513101648547855236217072380954970,27747218061667197405540,93911114801081437648762323920695771837915298941300,13114526918941580244264648630228538432166321671977887589902562545553359322862657358253,20771009875323865203289465878890927,2367161405736433252528250472881,766334008129285576809480287614196562318130034286053819,15543174381972979279888527165928180161665065967838189916357490816525719239660759730645,11630783901991737501550100488762573977281036395025395644142463245857157057025864918480463727382431883535169788157485136156575134101162495]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 48538875573756786479035476316709867960718943525422537058572151011732503948122815487651599000355358617774933210641558912052734906361326839091985360172152390810629585442736379260305610117038615019656910907375254720668863473133091911086679324965930493924094347573416895437615467484031119642535353355629704670968544584188302258200411546584265633673590294177962433851865658898213828085610838456565031407936081840538435211085163775073374313198730008373500179529645630352711453345754721000505355442471624537675719033466844935850722446866933814530060950055295259940962572461145151435644790552553636825131676737543444422368309045187022453485066167694780044290471776807811947274053715380020326956811187692271122379996332990420169899396633467084231646093684627870349644478775192952177339890089262399015513320064619715479061507280842631864321918750673271645413863240916584118634108956848932833634995791430471231627142890779067997581940013709712184162339522384381664269464804586805136975339900618739412017401407428065263824405582148322959079452738988840750179549738768895920111643999803900808726192839998890791917811668115027730677715459489467309141868585774426188745671146144380432780491485489159231848630450026361744941206135732549028050596054681478952614614145952851264800581858260379157048422007428637011097232837014917389889650141904369703966885927876520939024523076708574035605896295554327902273659211044944182283687747349419228882955557597818946311584894037141853777228667287636237555519724254497978290592222016819172323585344273999853047905076162970993880152539974588154348817159728828350714483150198324578640875151249516857071952218106689516928699008092538641261225821762017086326969686905821393263048298461616509133746444541745269278897201607665248334949509114322538876612417526176890403400241282065467943122508350933175816101922851479100776162485491778335006703329341986433568265190920459912401231570716199764571127011210001046386860430249543692826288925348882440755713744220331465601909209470539181484415629176524437572500265487455404339366429290998820286429698319014083412087439592487579337408317062971672014908408414736251437746916148195517840917616485257375074393971899561361635335647279190496229967847051965656129623762287714047841871235034387765678834044159817000190633079844380017340018510995192830766350523509925379579169095505639888954612270974866848780262795822668854659818203522663690920310449255732232293641935166633444499845044056635351100998983113899015750392981376495422797208405827933555610841739080496593754852276068023699729736695625039211790083999609342501099532543396436690959691576338203982626217518952552192537157483225280008106064225635533405581425561910924612839240854762949592210885150257057524106311145440765010198875078019093114096598138611739532088748710540378755807416698800023712303999659309497470054521)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [30506011840789780536712614140758566,143569605752797853922759492263939426927,9220139753871265311617972433416279116092944495437172066934,147561833118732763775041264153805212347,2476148492572930182307738700483,29856974733472189069180194777516745,134469569977257753443096044944054049238835296488143,469077976774987722344516304,23854066609269073211284327746198541761720601229008966620463026580597394148,28558900489821163023976308568279781,3451274719899205580766804242534560920055148569340736181780124885207783,3451284598551519412474870949106929901766036477062788191561944534239976,2535603468218554270910697523951,275159607076763946997125635692680596211,30587141450186330066371033696881401,2198774960039219646396269218581,85080896432399607344208680686349732631,20771663541514236550072381660646278,170161467454786049934808116672653577101,20771663597138697861373962836724705,170159196122080137613480484889288035312,23854066607622965905073956945959314167465284645502173434623220579207105524,295012731600537790536895477,30830530401702795198805484865244151,12981970286833106325197489777167359]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 53407495830862608844168602658513772724171346520524340815477624702367906493884898717692140734995861246004402639234430786778722737984785732608515116624008746205335667592774822913164413277359773308985203737321967907005539831350925906165264412943956320150849196041130927484173980041102795433412896152051500622621232940177673325411754581981718240730604448859013157719069494024783526342825440676457450692495521827403692572924348530854603798720311934241786090140137167160049506621963928227721101902892072304360637540193921646881260114857161609420409096580435530143224412489238090257409194794949490003834888053181605213056381915632719840035026150578911891176073528455715530981925885671304913448371943300136422100967577599250319134760246409941821086097515108130871341354274811061645904860153516476931319206937115105148841141310678867867324522447856141096635233565861333022678497183936111075268802834663389534714735816536459567757110485024197508169482886356582319625162187154475869912755066976463818398300698817265976150409910353306374022082936742130988850539773937608111080399213677143152421493308821771382084406101595191465797694465307376741559269241011068035171204006914496969177253849293268359768823705372781089511523244559252392300767159084474755918179700134810301322933752966038651472421439165060390545077477277744848932244386169372302965186250039984619161697948273324289133174593239978964086964029901882283008034278753001812060731309771099727279177741221022387657775397365369946823573459707179448522476985163328823899734012846250494082882024135690008188070231987953869354628659286726781394473425180939345170234093620959711440853975061961193171426097061000260464797300242115053738534178894843229945892124130924835756380245338901405090725545323125289203176683964921654369540706194279607230506347217339411639150710101231053399885802515260221308056307878694449748787987678787521456957976313508347049452681651005964386077311151133795616827076645955600093361962894565156629493423161407625912122486405526127436785857034811995223121648037303206848501123047880290118755202881507121360506544912314875556567361588062959399794872136684940480099390015735406040386441390757486319132070763513339567969098305517230997934360798823011390200040898244434349455239502000349061339562669356821795205575438508037809988779024013277210377210652798940551558406927665516197566779620692080449293777283347254154790602728505664241915955481028305502759405260491370544336423558712861611345421040870915457639528918859073659387796355486141312017646990355045469627316272846655295712155997778872778016799067900146559784563089788252533523040073306750873783496607198906597360775962439980943616325825946382437150213002257444038013121117007504662172801608019192169616691625369141979015194276796679906546146658459650441043930401806219977102284891296572282083658806089357567557711779110176663996366283291804220741738656650294852)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [178940502614059584221760545,2911873365188350330209223260004794440329010116578003853691868349091081,3050424500902124420003460173079,23854147530247090404304713510249583076270127358876102247467890038165097897,17850105091843567815125831564971448,309513052259395887928233401,23854147530246688449111295164387129431222400297539596458905003425871842749,30830520495764186554722439661014463,36454765969963087646145,14389492307789249192402137738393316970524129448417711618972086095834437031556769009120,2179035620733156281831045221858,1897352010651476072591101307982443582300786366257055242875693495947290801653468659,3763491271455481086040643915253,26174388050547793040225650351151618842845432978292938054098971932622376447]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 271854237762773552414512059644842291049837235518578432157186581769217754989105355536626640401816852187946798336141468516709480727164378068432806251062952234543805786458148680502534878596441416678822990712561349775413505485748316258521389173779621581635944183349378302314433430961435593019467747546965743174854969330474083088570293308105323917819461403142448634056729517054675846386508218006769906977379801631537292151260157368631886264127519499420190643770542859670527353204554286297831729230424110109714496880172232267241666760222478017057164552596228942638100409888769776263183498034518419038121646325997675547856731882999839598897706442370556735419055385288473144730880547373648475936038517113995395107822650182760558741951051841825640863502968615876096141343264884051030058116392902034741068526022040790988143704836148348611394892283514662394419274237651695506274357113102586843617794424359946549455130629655242496542181333644901786744606955806875216047248686418415005246361790715454383293880424002316343631329352733542491084078309404710823778478552999218184994989090810422977202592256275602993732398512837310533395930440328724836541321543247045671433360685825132585015722867734999339085373006680421091206902733911412222223187890543580345549305672154348119323749928989787548358356790203789441580839092157627283497772252528836280945941524169512659909667434015992253006980047765430745452997521181919556822994262148880004000444228517897347254189434069716432510520011560262817970335275893645530022847276039087509834392914735898733661988071647498081563349054034795658611739256266930234884412466985702062958751320734468432032789261934868025516565236316064359917727249073002501405570727757406579106090077293885237691798389105833056046634494328752141269713363452489631668661738148927463943150239559544899513716899414074438192979571983947278029440754493536356919656660560863548591470562732316184850244563785727704456374422394367010610786857253545132229085685366369472696085841816899504122925855537994871280302440504061443409612614815334767263649385113996501111411607366082727461067922593869034880081790250871085923726277161958803707187142236007530165130118928056709447859715872388361232619376126977783876128690693510547967826459246634384879357760432483246706572035266206541921699875809008917330913126273781662812016411525443381006893388962604759796715394294529780241067414119966386733929153085724180544603548684066084419011268131281500566267273740399259412142940440325780787715599645057377524119239442355938706814389203296773074559879223416239120036168399696377699907988339799448610702144375220647517566305619994562430324304237908953374587603146350590068057469825787593218692167036397540756683566847597626187809610326807867498552628552148273477288549730313875024727401159989913449050156811604091054724388980042929073362)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3050430553942991833956418375239,29074789135630457392712,30507051718885703751330304679923312,866419994676926,309521317301526822622416608,20771544757308350255089959535922915,19797969284462346526698982211899108,34388009956583444467430,1307417024586530142936145743600,20771544740387521481586836091719410,9813504042794500927593307532139669014869102331,3486193907448872413047189720828,19482031696802539786001,355465946923594210182762891336736427760311495841010561628082687762,43390294390741038124030575121905647472348107427539710701096792,362054394547969115448370307645810199732861344952235690341332832090,2254111490804156874202529509173364601474912,83086648750906403705342397664388894567,1257898213499503969488221261673,43390294393737482346704453858511693950618149691277975161556864,23854120570300222386409383911197723565248360046384583652618898085576331173,2139353837859670687457194299347,23070793949776397384613412994527382277430784145584338783608395215984651754533671817172,483841738169739200975409179786616499523497738820003273346824752291099195667223977487883721075495922716666,880079121265925570220048733578620997472003164495121495101840998383967465825434728281340530687]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 2191189734333331882323574187060444633677503085493922968087776508494083267844922687160608684136205996300686991158705409533422103954736527851277616074263578851909848886760285307279014243759209000882438478768860553036115288213465475840546378218428357350389493479676179132885700523653430864088312284762037491898888443608808975276006431345503949618841435436147797837476972666994145854866233788395652790347057656588489964076097872053563249770679718142785703123117195136631172705848717828760789081654360695135128772717982616496729789958485819168149503069592689911379617714002589380185637402487684975064250535893590962623324783141086959110566412470478072518955571115583668783591962559368579723253618216926089314967813358164373881132534216740494257013938834450863104028920557843616267893190710500298968064041257394683925617093684675828580964822157841351923215404364712306512979981067554205228129531740792243391679749990183125002326170032345685908374006300942731241709315602964691751275686432119154689469927123912991429715890628342513411940532321019244884223523101182294781696084670951651960303596265833561847391787289130233272584570356947578508228840569662588436915396204996851828969216843493575035593855916458722386590278432154697362759302484341027514367407317579352478238440745436268634362345626693254945325418863502949091245472224115531729302850468425781922661885245428935423721178270014945601785777763248581771512607073008657240785631115273936022026308693255519931456759604039988191246274695577438466551508910786903839331580854306529549785347003516037887874670347450733206382172449819418769596894461233669987372729710997648345260268649375555552578024556956634666432157695951883292055580394628208647576670182066263762147569140032429145872284787015306634934899440595628109413361963169242075569014506028891947635017103960897783386482873620104645429043244957098085367894761273796504445997908372128091066644752961059748941270796316409590209012103818792776392849432955812809979790009492532083817896503754888359176833574897049552940603481729616800446395619265412876315038144464203772973569640421158890818120186735218333629731326988084341844920841872526597446946425672433896717700412484890200382872415350314129062949199973577610370030070867354348272609626748984785435570978168722164442791264051967174489217645810356165305601773677320294692414778777959298160648453111460254979566405630227643516981016921591878070143998197257345899067754062184720116309735288389331083586950241110256556717788641373329746098836494505712014552320560723709425814654468555358279109071973410774449681301788053317694078977202225969972600143433354911768204622673440857126069252241641599839397837742567978957079623093851150235774103537322895227477292670808782349554893763510722033776639334900125696673807626267332567860140192636945918946243590977574467175710193899660487315633683545951529519537058859631458914408801260)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [2911879952429201818658513585728356540946081698778660914995263397056649,43390294390742134607146719725449933221559902268846769201893514,2911879952429545124600989351854914242056219768193239828897951379509446,2060145019929479674795865428168,2060145019929353439854069305545,2911879952429618684386950914520115442713522983034053528375816192413981,43390294390742134607184852618598768021336404012884064087462366,1600879927592746938692977714454766857816015124703128975717924997629839624454164991]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1232636039659266931303675000296279155342588458020031243106918291192004724310040324426441244556518974868841882852272083469156586183055410158789453867304382296602184748868118943712346087360807599579502649173081170427979388583589353989593986682232546077193480672346344664973728481102958103950531587649611341759563438182700627709270584342995179431245722751245097572709310364332182849907422706549515561502821135989459821454940046076989944133371848083152778203542969385527534091535105210980020349329889582581620161751666599844328955420490317344160180106013112972290667912427902936305890861812909433257295645650020188350661626037132946804988007214254241689744658318221409955787009786485767186917861916901744187531236818184590007515437568646767823067753184468410932651960194209485211129762460409498980292213819890729755161599974174465614898463122926435734573112710567053974261226976068835064014097779623632261834166544075874936818889151628302848146787537747890163927414181523740416890527149187737194284400809757776852353733900582956762471386298012712651011359639953192998024797036396292661808943498610010445454911623754541408762102425915222887390579163426450848607734886194973387942137806177585228466003348786731474868626551925971420468892988747348077796165813562081312082555955794239562646916669746872205339888729678221587152009713362508719319399573458668218663248939175970986877045528636178248991907031675581835975047624245516133411591471869262085399460486498628835974506007917288075180323845881598947117104293848296907488926229127447563305868277662861323818399835075820670221004268171970161192364211242277699869164846127373777012574680421134603284194111540503436018178795823363407651633627388635818964211509103919823949106553273761235614589951989588582363195378558220424637929325039135341403524544570192638941806213363875438386912773861205740210810374151067886027531556632344525985175923655370093144125507047658191218191138754404191733183226507675232368901807051669605377612072495613469933300441217943300070415531269781977304510109503019894573633161021068456287800164928952467405192026406592910827045421143923558550075135165282186722000920536592307902614600035348617444010198912870367928579470268498306130513816436188249215461701484177070590949547398578860193804039036621920634790646114959042108156438720828206981778242580326880059412204674608064658679896956623133208435960045316148915884786159584953401017134678416287633701100233684941510778656120144396856265791668562418788073279210915815686595198482411930349568495933122849875038599337924429376616345878295547714232346191619010386405834113954269047111657657406827203233278800446740105058010725501910368036441527532017800155645383780570244050339367944658903265578022921487553013186288605730962781526270650601744970172151747475259871645062504723784554430203188)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [285335421148453955318239749,30830520495764186554687263879352838,43390392548280981461085581566004545165910596316555970571555349,170159196122078928687156436324649292318,2367161403964789185943174795807,37782931523471180517921,2139316357764791407251603542587,23041728506159402168703226862948926,1072658424582349537143467203701044407620164,1822441188097977417226865103429,343781619839215616515892279149029761104471044211436760737244464315736640344654,1267796893830737765706001863292,684572081108208568358448640632414184955609111378775889509220143759,14929596681308932978015984126218898,76335589549566549297405889044357019713593262335067367876252311,5709671416650406979207696902906889940396298910,383169562539947320076581325029369636158389178385715876,7209705937645235200539655965732838219718335208565177927810944193541129105834348583249614335005359,25714074061438666035023766950991590508208366418155469040407229,233957190397697824917944151030761280192,696981374021416008849387202072283873694401,1328605927468720335677978780196831289594572,18824235340775347997534425465770707,23854066624078815167990500095565006586579811970659905786602953578530362078,265995558306801545015481098,2416724952245134518003498767115,162183666145517632632546749664694424333,355454095755520796573301910030807094495778306071873808623376421777,2074446389159606294991357841660612915418002,355454095755520796573614164029035545413777361111184849570239763352,19797771156016109621097509833823132,2911879952429226365529220354711871972662633522906086440446300168278975,696981374021534855929305049270319038747586,2911879952429226365529220354679201542368233968123920218615199719117800,1862084286231111481546499347434,2911879952429226365528489247015939824695215075546877504936898585580528,18824215495042599661584784279753717,183028065377536405091066736817634595344305842015959671927608374284049087159564958875931644,3773352469772203253893937124351]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 154956431600115950442674182536767472818217653609289864111243882706442871561180414426937138137776997895530554283173070744146424866197839178568850988317615821073932783705675990013017728966336402098472907631762512070154344836925199462562563491182035772218656562192008099081280712482612009953486988651339599406912719728695229408842987769253742871518338455296933275619156912764317451728769195345945312137879011169433085235365698116419903895490923777928609945823967453908534142252782097126007610699819025108631001767182873858860071306480210899138154215107355384374024028593931846748516234142398657594794728823615613523093652917163659017512405700784806828891174557877586675422845907818665212050152540886366952293096497058821374428133258202808845168443400479898999914938858935182874971158479637015229194524846804003185977352086133344422764699459784310845822839895101695654796868865785103374642780986670584524495363414673829172524066634730951058109780868565386750326446044203058343123720441004409034422481714760962642939845536472080814060285650300919955117828323621868653823254226602935361081443974610424488760668147254213615484839082338312483274947334561916907475687202899498315238088576866117235032583065468521112606166385072311192157495482184817256477157801696958686158513448359923039380109112190740102924323555427387672305290523254558026035907058964637227680196984164561834634797853709505093560676047145287167510337482924266706802887375795555108637286074793015387532291166329853518991630860546760551147640970281740396152623069059595692533045380894936113111910299462688854177708734662513801114834784969064864415054236611162225511471975721369005441274201534392188633212214434056127977261019699222680475971991065657838104061835321803913489581106856926312316334186751090043546101228606503771439089884616979594540738329257240921623746867610626181500261317270356083254956336786483282021765780211630223463805972673689355015759664600492065184529617510879814232287147318046016814255739880727435179646994385544762848179353691969863284000018190016575673755526429190465274693642200947441091808723002140370467105491323343199720295543802190512537549711663249812331885109312716242606424095625389733323593304145439824368671719919243613352858487660126224972862239861584978093542441486213880537840536403106668267450117482177407498935208204401525426144418363370081352699814034468853697890521343284675741951939225688134226129907783545573776185615496835839982581525946385872322124755434443643329699656212374167796351909951734416665382433653831799248982783994867637178369327096379925884464521351668116714533435466541647806850635170810701076159358167461276704428541058539491864970455233983321239800637353663075397325429760167657042749985270374299788923308804363475617597607751083623860405775761257014206182248690796747018969188088493909949848264859308061859242513315199598279621169626309698591853593564772353086515124531666213100984577059796)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2139398573428091102713608950807,2139382853850444941256790135867,17525824338733695121421126569841725,17526081856871222749514195301323838,85080734133473633892297085828121547889,78926798087284741428571858972036197441888242816134,19797771156017880778713777266513084,85080409327713050205361769213288437018,261155132445660990427256113,261158970233154638063097157,5296678777866330744761423531006414204823070835023141819819,3763491271455481050865130689964,34977260815278487688622,2535603466890064579184571405747,5709518950208928827360759429240411201628329397,696962762476675873783705716455694924305847,85080409585220295445897991634620667323,3114393152128977956695174794271791073339975011939404371410,1897351102822829369303867863920083766092770559221540860460577196657863307274671590,2179001756641630293380972434922,3451274719897636296343991350482904553174515923737860696454000369882603,35126762262324090000878,1862084285050087471287615641071,15497504150216197642629692290258416,18699788963978750590088020655528262629819212216269057945043889650143988926115708294653,34536232504480978458111]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 44306047231418522608232678476798515931624656763807707836714516697930990290048409065224998489007171638046058401782333098424495853762953459539620033289877022902830933450192457992724197839999624071059430200390138988884949249762632883494452176544558289227263179989412338188684756605641324280786057200860946774401780654251731486020555768789970708229731651265162730351545213106093614895001399859803758561985369845827146460921580317117028386197524312743091503659330051471527630041665740583007344078164806916277837680653225562152735358169996979626875249458004494817295994161590967033907886831625554953874971554150012203222706809379407804439179445826594868706050578350721998360659521446663041605785560222480526570895328287871985425860724770525118799738520950680226582794020627831717058204904462331164656310804071837421827678349241512556699267997848569629430642135383934562308451640476960270384014786066112346698067941352432406183579472725171168734864268847676937488059505945735264346847737750187267931345031806750897396663176890735574234278539668738030938709789229286542896182821160011580386895016396625636063446883264700364349860046654478352549715191919429464012515912534553832006169035272041896587588539144363764381746696335330742636932882084707046415705905169737981344937849917876603614402654431014035070021835708158299454664332106617473403092365245747254843407308124883814429482943409436692555001954978574938969214839478128571151575739978205379470001984308798082681193162672861115647401941028386346431008464741447050477299660274910684368347007890458409657357699937529582235948394136292822883884756569991083129203950067953348298834883229795423991915142134459539463336307364447902534887466863897351690209176891337865884988000476073811587960752780394656202055955615788729855891800362524247534479499431032679978553986600429417521068608823022747434694098849510600477047564696509663655946923184499910819684524302718935524598166221094563769991005697798394672440400786368970063424918560550501239367729246004670532939121849985578471099054126468261846960707508135980120169562691681966160165982762041460147151512174481151239277633907183020024928791359403768326782650394529200530095198125654400284489460097109308191484131785409004881375330550827140004211720034658455702900644446395950462553506099274668726822291801541823889544934482343163056596471745393540492219544414842890778470959587452379087223219408470440088143761864288716849203965310814856120349267365293117680435881177525916976827025923392066840406785726334956788738827291819698452880700682668782534807304169349023511177377256414903879523328982192078261851344895203264857008529643613339721466357057530212974293818739025252320930538716576530603701550865805474312690083779380069407761185747165468971794711233446019038258568537354028386647899748475706997970398980816760983537648078413580972588000690464556855941345245)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3289475542161956329125579895937813429339625215440843487904751539607053,5397422868256819770357688302587926526751823375,32468539656637070857760,20771663601974991489778396503758369,2178924385389571278280120096295,11196161130149509547426120221242460339930945080,1393921536620168840063261458843944339658311,104453505076916214085081918409007693660379753341746954178663297270984028347444701497069135392086840939,19481311094466365249132,1465890276201089980684429842029,40640852871619103051616832219406006203455648708587413039426705831609521780,84415795379338193840325076679113234039,2476162995254988474420257281658,2416739460829880829690985600635,5983572038788865088123161797606243761160524830465726404229,1198462580962195445604309554823,2416720112407803767952223393427,19797969265108021131307258585831063,1862084279737208899713297307288,2535528505666423584736448108185,20771534832029731627527569276622491,5296681771021683998450600012152951607770695090372989834913,2139382853850444941243904972452,2030448966096610019133438318246,309521021829408666232444585,170158709324407545182366215014141843116,2416697142818636353835506489005,170160169955086836293912956040779617989,11419310148911515955226479741719239709822768840,355453291673497454287719769864324252557714670623807938638748211040,1128483881385618805554069287883048730539691548084819824,355453291648950586504935446262550910702630680799148304707212171257,696978715322243508581787191930305257691132,472702687567899035242682367]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 51359608561226213831326725473105213832249961138699473028480509386237717398802899098642262575125272335415426216394907877070191315115044415312577964819788734013721234178716393047309874368875114990687028929945964528203137064184909461353907986974754231886976760743935345889801914560407375662598884313679975480442736193142893782000839364314436828957428881551528395441834225547601044814690314384971157212374146134596112858028773173861176918124757486594066015839782090035259343810799109650498876944154149384287929170343156217872763234452817331977641059725601432531328096611272901464650571540896744365189974925890326980855103723360528007657373708165714765898877826828319512526669232924479145993155640951414222077774525468647472505256819251909071232481820918860941281063705292253992967471215980532477403127373009682317207205798430612406389677741475923527245482909141683540753741172915531614154409386772500242796082113593944475683717629780932566605599839533643976757985523361765510173621590035028391437186458766854890707569015878843336857651630452178184697545297126584899327812809198111342993033302843487994416110500537197539468603518316735400058193264382277031180670345019191227263760750399948767800705834651615042396935789104101801081190205032025279068469136826702312061592605386266433666183962092702437440308668105433507095508811958365965927388022223804764509955969706871047714421281076549266974981229249849223287729669338115351860236748977026838870985506160852101680836640805052056971631919464645427752851115161523229163248906973174894575006055326164655878798175904358777232980811168979748935639189560291061213191400949003099763487465306315982290401236609928601922139662619270826078407965784421822653166400213270897693670232947812593092604362569843020932550307977538663632475184827332584415424636868847580667973855331034485449983694493656731833991220938290519683343594388901485959463063817866528251336889670412147964687370212101826544427088898731142072528081451229083039758819824858268937442518140165391680419752305635948295560525074933994104367470318561976339253398637810243830738714399619633112273774396611715400816158558932057836372267902534056322359379936841673346402408832678560933156888854434557682664014359115504194073597734434404262874921964175600386673101208486283537268755265795455783646105468478983626595235213779706727181963327997721951729355002020053743069994876564722342980538038255080941234427066034215976695576073532491301863340377344443149602661229484558291175858216115794897656954075575396122556831405799242544800780682298414442446003716508971302497484571748360940581184117171715798881227691748551343765840440380838215139618792587871749773966954457566488693778616062118306452409510778658155025837419232016872194544117745604498909255254133511169105580213575896231142411831327287121364742539603905706878550545127140235814460653167423989313357095469767348221501435630)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [380174944614560638774938859193184476283526452909070345,2535528504486444453575875581968,8043183178487154698203378529879442507651454237237683443752,17525824338742845138919611322619975,2139382853850480939254598359255,5296666795744755630374826064685747982464386596861852670254,5296666796110532496686574367647234388555804940774171367733,43390956515628986330046158847515512896224364717746570842495286,355454497490034854476224049210507147720705184851283723400857672191]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2433842911136428013025072674543164344325045287636214650224214030012132074230290030913240811281342725391077398515045106675535318090185254251638432257249783842872070423739035517234000920475611741394642952515239143844532448041760568368557485602877880468099257017631452792900668232522271724772597738432981514741867684410813598630319562348131022944373939422744094819258200591894520381295369200061383828280486314695605370938680247809459492568539546239732479526864729111543399334948032253034217910457119624017662958686472753514046013714495553874514022582695962367611509449663485841864010606283455442289092807264345463880435269001217138324190316805556680033639141985242710606394966580106796986316653359537166807322724450937869686073952066036705632242882536120470315284586865633930369820683944648567871984863623837741693950404227965837116805343078500846974718328528444894773447137470732389729188822740903112086897909870501008549035698574057499834736906962566240550582278520950346832246651396930033575989889002401446115779502786609634387619299174837918113696103678350635358059764670026567432489140319165452040241177074805652963997133815823493482399660842699320731677040503363862725745808117544428222946251867529230283009164950172508655391477480288528213173308562742181965842290728723467596441957100023687186209706754968578657360909181328714995827376132997508675241267431376695335530969799208405727487265402136336315880503793530867129982491269683221855308784938068913358106745487353095729048367035928313525702806536478015648419928417840485658653300226391629345122260757925279313622699512220568893935967825544572938132140004414320154771815512416444253754783020581320597067499378585939361302704495482881495573683124867023859029024847607191643459113109379990244383787770018878055942287885264885710010462423846192875900806955884547924624393227924862365155867980377155190473886873540698928643687478308590928034710183823204914266146168044424473694939850466674247643688676751152101044124904400178967365339559833036086239406274485671992233841781058119399169101573955613867612997277024238574936768727500446471495382214821910378333131514406559876006770529052709597465326893665301039147152359023086032466087486734099205398282050876094262735739489793596355253481947037521017881359162301220186820654752741690952187970527645465415152059846014923930463183559999818162870786756802752177475375839782456683588722148083340256631098035461614129645474682488455647685207693742534260852338834456395570056450979270875580649084317922885065656482029814083625033155885106505357223241703049681450444130635272916585337834005890303572320093894774152063598489345031624971754791613118224953576536783153442922353993757367399877771139083037019679409817916167238697428606587089454454248199639780332033717709596980414901319240941)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20284588605422479766244762825153054,646565770964935990035989509849334470515665592782051983,3496039392091609289092491401874,20771663611645807696890254180506260,34536322565478410050197,213351479155282400882130539420792576677,309521022117447692461955751,116928070857639294660488827388673504237368982330036,114735818401642940202004144123420982787905436867255,3783299521305050712449117706936,16815796420507129761327132400077749313593825982,20771376264471721525833966216174282,696978713618273499355357021874203723979467,85080896432359708217188662077546977999,28041825482103433353942,3763491271455571158033459763940,31878207810898504997605,16771488995222497312867021495400051543255079658,355453291771580165347225482629393189660643122222942730534370040641,265995560090341356329392963,309521021829217316310244164,114735818401642940202004181603220533939775837395817,355453291771577168903136591465044013475149473407482615559002151905,7209477790113087520634072210389209279015811238838423693522275602895979867192423763600257031756799]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 66818383228587877971403167762601225430625895998277498838861720964923655185046351322479327252524855655890356858546369519333432390166432363016551835368309772773890678181068822077191679949403490665858931820883004887000142061114808533480156864791005289322088276173157997047845831799752280256937824467843667731273525784063197637165110906719418685647324643049432150072205563022451768047774944312570092198298705115736369260747423829323436496341705920572313429505297706056440058793202920880709166573032619006981382861002711957207905647681647098285288320708189134480745340328375854185351891157007907179027271961971397938735821297383317087888501016366535556513625046325448952937229127987791897801713598642260359047240848547224340733549250854837179151428087299052822352048324702120701239139236475253988005473612729335154017139723036331738231390801612800126083389438528405500097581726952277331283232735111541407798891656816851850985265706266050569284373363930320326075449055007169289494986270940540321807229203760249218113867343432673081499104671407721952971487737276996019058497060116848140515506859445187319430880621575648017508784369727739367817943781808097285861242520374318265213210353448416058781246970951518966020277035401741012523657673992826596237804384088542084976679747992869412338805552272998933574398278365794357367318247285310408100581856514254493797272382605632644363058792111889462863958118238994842537411695945387754397253191130328997534662366913610791719976544311359269970702837237691144349098240556816835900386651634969644904588882936221632316616320446270891050209435817610540653723773741891876686616625141915279180315305980833624773072958361196342228449569598129569616212892809319511383611668593939280989881166844183544999825148629702025134153274519642726309312991951812494221234955174620658762660516474674976794916676207963240839781453130141166328255163680146444823275818320535155962840998127938228626807861333398395000866197512375627053303849958513723181105338547395445660125429818949163522347151769107864398875388952616657651932763065599279063918647272846091637603939140081310956104662347195540514047225079992041183900719933624887296509380829727574140883156786611511641464208877385139125405637989584583914969451839014865411334935068069051734703048463119929736767688653595846325486422443038248624771426913373558559091011578132413427996219788827794789284190801038581433500270114845308255107685870369042643860271381011042314663127202167560801406591486686544229315239539193945288616172422433591432308520300752575630369425014159893139909883731772060537613179237689769188111804912884876454387777066251373468833945333349666886731663757189591767498282122214463632303182060350756193130237895730317851060038919346154536188533921639967349437743614752004332254138083184573250059691951239925692057907021606054015820426053193451659355730863308925059130418389)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [5296666795744755630362862931554417945412794709828402568491,5296666795744755630372832222692070608655030886271432154412,5296666795744755630372833277387278356182785925129340869933,5296666795744755630372832790609447868542695750395310005551,5296666795744755630364856854717361113417553983121767161136,5296666802321914455342910553068318708499782337476807515441,5296834439483879272325738046065417789339122877561204530482,5296834441676131728322092423370945038413547407045103344947,5296870339808938980868718324384803156144395211613256441140,5296666795744755630374826551473481990418741799396567047477,5296666795744755630374826064646120602728036714371231145270,5296870339808938980868718324444230324282541045237747440954,5296834421945458210941329476404652153814818971182906367291,5296870340906224896623197990032412256652429970630139600191,5296834421944699936598600550626354320772868101025338383680,5296870339808938980868718324503651446168239298432905403713,4305962470803561794,2972677039846907203,14168612792238378769735,362054395087407546198940019427272195329562411634216853619481926984,401550521955361686617910882630797265313117827155011962635416657225,31879504871771583700299,14759124775379198205263,14758908595999746710869,355466951358029411994754474888568992208191055455824286275860585814,295010370146838464036625751,355464742529311462121826403048062061282865416311586919810232114520,37783183533699854130521,454573966497074688226549082,19797771170523219240293682090040667,19797810808782992764737469364362589,454574852319145377717312862,2911986921274720660449928321190451584913706536563401689791264781917539,5122745321457077002931600590321017772465238773029671507062147080412516,3451235228192251186328684263086481557802855154812426288043881123700072,309521317301383885305699690,215211523379097668630273389,421292558317308364396626872812432855442597374011102666799123160430,268403669200385184256384367,625335122223658416430435808640549754474393148340496588988748029296,372367009952535209028410737,3763488853161210035821708500338,2297844012811094458693144173939,3723878398533908750318340201844,3644646609242095470455102659957,1267801729533547841065360973174,25070326067007295435862680506359159,23123214749892437849155330336513400,233957190387813648154716796426132610425,318452100224159974536754956371607246491927441775944208754613772389925647441274,35049202246809978369700637818117499,26043852017422370636793523790077308,10385831803402543199727897004531069,10385792185695836846416494389255550,80427462354880965071798862055761141119,249905249039367588420074943899864194432,80427462463834197409725178481660714369,80427462394501091991190860925938228610,249922448552422044208484159472370605443,2047282288028295515052686263865405689585028,8385886066379031834405316965822379625117539717,5296678777866330744761423612284606633069817778429216578952,421292557924989505935003975569071962151617501152317154509883334057,295005646213179890418638260,111947931061,873017064447414,3891376191272148407,43391471505966445746791103498844409432396829486891418463133113,355464140172786055713960843798083693742462581131202085710167432636,303472260372298475667938750,411420335423185428516075329971704046468565805049555966770720955840,17525824261362442666084859388648897,2139382852078620730660580253122,286547592640418585009413572,22798696191397717548096695399407046,343781619353898729098770801223775436078803813774017868541715507477548865052104,9817855000187427831535869195476426,10385792160306032874743317551570380,1600825647511033851188046998818407032707323089333623268555283684077658704290405837,295005056259649692946292175,2416686261895964027211686239697,309521317301386068491066834,3289468947689074465899380104392236983482615597613832181441025370381779,12750134209066995124667441348393223322063509573724372972822761025660908132481414180054564910292443,265991426019929860462763485,2535528504484715058118114893278,130084529629554368532616076479283733368514079251938,162183341349698050092445177477407366629,12549803899241844083828246096528766372618524448774754436647415230584692044607037930084128411246073,295005647204031172940553724,3963452329937707124045632870705638372622262419809758725975268702001258210039296854947320226502028593501199870,1862040757964854834304481123839]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 159367845074338773750727341581800003066270716335746679482620563817621412757515547940301869781744793892696786359976078643247108433404151581630586830996219161468006369963877235559089528818862738486943149658168263754413868532192450343333292939517440359828087989671957146896064890720675253578168539241333350794189256392729041693655425123556831966976896560613954258161616963476488124752275222886954221490983506356629557181364650191315674650169510692587172030599289913646946858744698925996965384127775775484392629199088345445626474650943885266031979550091500226996868384105029911735583596340174382231163646457474787190770202314885833167294372523056913968010497483180438191527693051878788697200130067764831265163135072387684720159676384954531790537539724312685859725447754243947532096775947400055168551851459408888307962671847887578428701523169780526038794028142885813292458052429532130597639805722620954613135711237382564301558836352419605512745600949608657105845619631465955846390288825414876734589751812039043524688082953016802068413880441211607564988571920083831777757293232657908522170992991982121073599951382871777776130491330667045181615896845209046548442593570974945531612402635204639596242778930589617497597549909217506686419147563178606821381125765313778330652669733054578641583186483796106351641126704879912476243876587251440275129713734152605958079152716593221324058117761207733477666397372345995659316486324407656957562711198705194380244043226624978470042859286650759314094353555073255129474843904657919728641515226112869884974798072167014139899582626311037393143254785260486508328376511136902419744631721266938058012684105518018723974378564018378697575389521948698609976544260620545480307009237134964328905785532593979540088032561075240028879504037340712725265907090246858236875093776886336796344628909826992615070053931364112804480872642268704191935972732835420950046755169346143762405382118197007071944123375291334891483551163049304912143053048421205056160928736350803797619589235088609632127960354689107017755423175992042532649762190304920506889921686041259145314570875088780285675305515801093527471871528549844492889678137849599058125693481208893281275827238083289417837743007006497303583803544301461390637075437871909946625066034026742380105745793309689974779873915810505553940543624581217935156799495532148351634516686489408700021569298755001530382805317314942656811215349918922791507193486159322227306214458526696124581974799040118194730401441583838288667354292829354476466877470928780156750040864374942686812372800172920288660341900638476103974808000748255822889115093877252555973563021404829003082502842441138714160263389219800326161195779893004981685936773182400190999057354845500022889383956007404554826730594797137058853563431847424532272336334369962808627150051493426884799816224628107011007141701410794529241052197694250316604252449896784644854247610766442018086955915270223856674460017938011045084443380322690063792064563665991870222428024402764131661863468296076971747678206101752245368054525007239957614480108040743682725833261890549429089235231034175641470763917773335205828579285629483991318387716785298)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2535528504485291532071268736604,2535528504485832034396907986529,236615970838519643366243419429390409320,223678138060719571755392617,1344958095141238919487567035523473047608940,127327863077468001884521032819762141257758559062823968288706847233381651513265885550894758,195413176621743550236829139495917036667575966561469574920169532813891428572877,282920816586862700989275854,355453292065819309193476176122570772345792046534845564196860616468,2139407028233919880201621888789,294999743326995349807456023,151133585647605209122004819,33832327020620519832999479015530326,355454095755568687058954001734042613181336277239428974785285218189,3451274719897636296343991350482900565084791245234380029174081766186917,33945450215193973841856,3138931043735151666216069000973023416269466552092941279183,14814599422349869873560776271004330601604574750587029772003667868406961002963808706559]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 52335355530093006309133688211699147032320765721282224443419619201279231818616151663087299702584942727872692302546550955178206353411683462715858502785399316071929079142435928831154228081577867691972169403598052622411832023053144890170446735959409498923607308831968974513151286091415669841266072409981795655117241905406680971986269186223026123094928952333124284450467433446857377778187142467574926830776603264552494060415015004892214326722046009692918098348500971472057710901293354434573004125943851435707644739443602586374782713974170306923197242911811046844586013547228152854698343310480378743427726154415312805526377267758009316515097083343824980273523225785717766966928762220832509648995934093346419618860027574028442757724656315350442876550062480739435208972178327323045860728439309476052036926276303572663883570516521717222747757643241518590464729524229953082492624284593197971417890983395145958902065969388070955830003654815384816900830979851408481068454780518799763167117331685057379571782989762955728233938691189846984244511183683626201600089948972553802765817564176077379679813897250987733128164300742339827468473556904325048025439824594918298500126391783873783272635664436844166661904731833265902484263490474146713796736980566134346047548115391547182973449351372972920227459937302286657056749449227152875593813677290057105383989787845414403859855439516466685005673669436921452456203079670006832227571350866148462246572706511911068643951365098500788687302266702359950394818005454449824117844079273381185430877612754079516275205871407239562224019414624000553367849861923028676961830382515513033534786924208673406604234810706927926402576429054241958058155272571169965590520217847689959076654803986707481952737433449438059482728194474883297702105247893493401394303180299912539946518561655419345669014025671058331483595682738256582571780859791022042531576984084254621943635499750846613236641794662485682457365571902133741552659100707397282607784455215869180936721421890321518532212191738364742596445977952792405497313345244424824760954455439455792134748089266967577728231534963433143127517380725220760742047268533969874433709174121826812503157167616566616758669692973531735114811506434361300562994531061567802523442373434782020416125824343856147713263870254432474792406364401291302618369882876469355652197339579210837872767477956222054872617716095473488527737604889425136186993683808986707638365775179218949806247506333424277082701243544565301229555201121235504262830794438816840685553972429467160951245504398659888666747539567871188097825926522254903799979731518800922221464819083491161144401801770663145858176030897911342706418863875731998376920944272587750081226476116690966786065579122446388273508182869048454556453060712847351835780368653915440013843095693862072229260858560999762690332529894780220255496702541)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [43390294441627967864948120455284829669020321630003570487222277,28272465020074370560210147372174484195717133068774032981217003244974399496,20771326821823550584432209018413127,3451228626686930844301689989675246256352495752203381413768163944980629,250569619281835963202543885219523256518,295009041476857592047624547,227296355059295987581739371,43390294390741038391715752717596507089250133001312079488115162,355454095755517800129480769358329556884047011813377440932604043754,355453291673497454287987455033944575442622077264384900662745522673,1832367668261582994059498643956,5983527148766074469449335714557969865221247731372122759678,255079724001448253608718331886981958428285464424170051170636587519]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 52369939451873306711928830640419325778674417177737789862087465484659129922729224707059863344275498293393932264582269330281046601021889447070783617288413130378877984145931420472263145878548038046092179932377470147241720182209881260346051520190763584646706918908336852490686453878731020619060297161765947172136945246287776197542642041402656313678481695561190357176129518131912524208271909419892759631163900228024586063191425386240434354984576782390396590854213368912909143961753829805741131401113641809023697742871004215111413541012770203023513228525120264572572867036617222710596628192167409837125557365800024967233427392455498389086177421276529652334828702209883150326642071387390555594401333494175265868061933986050413179339933551675478568880519669055956540646731577354373878629404726073881179091504379174774837542523866256802716835949848155962204567035874057489948620163866835206271322469942617192752698821099855008102339660456865822086812518661544482662796039585110930052524662748223283537913618196125431556031281636488088636585716700624811174443643592723952948207647382317717762708564960977110952458180268964668057634800688340865263550490159796194810829329542127811283555209899816403982502263020332520585945660464464417982214422221430127089930288107209637298174659684518703029718201339398550122361077291910512949817372663362730833229139522910082924936112954853918734982615477611523418039536855522536793431702918283292094622732952133714129919690109749507002579977909474369141270892636838148975356360180178123782332249523021976030819075892057097251149915874449910448620292771628867454181166841530873167641011463685356079275938977384490610513694148987671497033393061355856178664719163715790282176534658007741966803415034153111070846733853106264043261921451878493873652718470781647891933367270178985848147775407974779934451210836317175762537385862387171141097923523776070728292332202470832328224826101932118390399190125542692220178672151102070322468620429081578338974109359249433836010607968385552555932067510872408964898532406586084451759650753212047986752665299138558130922506498509714800262771825727727377099660758229698484985163813628232080011358576410636238555185449049876604699360865021687501737980377297035914387967389148068935221061062689893485893122228558593563169821489203712884707877271287413771268698779514457434137958386487272992077374512425040355709486224376719862439754900471958805954222600124856741825179801563912871677880048612564749182183959909638940605924585163839589309982599275970856130303431995308825021827402527054468214661162812891369447426202666205371253810393420438625244571308333748180521602710746900232369206101924758155369930431801254639540730853842430605584994877309936649750380553658238251224648268053450375302157061045946859308255466270307940959018622327338071125034578924697043993161760)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [696982702843496172789981111226475985134191,5296666795744755663051237885026707506469899632031641526965,18599235318813125455797792127129466559501853369,10304702164987346168193954175967932,2911883244242423028286415050203289792530035775079828465685717728781084,199041507834211785981409936098377965154316793470679668122506211988269432988457,23854161010220022024410235294987749612005934039283118387629347977300173636,309521906732505307332436806,28640030157249989430477396732699466,23854161018452767580363415467106268638355075122627941150791273451792524183,31568852410088599982118109680451518785504918585893273324547222680736761268389692445694019311928150020564022446512650233996287]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 529568814153191203309601704581258778191043152841202899051533158253062785326353277743752749174824164338533944587381830873772258089978289878956551754781428132112641704913874883218906297896684698551781731620206636326789790142119552959890078949788969814164766540730868837473878705854642653572416220210310655702124505750764758287202753520826832558614234381571464127382578323886079646915159316215986625091788707290864703489232429001481751512982650606031189275738755924037398091995640567105733630573644924060919619909569218176699649532821818896894673963406759312818136835740767989445421609392630337910500487852643930029971411185778811250335185466819795870306356473898182963143352979736648613297169541865339429972851157314835201947804715998664974208398845771504881905918644742330160984890861813000845965892185970086984486615268537679528771538591665612185425467242785989552321062787653092016217023249725810659399113091209346179702924915053488267202317351799118464897841453275596341748566239173188935204250928757444887394280765807865761908343974489153011230713557856344393780711459623752775871745439679605211712184887319069243442492008066387206595357557572033971618870483420591222229311796340540908410011372254714537900683161872071103499065127012873390905561479379960086020001060171725886680859449215094579360305361271535614577738127201884455346490367457464984069429384415184204843431014653045226959076604298993156322110182894158865527146463449497614197066401847644256160415626196162919450340873103984778110384375619143053351853970804593983882176790489493131823232256830125639083625001215737599986284918326539417479137340530606743058071297678159413562643932279004771172221730787754378847323688886090072064765500296134476725146937733904631829308601215465616666902934650242678681433133912708742901460720565419228714482516728710396369378287417887620375298302107655725238560186817212718901063729019026338209807284573023468365719899845883365300592909898836498613123405117681409224828360725141547749473550483595483230710376747975648626456024763832531214492378532112822193477768163638689381062130732761690342010857134248036789450951998034860887539821982090200801453485216935582944001683444445341330005842106302185228313019000171109306969711448337154112730341076635220585943031870863444597852625603038381300536404910231337951457718954465314282881945269692439467026937875536993695215684217574272378325259347048711084212932937888362338666131830474414643292955292399524364737974411144574027461923598530101388167588627016995802916090786309768483376251927187619958150378443847975962329211666870904791236211361432337231489936484385866316131238789922300468979688877520145369664058201697488569945275796669388589410525093159697144256101677119531312761199931567209153888837922411487502958730455217217003818352569405)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [302259497341694917129954377,22555297330317785386538161901495371,309521022099574049157309534,268400128506448524370339043,3289468948291676232491020826580481882167287755436972242785862936585499,646565770964935990034529126822134320576220087925761498,43390294393737482212856417220252931845057108502099736353990115,43390392548281347237990010257450449832855244257964524983969255,43390417068210001092173627047859941052426299042788834688525802,355465946923597206626584064677651391293953794147849531388084774382,340163116565232597991710597272651103360640507401865942973335610630186442319343,855652491278947357108202319186908765704614604661319995137753505980296806427317557679460761228422313829880,209386196492226395877623817690971196621222900315007651772180138575641552754915402521404927]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 453665483643733482303030092381978532729563111377379215939600768156685631215900966552169865275730591614386436031364603211586293442156400649965584821602971275949377061497274234268967591862350763933830731433644280368927475942533838319508041928783448558786049082008662387131967163370246031312514935024714035783028745823364564989193760072766847536425652535265002512963687758895309643572359906809835813593244622970428786386482294707556674483344471697018261919297527420876659002891080163582320919387475503380492718572536927626069437738929055979640166396499411670797427424035684875521832487127009739444440723294618781951936004668992411357784190676233707063768812361285930527542709232847413567715137208075304986491571257422611890010005044025914873596420508012956560677385998042289751999785923474092170917710479688544918704897059053510008865064748663599996912579569414083668074654968811713063717649595734122162856905191130223809462196475064814749457432882884401592456516718130589291319639804208359663319836784620131624018363747293323853490074057713103480364632169781504376675072028151057955411313952473895441929214220951010202439007474971624469411764897006227271270656553917804831094941124715498965071727943070156171060357104350794780179471523887861015167313769212311076029446313496059483866912215820492875342542594586299297037508302951569630159964621226480893949497689390024036965855676625441053837563661492626355686261654895574710209353868177612739383688106259944095255951443609429566933326543152917171614176722545652000164974292232130214244198846285086702700582320872539223349617746178895577934028990792909744358193024856058515054442313359983430711718063438871075816008571910581942518029289362114085493810438254745437575532351804356346722664620094939033734187192510854050856474340841681067792273096397030908845821591017574906739201770497559770118501554602540122155187284366366575257709501858065034666138478411729492765549850118569258672969196651594611514190099814792249926323498153789626187176224575835535736843624929688692011919443882624449606808519157532438219381427779591778398043483495942213719154951935248763962950441245146967320586885260573998750292982804589725960775860951729531412887104857112397376984354108309201133300619459030724495178032354305274941838547300805092401681745342656754351029294995412133876912170137527513005107954548615210159776318688076487066335463049862639035629046606035455845240423086954272638534795492879857209355052264722858835288921305948774227302495539200601184140765707642872182694344383666685785300036577068206488261858296462419750503679572414164723139533897260506205221371090455212182264823024688759686647729464948841418811115143547260919277706998080747082709388067403290616265823379815832710199629625912768583062560985210345762814784164354725759121426039810024730864286151114066030923862797017)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [227305209928726561501767345,5296666796110532496686574367647229551229194989372522522427,2139382853850444941245515851595,43390956518622508218494941696946642863467496127526345339234140,51427314095065555148087548378448209690077992261932992222619586,2198811229291168968606778943427,2911977045032666970114619105355677915880890435620803758857579862845410,2911977045032642438203843676019557585348923103296788157961798508767226,2416720111818588825905353484283,43391839340814117799161383608724426820820243602687941635368958,112545974687454249886199406727888505865928408983551]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1106346016718097005503023118931879959631578604912315760430533061122690220009395031437086868823149056395995965165045540002835435886381196624076458329488736309073354051446792455351124645995811138764557147930771832304227797832133323099243880266686721894174605164215984218254280164007108204100551667254981613409877779873957669490549934329013242664666610956613437684769952017355566697301610433604640323805111435368789930881308992529901739102938320419678874898391113544590088957038218043553757352480523034481008354924656357318170199050039737036406856119280635447675660572831753639236532967632487938491947612763358909143507592480331783652066022039740549777186755139657756894454866769992466124097838932350506122178269591717895707303188774438343880010122507767232040250534499280500781694202363489680176450115045804408340428676299759628017982428931958192207723781939962240494560766577747048934415360689274473831110563179078198739719415150728848569918118929806926749602066760228470018260333197333193554305318063911876577462709638168351031523977482890009346118041419512726930172990310146717979535142384371385685269716371296315799402857684201848451532619916048787462043947581399040035658108634181762665147755549807465633287037135494985878858168025447985318594111131852876816919517915716997895499244444094380829487548333670248769160584033713327784280563735693817937569452470425533341724362465031656710811011242844964413304578169469153727831453632286749295683183834298198236470550766753510350391992073533851628111310678215709560625180297480282877513831891403007899030972427282402380073195290868813215655157709952085988258731029400381851032728399164761325753633653332761993355284684842297637615292664785746139421810669649546431093547575876399155024956514550720269307319159397286444573667817150214878528677934263670942587305270513472023193568493755587869527259950756439855245812516534689113340610090375399924265389156973004471215149868206010509049612799928022423214914148477486380660333039937205323123725287672686939654802685553093857559447683263504894468555833289473892779209696295200481428244325998495268687944347728425376566787822857601939433252307575188256319385500628369858880281152619247817057438919675358917458518843117252346391650481876396060993777659132839902527542201287851111226756609036285573839874422880907215073765892614783550455983094156638592882802368077177225806602243391807858238599183167810971599876612746485190720652665679152367199847477159517025092067203963309441834611629357904100709444452321558343296113428474101775576162182152012611505668518885677771003451462988422133021121098337279128500555714049929202791059025314869635869988680176564995141317494895778202259165964669071824511114333153595240650748024818269120620582245494249189303866997974225423966910676139877641655073896194904219549248272351101)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [227305210361142496621651991,5296681771021683998450600012152946770444085138971340990625,295010370146834062768892070,5296666795744755663051239345409729869293229126134848973126,5296666801956539046010186040461968882094327067996252694876,6277748301157645699825825412717510913246261158655167719838,5296855374032172712422835918652116141406291949262525852105,52911930940733507220428176793435695562684352950802359749294792871352806687469852639710935217932935448660778576383]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 46729824070913362234713578228428778465890353418559690342207396781553966594857695973287128071826592847091436131126724277776575540691067851345960796152041498299883166830928659633732389402935685363835659078198802751435530627190544914275672403648436288091165746792954436400304119402909863230352388362123669057505408969665981511406349158764429145570796495030345719727328350122651731800865488038285859555222979735099410505110799612295137059825222145462461249110806976906080179194913821192887594139450393169267448045977159424220009609521489680322010375422802730000058929338392144013847603122470310325263156636391815144031787020708167151235108018316793295895822481656641249999436979974655965854702504337729381333273911136012536073517280369753203945063648965582444686950482309995876686472479834122974340524762088314575899104541368399093490979520506749850958694401262891516984954172521890559933565241265739107704107952163984966763618162563367100948034034243564622264001113360600707513852732960900119829646323627400309682793304761060298634688155543023968577838677738236365694266565172161801343517756555472034185388615805836584463090241430554169533383903294452012437706972675948756982214422256603387885500811669796531430744855316958678765234767472323025992359354225730515930248739644518162394846510832604666808278337621020811296234436295442225706935388558554167607369204644085315746472503617543807823222900014825569131626015334750560481217272325096165200071565621939271979937314946918430121653203945694794382273913777529484713798370491753311418831698841178212587524506519700000149464411469945196501950077638195735719721178623819418071167611677924484738144323730658228579195118376747297249072383508708459379208690188962775645316093630859990591720506917691878046241040456548959336596074917831301041222289093912847852992427482118680500240322469418694092444795081599780321328002422758157347646054120615739082605904042313244619124878110576103554132236852688301378831508242396205546913294438713270371420239782537370396042391924829536624887213765981512984641047353915536237406689365924114062564909777231300699269005662680223422859347631701232508940132675355544737867163328589648186397520217659037897280772471001616326472452215560186854489469189054330938994647565917341989909617875686584501649453886307219652483714410643840242862861512382057600605962839799645263394505612445796295579909807438946681941100993478161739042512273369905307066158115706399138144239734738655641363355253660616766423581934329341711948795324156936390327880413682239429829751570162645043215449303167386244965549427747625376959684947169702090607434856977865577346929480811868027559096296180751877211461803729249646658775484601932964250350304683736606610647719947407707093252755567895866888484085986324786895556288950527963149327951583526744)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [646565770964935990035989509844497143905714191133207069,2911879952429250885457874208900923976184629981814904918997116542675511,2297877871588480788506247719482,261158969836807070031833660,2436534405707068896059181263460,295012731402225464567687782,12667324224241945682103595378206967505166166631,253896265442083553451731586,295010368489570968790264451,2139382852078620761446905834173,23854161016807263023042211983203585651101302919949120586739020245202266848,646588790775411708059428034456676486643428032197585847,23854161010220223112369078104597323518064192523834742196984080830726040556,23854161016807263047589079400612592481605502531982557368533605443266833394,12008543421196725100011542805441530,8043201157883062674959075046253826187365253021210115337215]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 47887893295008178845791683344315616659091122637385521868972875484985372356684447515851642430794714624405565115502674402312803517836533861741215274437037324772827876186171761726330765504620443414404097536076004114352212952869723397900609485094329618036413540649624156771033341463802413074146567262507859146760924956626722482703940098288722870728761859928357002211406034786685518060878813249459997907824507462269078061015582592231699092283942434875356263726689806536203295943627101315183617633952276935277191843616384272668275049978170391330128792475759791270260762116322863936892605395613850571727753184953438362574118020942664805658147162981653190874336870645918090349442006722678455455801058051357566281450792111278319151987075757117868795841573383887340978094418703921692460674227379082929082502418342669931896669850103065819332271825364073247889128852644256573585966045658368116454823218698439908902055631802668106842149300044477263530595423130474920600037758162234639975157156595734713492961794640146871176682688849430943107974657059414985262501786635535066757658036899284539366975835955841770355651213391190285336488173283201877732829328294318675133914028420633729075924026295783813375790404248192883484858508683703053464666759057902355712095379580307218398638407685984920798285756442962868084523991421232507865942462438172297869267147083033250792137958641868469305577024956956469200892046031717446887940886486844190517348852192009895669245798416909718866564415633074154874046893420254145755579957022047213198989009784723244246798194320509399334531651209220651044936580178049582475758736730492805839027717746742622670151634486063511293040372104978575270088238843114538579558935132136371550843434708562789615152828765128728599567161388223905190000882345658593248734744323160990406773014252270699677031017378299732964711388278580215629821842570027579254403322072538057115836060171799957523677487609457846097135075367967648192680500475929882104844329311491439430842800864188691334654414292297909197168131610440907060868500051245184836585214211629255666928539942965497995292903806700962920691618918113212900832555021903379547550870248029766338656809212568109736471104755954063826726251653739665755496404488317592991109109259170016298298174415205033192080208303352795069730130798131162347626366696382411920685092947482374951856620644094917486998437102423598209501595547676435745046001932628122329009015545724910059221315261424504591172101386630986251142447032378180001033131547038944726686003200726865628247418050839761824648312706591694343380589509103654939756213517021102209863346301634377089892336970016755446532057950790518080848149371412972889502771003125795369392238258600756141548211889546068493599931066407707149517292796853017333046067372983881664838068699068286233663907790065328860963823975642976887665188064208500262007036729777000214503615894064863024)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2416724938961929592845931703352,49016907016695679311973980059645600713062482691121113215429695,646565770964935990035015954183521863725364723071479134,365345402976140336230168461409970466641895426428419041188043189607,646567233626261077241384530105393921468888107192577497,646567599001670409967114081026602100539643021175713251,13478866294414289552107497627018891838799273354184084531198402331411563965696940076543]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 379623026047217296188148604426244641063569663738275608642044727123414534137574765836059325672450565772301425948012128507333861375502663229666429038531642679334449021086794758811769843027783467953531768127305068801955741431902633239394957917743678427277728868156430180028777899335897452451668019999042715982206978094856319305269609584394253457216061968009855085482592365680106360205417022150306720514839094089224948455098904830766035934313592793257251356253960699447371539914033147578321354680441985192740036656016730576846823635564238973251431317966044250330517312102572356144205095924206205192631892482304263876901615704761798427964017980865959560741063525502646690599259102597631068813544052601035117083296515626357477118684053515713220082021146463765929522925892060061412750000992324637408127569796677080800505778376932040936320664552585460859457583423449190323092268375138283045405397955371038410482901638104058399975664780265089469141664255394747630420027792549834422393188442607973267589229925089791973267872521682690860015755865376857343061953530052913235576486013116334764341616882386901996802678430634963450830927357415702093843185730527730696800380960908214695735376090885638671093741893753686807737436376000262862245373625605043026974802557264213728058087498638512007249819657339180745476856531996302505293593561706154308183797304171786769609018588162179649367686703184741162737171668129450356317370150437618561773803117060650362308877432738039894934137443196115595387262327330042941628995426758139941797122564582376920259434691332494385338103968864500060235091033080778048308659500654345031967746447440609935476974597093203238657703897922147998245156472330172676969809911760944813668362890114257710248792194948295640079522584013648608570728987259954917872206283300886143280442299526867563385251536656009673064997969127243566255670438278200442960110986430843127985963282033811516161449985822096704287294789525191813630084406398676593317511896180360390221143590376887559959410073716515347064713267303229393373182447932220435091824826299109315685711266026122977139597280688712135560190077762827611938511470059134800080117183909755973846495300900016109955877926171257430122314576112882289916263952793791833875501432313258432300321956959968425463062526548648768886223611178171227480991617140179110491748222347796736874616322532467941250468216445076520517912236690688568912247991777991281826556565530535320451660812775521790016119288741486520733282337876677360317801779679080980599580270952165145941747459529586421475451244321516789515000281458830145704953734579818307940566399636881909204704585262525273345614223889391057169518895923041257716723165148820806034444140239734644562097690464374980773116028027691836868565395631975873149771814028855800073254842175481102746626834492244)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [78926485713493162846011856301530068429712486723224,2139382849865011472601759641244,646565770964935994024809312137049256142862019536776869,2476109800747425235229465276070,7847317132555608342754781127698286363026113341847342870185,3367308141019678125708656045770,2416724943979443842336330510038,278650889061317431980910998452293792259824002218055846758574348717123109547750,2179001769923538232430102605705,43390294396730637566110107060861248913530301855161391520051121,116934136551439614018337435264604246077006504882117,10681214547621914680239669965501372508530865447147961839606370649706605441238222220025985675456457,23854147536833929864588040528772553150731253971157580546808406968329465843,12683677979205445808683559114017685420096833569253416468859337404897517188792542553250985112924159]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 43406171088198419317753892125422353655042737853178176499988243668576376877376189564829636660904926275253512078466316187739032791208207597892070907986530833230601479320745331997283794812608206272034991670819341646308350063402444886460836351371746865404910637183013160347160843557980052056568795966165854036514878180686048611625326727441423315567121915714341403589014940957168465142815922689482167152251084743703731743569622658015492530296048195052898462605651106361234536771052854368181546581063764502047690868812123915042539035676289553425826309177936542253146929633892701938264989263835405622259489728202701389681191815330919351253378819939612577585686823722056120732338198080258696906175292751926152480226482159046109975673138061362511163845288048394899207398670333393377905922212544621629288953004222849467001135753338583234107989641413994838253429522066158285524542993274147664709690149311836438918665737793327268716188499470329174579104345696038946361172541008659712997548425603134928156107095523032900407385461089073856393347848420943253717082294091585821141194620515337382663337843130547684223395015503591078948629931013067957251766668695765428319086106506939780096438226988467510549636724570110060650681885396099537501976316215449642842514876957102715210541956926797512657408986984324112322191717387426049237240460538960053308019161219405653475945577579599345063685950340806822003003334362343086492604999542822792521526953514107421320711514066179208071412024767887864279882746590195136246903682295756845237427782700088543927088635185627934547638322030062729414556552409987269015567397008733711862709689499680738450952758545838583305085385908452896570047983594434612962227497537546072182746274826775947476970621632182475121998003228979070574357001437307638584057385930257225490614117906261508785888017280531116581821474706434233932534170698074230278679286484904033827136625524489257779446119893701679359314921052720621591297674536711981988764641984233890883811455798131752299060242489599372700111718199292205339253969420178190985529119859008907552595926174330566594307125799794025631336166130949731668786775894032580240726724090490566479840764063951403043380354016797557459205331158720469897353474654793996531455642542110017672730939364025256469848753371414766885955058031586503984237721854544715585644037655967766561068874618906537356636140134949070717842805332449438394724388771999301569299252669148589571940420680724380060892659088572376508555988123693621184519360598406609189145716491416504955849718587886313565863972193713998939024982808921857754584196666721914977651818609237570493768104329392498130163377590977120779035831362775209410979141696048035252951205924014898587769028087723458184186745604495145685811681941737910162809800575070210626760172558499397609375153530531309529908643405224074536183958845)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [646565770964935990034529126822134173002267498249351655,1881862310573575060661037986280,355454095755523789728655163714667231576548468088973779450374287865,18595362975770041283069,1260242637068625888684436522709380580777492462434415103]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 259326319077144405040966469589996623885362545296546245431257872035260321136156185857701266621830840897639330640559701675815223129814667387373432102636685316449346806511301933259022624289785666105616801642828485617500858892549503103934141662388902753862724899105715773433954010674954648680378161309149424806060390398119120533282479610135505214589477806979382230919308397999660650959871997267252294791222381921924394352852863260332591187350262314613549105638875255944330595620117533530368769842714193402892252302311276309372656947910949592300498814526839563799039031345101291074551065776513532231807783207859673422725105715712911642739741083621434998361373390491736909476050145742872013294418555518379145136432870455650256786748682589790667763844682574339208081203741004448545915113429684911191897122689027592641699612472395543914010907643253213008660398029410974873832949469556660454353209626034550047159474991255725803473847185836425923089207581259369190823016786405743538444965942626323251852156526239703294954693125728285485278229851558045329909949477474387731790785958813690220283629170500973831524227719319222407332130651527316480896505803977739713861022067530734006728899306365421966885079307864927883656575069757181622681419672965846893758821693386402793318073229435201802469469785750621277440203779808140263417570030148963556712028295637340890407301530939296678043695108379043384136901964436947218521296825817469387459055711360511236399632999151148906762863774549768687220890441131802683929105428972130477899832643064269645058159047066868324620300242156330234614842220422783299402111245030471343141489787006618576672910507199880561342502657781053048467044993160796507659852237954856872905927050523781175629435980673115639602034275657760941421673414024196545092876283335114032807602439304571405327125337530196387593989903981627327094307653881185598971008980599874187765471453357833508734319724775877543116203818649235101278995912847027060363880770495855858559676234693631560891276124705150129204146227716611199674519752064638203963193239471639154978389443884449559458087389718631189551759174639376201094426151156252780491931810716826625171108771396420475336191007547961904000982736317447649736427495262320344325752332537422241370793020557260266891068068351211201241586883446837984974010306580319453484428865783390760065068304499824588956741786162242320461291838380219506606717223461677404814042566402266197176575081050819691252822985771842761076855284727311092031568588681013587190746834913544738028884828822533903507126187719009752880959439534205824386532854595907690262346972337941683578579343510829784304210965814345188311244326300113111517174601284595277368932953889557168266046904648164119676090225846033025514181636543526798181352171355005941662997806300386821171724)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [9634580775572895855226056677432863082143707953]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 306 s49 29184 (Replay.Compact.unpack 306 29184 60368424982924919373533246387249550045955487025714132570679639309936648966126532084990494932066170152822733448568182335537997987210570587868091182678823756736404863658791379414226123139844628129917625836576930209844031508620985278205805345318707473419628104671951191753823883966102892803953373771612689494618278463933415492338728147113694299746000787399270787437735315374132419359632631843680419475499847563017442167355125983559449952945238783727378491541289920106573856768982071683072150128490782317341302620998104996561155563672802401716250696272551295546758758213945947686159090809349363072192780682101317894348182435049830628338987698416470653385289645167154190444878817165042699406990458212361792808972473183110504884313453225743715555639991141567586782126340634773953752812143610087490139858327257843781205202453743413514357743344316037902000406945691585683205725762743442693175582026668646924034786783358257440918603141659614827385906913520170411564396285806369478936719935246332579999661342053030773234468902021341876421704301484217440898539074915293573021518601776347600484401491184255162878240734990248298844908207974014016265039702015905787827475154900869531748887318137411501575173183481203693678639297852444205075183195281292594725203818428599113212273331896248238540797462161399881157253122202320590866737720435851125711628530233504647980534303762221732919096662521610839183960598856987034106633658713791903631155334128717006592959598327863065770544355713062030734323920043224146692096434278841726696316056694692447476060453234232185935780528318957233603670956754953363193237184282097208336108323754484768925588976001850305439424150542554462018230122667617489152428)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 105312291668557186697918027686328888350156681887399206665027059728 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29489
  rw [show get s50 29489 = 105312291668557186697918027686328888350156681887399206665027059728 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have bit8 : assign z 43 = false := by
    have eq : assign z 43 = true ↔ Seen z 42 0 := cell (x:=42) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 108 = false := by
    have eq : assign z 108 = true ↔ Seen z 43 1 := cell (x:=43) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 60 = true := by
    have eq : assign z 60 = true ↔ Seen z 59 0 := cell (x:=59) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (105312291668557186697918027686328888350156681887399206665027059728 : Nat).testBit i → i=4 ∨ i=18 ∨ i=26 ∨ i=30 ∨ i=41 ∨ i=46 ∨ i=78 ∨ i=86 ∨ i=95 ∨ i=121 ∨ i=216 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (105312291668557186697918027686328888350156681887399206665027059728 : Nat) < 2^k := lt_of_lt_of_le (show (105312291668557186697918027686328888350156681887399206665027059728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (105312291668557186697918027686328888350156681887399206665027059728 : Nat).testBit i.val → i.val=4 ∨ i.val=18 ∨ i.val=26 ∨ i.val=30 ∨ i.val=41 ∨ i.val=46 ∨ i.val=78 ∨ i.val=86 ∨ i.val=95 ∨ i.val=121 ∨ i.val=216 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
