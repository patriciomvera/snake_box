import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,464035519238164,14765297685,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,107763146592285,90169885888542,230912744001567,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,420062571368503,420062570451000,55572860985,58794086458,63089053755,63089119292,63089512509,282920816622902522117689406,239714206650431,459650896138304,486040249208897,521224621297730,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,244112790097993,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,490437756817490,525622128906323,490441517404244,486042933760085,552014168559702,486042931925079,490440978436184,512434434576473,525629111111770,543221297156187,512434433658972,525628573192285,244120305373278,525630184984671,521231599505504,525629647851617,525629646016610,33021399140,31409672293,31408623718,33021464679,31947067496,31946543209,31945494634,33020809323,33020285036,33019236461,26577834094,26576785519,22281818224,3664450022650534889795930886257,66311590002,67385331827,65774129268,65773604981,65772556406,67385397367,66311000184,66310475897,66309427322,67384742011,67384217724,67383169149,60941766782,60940718207,56645750912,302267762492004626020765825,274910391472258,266113224183939,266113223659652,266113222611077,274909317206150,274909316681863,274909315633288,257312835670153,257312834621578,257308539654283,556419732115596,547622564827277,547622564302990,547622563254415,556418657849488,556418657325201,556418656276626,538822176313491,538822175264916,538817880297621,279308438048918,560817778692247,547623101763736,547623101239449,547623100190874,560817241297051,560817240772764,560817239724189,543220759761054,279309511921823,274910928015520,274910926442657,279308972953762,560818852565155,556420268658852,556420268134565,556420267085990,560818315169959,560818314645672,560818313597097,552017925607594,552013630640299,3723878398533908750322635641005,295011697808224143180173494,398064284766396,398065358508226,19797929666750622442888318721102022,468440545136844,3909592922469372109,454574999821002989960433871,468433028944085,3723878398533656513549465063639,3763492480381300689685440237784,16950504684325989337030410764894259761806741723,27585315141255268490995351576252636,36011917996005155180768,28883389355891336869634975299932385,345287726633191,336490555904232,111413072105,102286266602,36750057930947762262254,113023029487,102285611248,112484978929,696956778759917285346620280948422588240116,99063206134,468434102685948,111950074109,102285480190,295011403236843491831714048,3773395998924552176819246731533,696981374102783361978077160749058582122766,101212262769,3733781917667420008022474756466,236619865813851644096680911161841193336,32470161148251430588794,77833392724441974461307453823395322964741824909803,17282603826867026243898903331508729,295005647095979992025797114,696981373615926283982748220930853237166588,295009779797226819542520319]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 15076463848697168874992763176233381309474235308969645727559034161838464509491687863972980177996953104150903273300157110242492084866317563415295000696819910487913807951516336259928336826824522348106422591849614346256823540824484828065185908833051149492662752776024246119447081623917956328767608077189895030462856813447880775234646627140079588172266336847734019648970843799611126613939393508276618250795253631314344118816525302071341316232560711345545606904826178131689085068831513549783734308793918996074941665016664848486154799953003796657142577389928715793584088578000482049673288587593214356004620733290918246904791798775096080934998504437241004137172536202479266712074261061774230066328334517257530957064473043928225416241020743701519511368912427038750480128171573823365505438612183621172649346274818936305301768628130332981750530718508142711202136622412465930487181957800231589017228327632422894821418831397071149494727836962005605803965440467006653963414366526253708737820512183021121821677408318720663226607157743869102581313974045939276426663027492402080833829300503627295614840486224785915212945060749636664185153944214062472520503529226288821103068747619276822472691715404598810844323312281684211971262849790641821137744017802842193907620018576702148915601580192237333691257208485616264302500031490195481100427581486485280105410271552327421291995643064979238262278049969414022669651566860816948160276805695095017658827141865398224384866557706392284438911525661385674563657474340881379573173012578164597279142495756932269454566594629502428238336263967767984623072701107595182306034009573186919638559821772480783381289782372555606986309028726277738497676433596618074491082298376994493957760473552239216285912129919715729338929388018657582544951443854139908126787393789668395134963129259477586683150925285558472380235654526074105116905443904801105925882004937987497025479344035778564263885424412648230852261654220800654858768254638079748005815090608779703388578576190961423419929069135034160715078857240278257409655994730092784667565315634765990149453895760649239685984025092205677826800387078501043073921883810238506123894533852379389887194044877203282702354612940947363764065478969814569354845011339412791367739391775443604755509202382416919810185791690500325464820899566079272616719476781860316199986213296495052670464717984205047104791520226831355477133468170993145136464803108410151498644451480559812983781145726152707168422591283217116453089608183824603683168366528725966310325612504749999272255772489420050312537672214102221876217929538611242776419393856012725736908953264100044944651116275322867708602994623916199823775414866063936753721346568949678563943973682793660589689635960676918816080198815815930369266656151762780832161977464158310095043492783464327524586379466382787539925811838029651959634161177160358302645888659461809245952087381669062177053752177730077280331109432295172623362550905800040920315694697181355033849347711466192304589565611751828153757279564350875515638108707804942808744898531667425989486311631159264568327296386287423037117079652173832357210934190886655060082333685492621090927429380931432381074538549634350558980694109144905254275112245877668317431288557108009766851865454382616456669628817717926746504277231179665509060636718494485930012284151651388059887643332482613957073341038795720569710002489083465754897806535728690088001564247172734111169194930042694958387827662995811969677717150886522537209861542399560537924834345656372222791066617624995674560802855343271086315822306170070718742618393590503376468578716335962509953736443906844669247490)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [3525793483219698919142050632211,1938453072505124126963317885607733932200468,250568889313218673551303019961871634968,297431763849446150641554039,2416739461273719718727813075576,101210690181,33207976841616005436046,137390788881926944998404127661442994149247440425641,2828570663971066538,101211738822,3733781915305948501027127825095,3477198968457204424,3763492480381300689685441286857,2069153403848387370242970064074012760347338,3763492480381300689674971222731,409051883999948,30831174205481346995383677681537743,141579090549694680908481199751303205777,32470107067667943396243,4053716909859476372,3909597323735077781,249912470448704741061526454027306046362,3050483746679072898637832459163,17850630138011716246702509595726755,3909592900726428581,3773395996563080669823899800486,696981372966780231897218115868670189933481,159525534553754731898718516881628861356,1911606726309908463647973577646,80392091237885423575188178439957688264224029709284,5493101632174261425215991469099887428198537762947016070143]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 155144248662409379365581709016611862930009057662523589717180515537023505071600956335585293038840388426285626564028857841585829924618887913770328962708158061077404828581452510753439385504166752377404098026066897644326933279355668065581031431990975802887034987875355279911555112943126503165549003051844936326352957505398358732488577096526231054609522387582234763121510145144999599517539728740286838190120613417462620068751738643459665717140448166131180429365433640037277035393250455987485386090782322179581621146770018579572493520100901710698532587268654873217372196892161953030973166777044738168407612740574907316713604805267051069425634762543724805726254576209479880327761988316848757914045880596430722618771578412181138784967103864283901719346969435408056678350079410757803712458752830131785393855146955362757396997384785378401211250672543758516101775528525569335066117395143578641938451392252469242939038334479039208183218005992802522430010265698114683668668902582410803706423934875438328869462125014105724281265847898029785433711073997254000557384086038691381763692692426684844693843755326672383275068000740668248718237295520069535411247322022347395039124106174300039185762594116302123539414828524046902481286641920740953934212558559812028124581938402059722212100992072751598864169076463985179936290211245208076460391879412546271549523739863787405552764970248227906723663587592231155770597567840360192175635568538616326334414726588729244155230884580861313267771586716840736315318980567896735078537682826748792994669970168235074685956556942784788869406955295030924868614370854256898335508754602841298669429153546130939510469402352784052764470378854852742868708462697467484874173625568078525729499191838476174190206575661590449119800793266877329224217960758941321620550601892081204317311903618725314475259885585767117705687880899424180563116239244509641708958186050812919668557725578563173900349019253695178741102541772162077350767884302490410437481776887985023948126246030821944053468474309249104919710182792527346930268902926084949421937659016584480014192518489215760398590757090242393044326034078715513042142761029904986790241398304063424437515293304460643860205636843157957486583840382430203134173267160788403112539139130171045406277061194760741957691689678319080093453033263259095554458112683536621344782674430562573812036402061160140378416061109489764902807211902301291772069026951172668841876792626415505661882593265937722779876437463884012918811549197094482836233924528476818414057865896770274227503171364120734439614902642045327190770550474892596637417960629237158245154013612493300519686321095383087089034642876558936469226109536806753504228709328652487355761933516310106509556717344933251889615081165102060625234609700269926115238367783659229694302625261446887310154245517943135825607422085728597371449300236243519884625182307922608408562)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [77833392855117715816765909124399835110945134154777,3763492480381300689683561157658,36749247256602929566815,3723878398533818623346989601888,10705577402895226992347561985749063910454367437,2228558062140731386156382590163,309521907741522755330184404,3763492480381354750475570648277,2466237714718169757560147809494,2972668251002508504,2109686798245625031410036544731,2468265072335000797,301055737060873274921719007,114097165536,2828570663970149601,3109858921857390249244942472421,2179001770663443881926211048679,295012731510465797989471464,295011255230437562432754921,2179001770368223919152820294891,1159812583548944486920350703027867144361204,20528215269236653302680787537270008,3603145811899356409,295005647204097169408267514,37340047503121357411584,33207976830610420045059,138853539469905245913234529062049234633521312437523,295010370093037180664091927,567352831907099,39195907359,24795162540335207421216,29517817253581004346657,29517817271173190391074,29517817271175069603107,324003336069812544786797860,30108185121534821668133,3711348761659151655,3711348765417248041,336094070185633119124133162,26861305980577678693675,31584104822205691008300,32174472690159508329773,26566410312165588342062,33650104160455031428399,33649960036470056162608,33650104151658132018481,4143711926126646579,43978947499132458472757,3351060798986622263,4215751927441757497,4215778315720824123,4215778316257695037,120960507811134,129756600833343,402469848454464,411265941476673,398071264023874,411266478347587,402469310534980,411265403557189,27452034198080779261254,391706724319651455163307335,33650680691584670012744,31289353326164871091529,33650536567599693698378,33650680691583862576459,4143764709665117517,4143782303461774671,4215848693592888657,472847183615314,481643276637523,468448598136148,481643813508437,472846644647254,481642737669463,52243088967314674128217,508035851195738,516831944217947,516832481088860,4215875087778288990,20771713134087215073809799312282993,2047375332365407694500056957029581749097843,4486062474086585741,49017397690675225031283808918534698763958947138551842101040568,89162349996183355510570395538337599206841896441285,730416509667096717439674476565227715845822842647516646,421299791206194952178207975456898709450112491061585176397910676983,4745373557107043788726292840014650241029842255719965739187889665512959]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 17872663524793502355408815495626532436271785824584397593408304576440943682772412766165759737655537163242987478680846303113301746473917571814804774549523304817840928692735013047448413303505825010946755004920388930132094394630320212760826651898135678700271304032671260795329022453948015887362747158965535503911452520404276763750823225447306787007084195478389748774038112410218991900650889124495086800956566359331056094424975100440101207639999710108513290196715934530398590344866465095342190162509219300358577132996411530887904655642957400976564396018846736989977203516279954542237486836446833651668454254884084795836274966347337186754908288222052358986684881643506687356319037132787359804334419150688903702461832961601715544261479174145574718895589467171684032384472986217785261897153886633897398226842645426200971312113787629134722301258022027252431868227017587752957506821641438002252793869982028361110521609646537623912650422973534597121523422287843336770166993849464418930911678226801094223899961908099904455956568640078034036668226740034838663215963205463767692409340387773457617688597629267876947606477202031812681779712085794190614720273248731057848854957345071348603272865157035692437375453128983620682208519428061851216111606308468836364727495165079386293366386507865520501446700562158906574791558549078319619322042377811961956660570279518534471060407359515252640731023997638990977165555721505563102691820767860895380193610516571409610361265991202551273690632272444246743947438408703591768450163975325124228764382248541248616799727644691635722620532106962060582412528188749892076858170814160032874038476713511171930895740160410897362815088290233332506635405768349894210203788247667226423549354775029092730090773099310446248733182075213889003463690029609326431493702478423411410477263636612757036055518439674310240207104744807550602913576760726438457360879315798365366248336905544430867856298234421309019822962994453274864066350185241338533551094778158878930347376480434418325965918627943911978043110675667990170823448918953674346803420709587351815408669209398065025165692253507432829962269921542193833345520259006087009540317091840118230195988908828135617031135601696988209860891826320557049951906201727414284602654227020820081200900743886797154115707022537349170643808710569295215052207033343603452987144171843727959789365662652896953014540388301857734250687734134210469967798065517820394901554344973454601397707288714130804131161924287650747313631749592651701461276457297901044440167534200777815724941712723950873149057908710848888014762582318908323997933219440891513699185197731542921254891055245229638729912399359154122726223909566124995856826457846788121992571133716401355528647964843273564524402690968655704531705205808973831635857759047688913684301268750093580979362061283730158505985661438732407711025743305208561708695813905054725253320765853072250772536937320641659499412466835456643495045673335599390713956382443551729433423933245316735048330882416278740360437602533116727704786914851995164977063491583007481409305887412670716896446011689944878498334351088658989036327513031376926750361523037050353833214973)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3763488852275532137509664200231,2069153403604909313644324564816465576990248,295012731618618168333964843,2535609505025602480425011156528,2386981745581888718978416481845,2416732202847744546635873949249,19797870205724148533510801257305670,111411238471,102284432968,3773395991840137655824617051721,362048769553844053538640732493340192177827450278452229743215384144,609134273762899,101557443197612856434628180,730410298285138048472658930664339695947219499393947270,37635699906033354151560,20203696715578226576055978371225236,32027385062549857801883,2416692306082340262381890442908,2466271571725911845520245135005,1393966071681323238699775541481266995041960,2466271564641497293737410827946,20771713129250330392972684065052334,4169522296563682141103287572144,3773381483992414502928971339442,3050424501049752422387882792627,2466271564641623431916009690804,419653684047074223209553838654693453721373265296306092198428022465,301058098604371898172446402,2535609513438380746304740890307,4486062474087044804,301058541002038669656856262,3763492480381030438512956446408,459410703171527897864083146,3763492480381300654490598872779,9220223589993657557794893181207134115089368179613672150752,2525699947904613748608421697258,11374692338253528000999674354067571808320526068,10385851615283155049269660640614137,393640733710075,3224852227480262397,89161101061869510963473449750241209817557545981865,2416750341606096250388237948843,75732865344958376231537308068572196017586814257452423963219899,30506893365320402961585727690512316,36011990053599193241535,547623098324928,218002235469401622465695805461166823361,301058540965972478771533763,3981650504696469447,275160580959274943604685319674409392073,2074523491848080884241961497700453662332879,1808427304399109656613870326710225908706435456246398723871547399260093776630061026,3289510107400588102770685764943505856000612778439607256067956669159418,401550521882011441993303345464908486268411575315263507391795304447]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 293458956552398226928451787029139829145563292369653278429128703098596603505834626797440677451236215138173281556186943170026535904316559815772279045457282022751126690881578538319166776879744280732717071516768138655214049032316427691776699644986536713643991099372716962404760194836827800465965978966163230913341834728052857326156713903989824835848322929459966032911280366941778696922419916233571447104125500563840203706383059844185483571661331981175225705428839699077357378582270374797347035374986001689048787450422147343691055996030828042315891519691444320129895703171098358211165647278795624760740858575784780063381031508782676720097186501809119043556812207131033680839324360022218318994945572069059423319204026115148083133655148112404124027252949439477322236738206153001373354818352884250701998599207738212557665123090639939533214724992724843759504616749943616970245837787809956707013721513818563696876123494674601986470719583635315160598705935655480190876668016832801469879478024326345477904433399688747512691220566439320707661480778758939391782616435638955352625428281296447025666046555969561316140743881449036901628087495708639145702840770394236718028364716987506889051758985547277627833427759430022394909037834774084996474617772284663061439104531835818021701603358853084598279905494308597382777242261736495058442605213141408461141261732229126661825229930484383947726107402853600311395473149302624694824315318416499883206998366715580772102103490357832705035958428282066029675383968603710565751686331606273945301348006648669491787639425805354554003416589864755000376931003244178825552850702821983885209603233235101888823717104912763951658599587253321494993050876974215825538173703985935228217993622701259100884883240826899808291291274670407644987906970119794239567051950470046667861560774739974922062001447654694788171988170778843116243632324557634985639259960455851916042711807547808775888543961494183246751733418124805876934438854664222427854446216619403436111873396052368388791247988512420693873579554464217555130014834031517094298575211711886268991692591701302073614274545804312563821273921830567850926191492737291376055982922935425669056467437589416314257591382629912094337355100262993481360859586950362219374539216429017914946944292090843691131890514295809093367902152178170923040202356626423517867845662412771637155131799895052024972440965064421041495943980026896340054822194509998207075261432432207980706978076946261139676269132219214664247634458503762640300626538521738906836974744276550699897438193209162278256261850727160755964141780927483317096611225550530060734592751155386773619290672049105996950493261458665420700729311692545200348504500615821189217735518374521702003568734429021612031954353082211432368106883958433795735161837710430892544076899035968562626366416364134104521150190249605709510517016493201856450841328783079385666588535317895129306263716696476318767506985060261248965079912784817687683989703252527206252324)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647258146966304593983,295005647150023187554441280,2416686258943944477469627553859,2476113429001218344078231377993,251482546378110312668207178,272039746142385536235870285,113023686734,468448596138063,2416686261453242209024809801847,2386998669362771676685198956665,36750256177291491481726,110337497215,696982703330798930958641621352487905663106,1709724840527343379986451813412339563960457,23762234893601007638669,27894593875670116112530,696982703574227489305465317472948042209434,2416681425749873643331191478427,4467905097188939933,2109658994280714175353414523042,1388496958548881500465190639003944322734246,10883923469466493037533380096464991431733221622,2109686799574367144643660552444,2069121502376488532262019579972065099389193,9679683183549491135212634941889117918527396113,162848036724874963654993481334212958496,101553901350693110162790689,13737890662200313272906749523541115590641064226,1334048457014594013068970945962272371120466,2259616495039457495967058330013653268175217,3405101791461775738,3109856503562993133419739552127,221659911811270628415556536417765901772943181375739730736818265731620081015295]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 24128985366445974950906290832396511521841292891417540097251209680696072343505854460126300800620277128361586549412546177585303952717084846914685388554448441898488252401352412427232906724392669301511832178097976045410690508529327560159019073520994082089975867606077532233701982259031162464835069109275533399353503588746023568889976815677797447849834444482935073144019280107532845186662167902402154599544852416332239195419691907742888046208201135732413491966752967478234452484598671412529634503484334123131074203331491426907555941989073525155600927544197429502388529136579750897380000269737505260240286909077923691879746001689762794957972726593268635836942544194197370956856863295759578042867088209907311414283362587563108189111628707079158083612664396522401655003921527868919331878191304416797214588962103512033551570459070135331996061278887796410522723521594113392611930412169342302748176865854547862937462305731327330756277630980299851668705873195349450852689667629483873345404380929837923699717383667265926174915617539016121841674863883618305505490057499820375834341190772187810343123500253417681346447751144432736086716411357372820718965390225040941894736493278918234404401829591270952304485503627397216289417721708801907208585366027340630460259575430531281594602486518206820528708359731517215596025339264133998002502414537108994609639680295542128587186397239239643883698913132457384484424714281607942749179056193377546082103189603857334881237224581536080626542083080951092080195291817940664083384709061614409761971991513005158821692708124323637072371140902504916527295127872529405738850859468328305333733897660464033952050903293384459059163992168446505781687295586812934077753666094700228877890283749033508586476973288449234062301058254498719564014473579485596354944239638597737788502002048967232661607158691056883243556464570708317278574764129724025358770769170908293496319618461429084064815982272851588555876024182682635270462604647113449582167480701059459476173577785002517198817643459990152785021972744759322656848784778633979206634032917496861436389858691186136264925833765825510252719376040252242541800136921567542413806245416519181390337051359573707999429301469663738532029480486196484180953695823177947566730564008785804781009491797101764741864443536632333049181308759456734652410975777969949725781087130479182617251201761958849055226479850952261550604596096534304061866359037800596062011072994578217138085576507412592902981291728657751719439817647670356666650791701963860546527868258539924699598052354871715009862114523420165495959877093723351431216115899161050248058847294551690351252124328734700209985874301576656872053136610071503514238910590078430307237683156847213660790568659658754126911619831157022725695697525854969043527663550129746996621738592769762438216219221055153057416663738223334503587967119124546144284050432327406849217135523984371804425259666731900011680898736)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846924,4630230433353636365,5223331519090638547041590517467245804606741922504000019261,297428516934245611226209086,295010370129103360006691648,3733781915305984529824146791233,362053791946310293114183997392791718238972627579714332126487911239,20771713134087215127826616226356040,309521907705489559727774537,110339332951,101210495832,110874172249,3249035627183230606620681688657252284604998801339650200915787458419650,86178110404,696979375635865440794415236090391373355973,3179181145762974428814895815625,257528946435689700214283213,102284237774,218039090035794126463093746144143128765813125178156991802809979282572099853295,160189824122210708603129396357217786871,526599225629264605514046317486621796054691195444721433488980253695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1571432930319058753440354301842513360301786484541668743003987650250255413986691912562222157283680420656737859383803808319569659768044415280034701039669691928312435512570439484618569756897525160310674270467288847329104639861471328068441981490435699896806476782306066844417258474520771010251165982643723931208004493642689402098318807159973580010094363900122637429818809435701646026743000235423869394927001312553788118464973140407080369908463186066844867952988674333133049363775288236958533931828425788629309597093593931104229135366021122250450507625846143964797738573063509719168724087825721178254401463187395089300953507993909420990218196320740099626015035978560781989798648816863308978830176542467794587640790805068723995639813257846675207512747340588869921225443271830693581539247321457242219343938759371288119844596035854739684221144951192258743971447110531050002563849843083387533174978456923085071678363013586064548118266943995225052012523045141520239207823771304094903064919258130258065284722838258632893131520832023512812621556565282189356086973264304929764984660957200421968532028009680071489568718019035103081272576632472256593600840520798707539897021545733137760071837206846941482822295638307052345362350869549921935525291993507173159047571159746298819151945927735926172045676866731623199526851511613794901572201084127068722846686815832772809877806323438317177163902960785480870006332812903046847886874261408591700619124810349645509343362579901651712785263116445192417285445772920378324660867451856485237551286594461690260847039354031068139808534766437346043305179002845956783236312241968169252450044575128705991933592620897179770707910273493711541519744543249684841289270231473746983822963119591888751855246167416364508201998807143322359287255757808574720513059102822580906882298411436401226254610222195925038180751825636335537810921995614081690848237509873514552769082207179617760337036796862503494900731802293787712852984250667223464655519824950581553840442649818578391014907157311501137945640512128857759697078178150466611011789186752476510195647267804632168860439678397877630295437124595070249289900500158183381033588307756833520439939728988026599655736470043702135472648336008347906085696770265096520341137648567433657156084028163056083888554025860685154273419058860258909361246095203162490012719709330278583586300273676571037952668894685251137674554389224739897804661749052039109893539510808247910270321567187882599888622124719881452158340995104357572853266269547418219473621506078727074282552104708682850410819673747681528272215356322920872497134854426354850858654232748060483723126407262440683321150624399068995397497490878324332829580701246417617210056728567523538809009681156238668096880207874639008294788042046356322539817635466164052847874721595132111469374064916139585052486293711755773)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [2337513710559841927693408279586,114634300451,309522350427347328759077924,115168025637,114632465446,309517775202462680950512679,2535609512109710710468713061448,37783526058004213341258,114095856715,85080409446555293239122726224929233998,85080409416844732296273599627350252623,112486948019,3733781919438559667069225147573,212696033321576718561003085986099109063,2525698738978848183778019122378,3525797111177821447951516572885,75531384962498129181355072063979795619582669048610158486363356,48414231845978599564413798563228620286518176571756091659132341,169494257635361510844028435956245077430,218039090076299873274682913857936894429565738143099154762422848179643003051470,170161711675713076072135289223885757909,33588908374265346747397268000873945,3050507925195465184623451053530,152738340438469467284614626496440655161901146316257,20771415992205140432098727211343336,421294367201745435298010799986898001367792166391730371176653299199]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 296231670526128307893482446134815946620071088192536982412327362501799389170097787245824207422533254479261386367606627491719485631177759543382625946656136286905901339429845133429642013973344296113495623357371587845473894035238294166987271242643261292683532985602714921435723738719876639897869727125444064049394142733428806670588179193212254078412658759936231093234144522969719585513251220185716700373442403352841834024998145327493773348495104310685617241597093280874224370691115284009987447092393953834438862239068801341782088473181040789797685410236063036378862121036350006982205504968822990255168902268509524614322325698245808984223847456640291871271974629337126692512813400934998189108108347700052259288229234209245125354549047003454712402155103473324736254576861990671306268836328387647739543921080780105293686795552937905545696643206371704149495236089992829136050713714431990712935185454424614099037063300738474150732529040130913452214340571332683690663049339447192853712693217414765413410733237682151657776197829586608392668038190277429099080183905958073408171777813760419837136782326522686657610009140150125678121091261841972451935306566563422714584233514052750689666535137866975523463476603372057745594138211374906250897085726870514292801752489136995598166123957012608154431007259161288898800798725466879045884254404793121735838712841878595521836298674647220051750902941065758035831041570483778814689930540879935122495517055921461080353414414382262989701233200615144906419827160417863935009853912313428261514885166512493925581863286370319388748494244956437031888766327105650744605428711872853400318481676085178437107046692610347733885175903168456754803225256021849355145136588718637925091410572069290852435746552996162323579345691302712244049181931994537760125579502000538949800104969142268392996112027918925588626068645088688501747851566970186180115979944305406238847850663608017056466920602930450439916289611476607838582844500705847957530195941948934703894696847120663900369602166492621446489096176341012808652481711082024216155166320247603454914902354921996166589493569312394482311166013812874193210162834774068828066736409841719116839612072567977192224243985989937579241754615414944281785792915873921096149733641467315782067758020918441333852601726883958416697621488912780534775333447782327392867290604056800710935109608136852082204314570011286252628729807776009232357250312122826584663839641969493528318163357482567884038804888239177836882864337044409418656042106931048952992048394461430663016770402360728593371508672617585909668815853343355752565541476671075906814306237009066578022746928223753530568953758357592600345790278004553996849563924253801733517875184857079765233433442744940724499895153273219430474523881217638733820623379003061195077060636186175978237482043837382093638678962149632387251507416821540)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882904,3451289530244303698507900294531631336359314321215544771469946736746101,26612432974071876165585884099518076,44195529033331898708514649192705760357640550102715283369238149,101211872902,3535711512562530955135843835527,2416692303573204730794384957065,48414231905841706629487582092851551034577129056863088619429675,20771693319789193640304440762834734,48414231798084093489408890241729073345709384991761472929537853,220755286208491885564908950043126868223319732283661633698885377534478241636183,2535592584787088904005767176024,261155133526665655663468385,409779049004850228338977769768755353533286972300327184864246898618,409779049201105438541115661692271169697723442127501963698884452326,6106198640188951631706784929532343817990801834792772050943]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1150847523778878356889720233683381778036807390813394717055899564157917058449192549688322309554961781835604272172319843543059406097453110392401601338701544589141243498872235042141309643332881560017625701080015226299097952564176426940496992588683956246168633036316350517258351020443773571392204882430048221606441314909940723769376776562926553250454947848320236022568373603359698514786350509042138249787395820364248871968334830283552681535135991605061500745778565211187271738319156832985568453338933432123127010784623282448226882032599244836452422224085499014947023639943026226085957631662442751470480480594499258850960521767906795082981400791529827192793620882822923477226113417286828795812416295432458740228230952818933174875335277784400331697530332785364030122481279106920852829410320007074958330853047432463426584978571602206722922837633251325312540865540289468220553322913655714317797788886163423846185929661410316883555607768841668310414935171871063703278255530813209517660774980597673440889407046034051064385367893137098375752498363870085129968708572012801227768098625397775106745355500707356355933903815186358652106835028438524565636175987816138497241449387582720421386052289214595389227839125783078833951265764053954969472516332071056761864011254044383152295057133888561418973949047597478164989200643070003028148222465037206395532576317552256919510798978408776116367225077788546960038117391112673061882716211326962533013690396792827435122831277320979180793924776938090505789584027272670084246728749537537747075998573199098815094364560158845816302584316327136000291257502856674420162605656376021647087677306571385998508618535796008214895452787260679822947428411125638195892473345100378870870721265452628204935963108161358263847806686874000234994840851109849321802863852096840172880319356549480004083093822539730781558430425438832764047587114016698733500681497173654314232256955415194289798037409469431945393165173884218219361246688079741327289680398381378253480092062766785692506600428266252930441892152532726609565417932997918894955994067153889660397428677322902372446715190670452651738600035559162560414757843252033682965905942771017590681859582579706910428497198992093371250040342539536123689879069951653533580549908211291337434483763525805683912866921985927486096026278597301209636945662506195907707461738034866485073480931233242833857045064043602514573780241310216328928272383455074922027841619792759362945530782245159083508807262690633372268716064350606789356538077954945118220865759994294703934326554345943975200694374674105116150584119218583749130038514863641190662240029297951974379219215552417302887585078007758185113785182562530129709005267394757704074812662499350008194525032872084903350246590047157597479815180767160619155898133559954075903743228)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [95841591298,237277583079404843588110059891242180617,113021460490,102284042251,696981373615926288814909220071280999538705,309522350427347328489660434,2047375331797450693488095628601432407679061,111949291608,2047375332365407694500056957029581750149269,5909940405039562068302130165121720168977549390189670047979,696978713942792046971073328147257774088428,275167477691614204853775309866681639156,168167139277537778100984269539244155301,362053791186159568442466189706975117142537035254329859737273901555,93547211888895247836408430131711039496699634524671]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5705741754408685559410959688400439255458727034386593793673783857356294064649648508608797835394709784633167408806178266762781982555664907716287808456989811428395074885495527359378434020106209245265284282655715173794830760734934224757270715441510547977321272254523365740091567660563656232527313912282351025739207449327964623647806665027884378173462448277010311957064160537332607492163245082829316298760950470072810340433455998189159751493936491945293693085561674200455542907991457543668203273532612462693367559671526770857139753930306538183812351818807419857246248347651379128751540854307089184422391343139470522100626154089966160731962395978871763130330156198311587699743246411684773522174616721757991547279938877422594278205717242665981922210469720347031522149914776076600913073406711588398048068507305540458799316250650912857387682146351190886836785021835415539487657017031598537617573895566905988082008432562558086790264929464171302318645128179020373750618011829368117738609619431661622392147970069908823473823683563109589401654026463813414009002106049317133173155797590753607389979219257077793277336614169359380871058735556620041822173998637114264853141353258510017087348015940054412754765908940062568224693462359290894136330235230853017428253950599947926060575037978972452594701117321427963340474398213273761598794563355342785873414677626777343971117699064963349356362146600264194840778999187188104173800615025643311790503377400469241143708565701824786743543132885967764529911791543661667098610065064948735665115599108690831343295951851607734470557753992755766584613741345687309726085350531246976282842391313483436294331300672854007071091651338751395913363210474097283190074852614953234603228892955842427672485375025968989768630781235278355032051906997939538049083433402105812096750526169796086457160049232106692080191693356969218805681811449453268544171690540224794473271313630629290639245590122670486479938711133028449212396467463686066228577458063531527348132529200246901757756442718471577519744982107653223067151335432172945311776059890923494734740191640685417943792522635823337955798733391138916337914106624038586866083455070537306138369064703741359258323056096617175743813057464281492412726434977716477729495215824649202024519143553631279609029996687461746493997239831176308481018790065093755045907783103367237231333769695262052347366874451231994616478785134606692424519778698153199556905927273358532313745758857981380854785472070417887630638354675282054674774841095367095277771822599500064664080575995641412546903656537403686245220609920773840318123158706962045773194601531614980348299117359515436437802356106808760529505916667627599790112634161146588028670186265673577115918113360287871991069059265017443611812607529095231365937959563062500532793645232)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609116764865172951459556796577227566078403126,2900663432448320102,167502200840368185860079440819627008618,637599460694630472344028430127956943691335049700058039,298635670749404501880972226,206901766672406732417382884667908487593027772116211746121129260702047604834714519953613818,20771653708129330552812377542403067,33751197377370948355176843101119485,28558900489821458297982288225149950,3621230587740169215]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 1675581469439128927417340012929216283099541052971771490156719497335948156859156123137435482780167297786325784891580561321203860186828019181043066680118349209863284645609918748198968825198660810327358320567499841825374355433404981580497379210286236929337440868709843994507838665492242394134226667651498574328892007829007035619982301248683422288360999637412471656516400423863890857808124093503352552296917337791657689482348776439512655953807995149709386201305852716911391709250865676427711387101991551066346188676807057493900038876741366465288894381990137587018128796075501009542976609919222346914782098645490162696922574934304829054057870816317467214438851627244052418479929479160518698250563477476209702130357710503466516323743083703088081419488109001843299662904568699048365151516330976448046378717398583294468063244092175225213763900582912269139487380404552308335904650515171401501694419376966443395801234375421711188668241752040262504804466420182123583669087416209652611469118701030970558923307934151347391884873320663742212403819083488189432148468305943613113319645619257385651301818134385800092639719189640956324185693122104070226008176814655899598218503758646391644449393170895463773296690659286868480779786868671142296225679849851759857677913277466092700298451780340685286582220050570890589585219687750973798125357237537718440003355655063910660030761913878993338142124027121577557193453068903367639897908395398608405129648025543172883047077139783106172943749423050302257029275273865126123970533527896016756142639452862918499374944351210149653304876573092233052103050851044093649903329538434274674873886494147726555942398534391215969419910955671971363605976555343198082325283329086485123359664921757342196657336989784411140120383313905785425746382351750341565327295231885588011199544548225818254488629905908411709565182348588132646353684369364217010828148941833650321128767912536448627325202802536378987227218375934505483686992765330096646547932342038312428764703294094950619960308453938251355109194200113652562075305794942960447722883558900148662721998253355046415551501149761175023983866628457108196574289098561661786904375340830112652298250546941246013936036127844284278547719396561414525089925979845386205904622238990195428445971194791762057111952421412345470363080711035729215878002946176666140321875797783980495082313060192465112542916837798687907991998787173094387906450713660281331117259542334455903943715596508635687034567003595532732491619732071191173839606781874390087144869672302645425862799345464639695951215976032533989062413245768831101800605665523231431318050312051200481973187848099244359926973760932214788662344473092145271052163760340887456050339697206174590028066004548138100854883301643271963045499779833956166932115821724402063998784680964396140)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [17525992690126003298043480203371522,25962910554358576839116590825874436,302259202013680962824381446,308312096280054001072415828,1911588588438081488895001273430,220753850550859029701467563077493468631622049117448057222802626933556835918940,376352120841972533445351104253024680273935652465879228167367564711051900626021,2139403405146746744934171714663,461828554846755158853526634,3621230590160053355,31732021037371931010156,2139420336602033732033748542574,28640030164507824100883262134854777,36750112053307322606715,295011697808224134318662780,2179001774795568617424694125693,309392422876734054304264939998163618055208685992227260801258497155,308312834257920928134243461,30506001942105612290022095569298566,3763488853161065929439659828361,301051014243997454774674570,231611678348548056914145419072022524978264328918494037163592743730967325320338,110876402835,113022510228,3909566521305736342,3441099793833665687,3909566521306522776,309522350517476503427228825,3333000191993848987,4558164037853521052,86177916062,115169993887,91546625184,111948768417,101211350178,309521021829358088429118627,2900667845796963492,279293744178296237845062828,111947719853,115708044462,116243080367,3441099793833469105,543216461882546,538817878434996,309522645665377284733543605,538809288500406,525612734588091,2466237717226872897385677890754,2828601454055204035,2079929089491877701312470164678,26043881727981985266321210938631375,278081423725371495029712082,3060342529211794655077980972243,393664624469204,372358007887384040822154454,411048357058066173695501528,3477168178373076185,3477168178370847962,4630195248981484763,115170387164,3981650504697390301,3060335275214119078536250467551,4053699299419366624,305885389230775280165594338,309521760131528172884665571,547622561391845,30505942512520507606339600282035431,4053730104537195752,2525703575124884535462131934442,36601799413621196596460,295009779743183624014013677,102285092078,309521021829358072054555889,116241769714,37340551996459176797428,4269795122701575414,308309292032646041167406328,393664624665849,516230216621349077870454013,696978714916476474264982386933970236351744,268405146561409287078225153,327668424647939,3377255187534002279944459920644,111409931525,305885979526554850129716486,2535602258555117275268959970567,3763488851832684163550658045193,2228519375481486008107172144400,116242687249,113020544274,19797543371422103634332423969350947,20528274693979708235415436524561701,3763492480381246611295070233894,15659604967093457588579049094685992,301058836167914263832044841,3350812277410800938,301051014117890070554486059,301051013685478532941751597,229719520333741153487627566,2228553230422868340097043965246,2466273990020489103136084239680,4238861454876626951274250380609,17282524576943847496705151156921670,295010370147111160102135111,18256347678913287934654244387071306,37783417958417406109004,301054408534926234663265614,2466248598445738116050577990992,4125695326173930834,115707258195,15659842680596105442085650321679706,4017683700299801947,3260977809439728988,309521760131561166825891166,2505891698054629703074910250339,170161387157154585189711884206973068645,85075865770817532453831128086229951846,25962752021863695295038106232694119,3763492480381354750471275685224,305894982168248144163710313,229723652836803212342011242,2228553230421985696149980947823,696981374102783336584288512231770889921905,2505848169197843091267099698547,538817876075892,4630261234711537013,3405119383649789302,14686049306118177408229581032957304,3050435380791725033106872870265,1677039787589145493184710281564888775665026,4486062470865823107,551988664083845,305886717450398385488668041,3405132584231773578,34399838300349620723728113476445582,4630248025539618192,3367340786149004507199608333713,2047364698541441415170712255066095569479058,205376111140952779020607747143664018840,35274390528624593085849,137391190420599654524171460926016194129688696464800,2525669720331436369244125242785,111411504546,276875892503038181134443939,464033369695652,32470161110855148250533,2466237714718043645774659855782,3525793482629348993020049106343,253902021312825652406756777,3763492480380868238557358761387,464033369761196,227301668694507496554767789,301058098532389076026009007,459410703171492704633398704,305890112173789270858409393,253902021276796855387792818,2178967920740494672309856380339,1851340786573205404646491160347910930572725,2228553227175755047148752348599,2505885651211994240328923129277,16771385549384738427408680128539856009919473099,168165922382542031209002784850960852429,276872497293144161027925459,4630248007016654292,3377240671420984715371491239382,4485992089236022743,301058098586432271553439193,165506411458017094789034281427580102108,29517763210385475904989,301050276302176912354682335,4630230441943573984,2525669720921750189614031709665,8609116764865172951459555762766826943852717547,3981527350535792108,268414002115584923433706989,94768244206,696962762638974782829834699979537490388464,5709649634588562268607797672161985380414727669,102823142902,168167706273830821572112055185643939324,508976661703661302822217214,34388334149792629401087]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 1970254950172954372889382945065997470097629450199430459860226460034848732931763772555536783221866830957462545196262498999078298039442372753790993192463697534910837741964615527876825073782552206156374667813393927800214832526677490364705245070821191364919082099293116046302314945342251197921640644528828279530129575456870959519737833863855827511526065658820443444179499221089047528906065468160775766104569376333361188594163728532166424665259777875369545437098004742031467124585036918906847351524394904015236032518829900319621339561232608474960012027821371080040418084884760608022625993051547763065371961820353092433616982968601707359138714153516106110459816638793052734645655072909911176324533944407515178057316798543823431202913000452360261814800539127649912259123329876639320679109339681265150449141785857466086024577344082573791553307758993050470271524890499677253224608749069080471602249425879904929378772567969221805721847695145368895911881625461961795962325243005770128583533293979326661305981545565599978760677396766990503797467754702487615212428239960324166776984482580759348670172602464184521502723292681122841120141940625190687991338774799732914437369974572291228934692427409636103372551104555043770402406967171563502199104287230585963849399757821938688869325226163132828992171326199076808386418754284512571552652159690452568456760633082393789113214772007942755993111672550140816379533440547508445349583743749765460231521488108296819068722533292848016873342784506886014090380880469958898554765152378093427553967799281762676731015028104777742990533487793381624599792964114631098614732604924931137754435831033102988235113672210442873287620765987245655250709480280468738616782530937990572366019607458908519409403953712311790737717917798870319750437997639042353764977432327262727189495297530309327132275049121495011441294389932591492594901722486383989498293055326282922771147953298553792923098123890163997710037070467321677261969494530304960556109943396923106463834323069643565945879600760507777272225529935430016218107805290565581905486292964784675370365345874235727906896470887609585738606714433959068100394593086829388318979442934045435572588009112698491988613057321105583349056592191474412215339201998117153463168583882015087666397972774736359976814462490154221878372940989199471516873773556580709352400334297196782758487527493467839186408462515868567554380012761145170758076378348724347335654505655257551041891944402891817286474558105773549445223823707833790358596817846498360656444853009947533717471354411777943780046360212531034864830705390121445961529916354708166159419627009196416966725786668134973099492669627885534682746064955828170086481146100311908822828852089040160767405004320864705932377430745115994170813098777764424468284911728925249107828123151182402137901550766600644722322493931695074972492648214759955100964726836935562746924332944449021579051557934567212899862380028700253622237262707020494349160434564186933118288118880010814661613717234015717177131993122556832626471034561027396609673208926849087838584682753200838458613349645756991273273626349088611781805473884845847054042423444920170538745318376767185369333135803722834269728248643748513355661178342677170216881401484233034090786229591996871673715361484646143914803310521126604220054232198954454746698634998482045137938380574633205262853738687097078733786525355005435252758577613635995903816918825027235561437798006207056612050920348016887902010824705445300126164496182452485132508464886892081925412008904157310230865124833)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [90989360890887612697430911022711485025384006821384,85080734143377154207030551772196120075,295012731600610368238528013,305894244658814945802495503,3733767402735228284338795324945,276875892503018377040209427,2069121502376488532259658396730630276261396,696978714916545807370400921198742957762071,3723878398533908695342758241816,308313424697861878548538905,309522645521213707139393051,308311653612204229507720749,2535607095586705494855033202223,308311653197820287231501966,309521317409670403855230607,85080734133502650473727616095751120530,27666474501114692461457323891500698,3369037809536083611,2179001774795568617424693634716,309518217924320462598317728,3909592909584803489,3733781910583041524623104550562,85080409446555291025315261403993482915,32470161148255189771941,37783490024808610932391,212694735088851355949498863666473084588,2535607091159018465829089355440,4486128434318419634,295011108088938300935808696,2756535063925171897,137391190420599654037205455089185902875449371666108,4053725705950602941,9318321265368873911149021615724841558600435135439221466824,2387020436816935488611519833802,257530865419563517665388247,291385068013400438760285912,10304702164991478401066422056658651,2535609509748473419240485955293,2535609509748473419229479872223,37635573774458804381409,251480184870609704674928359,37635663831053085714152,20771713134087215055784415351219947,302259497341747723753039596,37340551996411657496305,3050424500902124420003460687609,25962603507745050052967617268819708,301058541002001273374516989,35274444571820121532158,4558128829587924736,305890847160848200053204737,3723878398533818651938318460682,3723869934872273547238477408011,696975387951878086046353748768245974443844,1388520223608808888809147902498366238369639,305890848944425402276652907,11285532918920581723215765272898383817645664128,307601010000502277798999257651686138349208446499611070159964130189595883743117,15165884363526664913915083203322550568790665106,3367308141019678125708655863699,416362674981504597160967707773375286820138793667530051073400973293,1875130786903498533476090265869993710763694400577851612989290625003897087274395647]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 260215722348436737959492836704471853011393156844705105562696813502474038547341594104310364493517312680548695633840759370782284988714638867518487762791288297729537519130608325249618881198241589412603975611345943083207566706165481101059435680550837298155278851747905111632127868807665286885406759171655900731242512431916093815541285920754015445025242093997847391375305076235899563974760816124928531415746270842157416688022097039128022035622289046498870177407534830553807719367846332936169186977367244085212196361424685705031808116457318508057089496266014970990751615764769769810601304850715375240033951634429828529665535889415900665025198738169033690683034468647005996260752533493792007444632303372213374726806294954242575594412533032837597824803712699462351202746391423895659968130257804103473649177657608376215436372568262724175304505068698015943130852027354837887762833341592757783328190897484455405480269248552069856779622990727160650296530433785556194269226567852952180344703861098190203007504955111156138885202614875545078913636849442483975313664961392817710393410523689245785348272943306527872424971781914747467803656599394511338926518077625668141724023885829311325309982549400906076188385770245226958661888364176270586127553558434089019593385876177430877333154541769965733810127885763896130094241245585254370688619201877631303165419171729697461603961185719486755948651867245309162293076654939495676807404500683638382368488846098968981674798337683621186320881539497060476805667387351942980414621446239556899929887548067192270855559380823722631109119955323602920420479564632943510809277179971005355510638577340349380901618758220070861093248902670045638156852534840322381183874263393718803270489274513167581268165787650928714678854252968727752210441645186711291694759696217040211935917835862686522621571710659352038543400798833100815131977137986686459878362230820227033225662195497845648209364965812643940610926905497673439864451498728721237522008348394203684119415060554567565613456060593761970170442630566468567006215983526664990968343907739462127218627274202825824518066080746375908665778470540532476635578393121861530210669605808154932258096674418327678144722727212519128382292543751719588774971445314875550532620101005187544006146674407728567755123874681955762445246270422624831273325284399698936146062071439393978762410168022922308036334501912180625750194768971650373798541642012212266040348576075825400729943258339440157506957555559642052325626582660886043556993401467905520588896422035034412846060100464018298321556487112872281135847306774871904674713556736988779326587546149623534552167001467771873103476485679398080177421268745450720068341588684780620338367963938564942778707674013763409310228325156872239114632646992344914906014882008046458868736278914991434380169690046003114122442113198739850097680760506886527826117208188445560930055275381557743663931667727080725966737696460195980746626270988148864205218477679148394968096068263238551870648)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [114096777219,5174360963117194696409208404110017364249683973,628647025971180843874191421048331103921993819273471880544570189932,757354908203164599340677644407125240462948001974659226,92450550317770448442128604820011189468747425130665,757354908202952242540685044139728064698901144265369823,3729330174547208416,757354908203170043858548379422540654456666910266042662,225993748123297664182642430146966595889,4269801720039975219,4558164054496520502,20771653705711036570010122649643322,13738620298054461264367507024690274775796951358,2535602259293131225973182376283,20528264790460131840080213330143711,2476109802223759482598521219552,3410823282371037447510382837955779784866948420178442334766768484854271]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 135118602909548837220688710533537082230886056415489743561099912511573841033477101577524254012798898767441931863555132955635672955925035456924364167203192142752914344335735553448692236035172990948903862497480116084300086058034756585020414702483249903720829064133514388348430944526963080361894710759465313914449139342204324456326019485245696018956128685763334853271003527753747352080016787801092243427475233300541477213669453137624857099517344775861512993855321524068689036099669658148706466785403338999497487221664367006180904056838844135930143485320641345610757425996899069111652180124871717626024857772872064465132441158017179145280719783849379717429113562678619912798048926598627470021898878430507966761072743725591637890436069639289403750063716247615407681429305988597886216416296696172860357334365659680502582124757062313376056478533437078542648025592503947149792714544151367275233584645908047605563303211825716633244281793332378315462877747058060409399121853017424600022030606737362529168672880527264451037000401534216071461316414198799113800501217548446129379092725745614813982706958234485417289934221571745770079598790771637306179302925515544013004017878057964113050786448486850099007921190977668783753834193078759704002128337403888158057941388116382435104086215005252414925926319187310337697638110164552397428149455454501055005011162042656445342906526823892616044802744342957382981306838204087901067110721613054542634114237603143630474029903664662380714188166131586563510221655631938352344409605560712758870053047002072800821641496407513388127695388319397599402743425814605622497502477339011646645109181970780701303302908866883762654490063560673994397970373389532775096203069803362609734124320532528671639287418248791996151105437602802459195897941486048962519658913141353603815254294327236728438998344559460094139094615200966130381802724458722733300912477947531873788868720158082235395333939441191140530710231234409490239783216714347561909974404607505791175124451456587491971305356362808213811745510157726779117487832888042498258125190661545538009684146278936430130560115629785145405894247093929181603744501528056259587025950153146852228734991609444461917456205318808248245512913443638918194201006852280866608486019236954816248611801269579098140890927103525325382698438418087783656427688106864965403667476236650150688972165971990167911736155320036134606040339054972745603162587942185696754894038675117422753300148858210421614376964046289170019673453144717350566884065933052976226926547843613091541288370314670174738724489981371789753820978274079610928245462768945400084551175325920942120079318282863010311308793790678697433810761227724371698102827364178310061062611118166596999456594558535975079646397035052016039778540834452282220483137767691990188027057307576903607123826770475159690429986619350471749044443814432158830686412216260)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [20771653708129330787032541903137332,22717170354137377332263135310555701,301058983327531287866419767,115706866236,3050424506805154581182138690109,3152895787706755647,302259497341747719458073152,92450550317743191478908002693878832815781136116291,512428528085574,2436527157022794370221465086536,163513948826715592325604758328233830989,2535609513438380744113234324049,1377623212498373719080254356883194757392986,696973397598874853085415211177519138515550,85080409446566175637804836508893456991,4594223630059448929,4269832506096921186,51428221706615113706693948881168495756991311199403445435837027,27747218134252147845733,265991427100954327112657511,673537787517649538999800660071950622230059736350468718,2079954478262363281442927651440,3723877190198438995841274096241,261155133526670056931207820,2139353838155034741221621410446,3733781919438559667073520118415,85080409416835059856608916077070035637,2535609513438380717723344644790,29856974738307892383735692444314295,3477168185889270456,1334048453120084124766332600106161297337038,696981374102783347463882910898697907350226,2179007819424666690570567658203,6008056057982337192188484882044680807646230979372214528759,3050428136091370625695794998008,502932032605588156948687609,2864621454982064892,4594166460014340874,85080734133502651802055275002784918284,5709649635920062280552764076766525960737663761,733405280514883007944138082932793693013720837491141482,121857853911937882071979542801682163218890137116114049021441232205154390240885825366797180,10151633632257964753967335595082892006427267026009473559432,151279871043618473493724145106590477321612292139919,85080409327713050205361769213288131474,2535609513438380735317409573786,295012731618618159744035819,169497097677826666157703156967035251693,3525801946881099906468214352883,11419370061872342790330766305100518290206108671]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 444306685382664499069690844228019663522516415322630486876211000271418645775656826440135082038683708136907557233381350846217431269552515265150722543017802980968936302558102781313106368103187504292853160204905806763567216701390990143329699916606128058212571487232722218146793622823625454020221605437864151952112004906502247108467822486582570645871542191537500440726555471968554821479022284310572254026159252985262947139423310094381662879914160554529452144768312168762421061151114114007300455105800481550928330296258112649590127456220385389851163087391051279662335724132931243009768702594213730458461114964293763137276636421057893487330456909890886960436194853641644015601708535915724538016999689139834019726531814644844627077462546742353938465194979112933335669887317015807168492806315641607855698311081276599323100401042721665783048912070835844996730805627385196254041441841619014496938488301591717752782341944468168252389527164563788790109921575976879092545720451306266907151239102616367286857029101792211586209891555692863897003826251290415888976506595320059547855368457268307371156344977822338390954042152053952363340671582553520890182456840617699213732646527789450117026222262185143683617872777852849746755681307722456379709783875685709649358304197229030091151274240555426300224272192232241938755209092955101909626076928414023662171244518949303426664890541973531188315080143420488614558584035926850694882447458385060835758872973331107620867265425694708000695520506607403093895744933538112856527293368926528583344211543341063337126291766412007550609760107281998071705308066443781290829821033869256646797290127641692832060837459966041133819920373153462142226973888650743411428837175307274632083560594841508973797627023568354102731356787335955743112763757155940040815206367941808081176003682758807792946080209904800022487856058128349349918893560214974473843503809532884048389907252007926607982812121284476837058152804101809630659807957145006681413405637273303091775531649428700790214575444951126828254946248023774566489078838218903379156846306556489592406993266349391277677146777221246719353302982344967089134831705961291179481153671256324380012991781270634387347270720368964617349022024169005964438332683987885200505062649326007619489234781046690641992024859398191303606028032755666245749052935710057318467999214113954457581088180756479724489821593918118259465087164414607343771971690728755484369558602206807257044360918062644513265854994372948372858423325125133060867078010886724957404285785311972269382172979262057966329299327708757704423439336515021254874866179419803570820077049118945048346272925398946498948521838142116599802780765948043278217375410077187688172562968768398595054674726331682625474679385929635397653190520170417891239675284701584574455704331742413478362649827407472071470420561719274724275882338950782271014817205906932266035638051593675385478583005842696466907226827370049088235188595281251023053672271934164907285715087273851216217835923270299945169663868598101293928748)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2864625854103825424,2535609513881156660471224085524,35274444560822589336601,20690563658404404378528145864535073,3603145814046977058,309520579431803472500272164,37635916048028336598055,3260969004756773928,37635663806857926159402,37635807867068273142827,295005055845188785660636211,2228553225847157128276899802164,2228553225847193157073919126598,2864625854102318183,2535592584787088904004961873000,85080409327709419738482046385229802607,401548312415811247080607826167426095168146126576937962467806555250,275160580959274943604685319674408873127,4594166460014341288,3451292826074526781696164640774819078641036312885791373460021560093911,4053593748449144055,20771713103860527412232169717476604,20771713129248412454085742837116158,51227231833473596175982654693262609356291133475558263354174787,2525686645587860659281306332486,2525686645587860679074663116103,231612340889211072662130382104035930640009621049523625094869972645878257823108,1393966071437825365387176421834016080833935,170161873994446093104884662605880503700,1393966071681323219354453580319594929401239,291385658885750723197676966,4594166460014341544,3451292827079328964951452287136659220772760235392512388982550729469439]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3618885974579471919089844699558867723277691872607523152443348529168017705921633083223319668964507189180693525544395703314239628182807282383250123576090370710868077772071891973101435812390791308671337203036913510683351460434109677136288515394381998867094943266329589808652305190020879425534473600718516699250370219040426161058702150672028045954434280526467719963739725077907535076405028910014045529670811887815014739401737704591968241146390424830192035604530280150501750674409744129061576015383415572215201298432652321152670481066290967889382355702950566014422513258438712088393829115752171866571498193252931673046082530455113185085849095174829326772924424391195046106085640157615130364503624510254440611319513163553345721722177438854215367467304093314209746968849984048298661141022369070175512966149141491540952719101259398130466026111334050105770277348690358151847104734806375224746174087254565138272704089024697712603643432454863656292039532758703222726474833484832736577767016075133520819336230081694458156116852834757539383893779690881127702727751981586902871641109593343810228899588734896754501511239460503558347192764977742239589580551795839481506246808396906158697403337944368301771349141025558757318106280067021722812899433303965710458782942989692198394034151607113501996385595551124325860758779254996522602762045531620866811414346211793587833333800285016175387027311295258095604417155995005158132674024916020344787559088607010138089408608905891960183073747863064547456691317223985576206128176342642331521997003455593493007702422237179396045776358259687468524688040180321935413505480729512283894820300450520316854777722322144832934087225363623689411571021733226699617404724500408398505479548148143239216492253644501388188376554786078803407128208510431336329357858188475700033551825401731311175693619752038640998675480180259358947737594553998520498446285291699665034655814560642648366672309928043159865312478597144540902413536000684178401448678799717451887440677244003345830569089495202433298702231463743722401701064983738135112512091820724704399116745455666512195835036074896822622822454158136334381092643981022457964335177902249732745117260656963845731391074196489627746643625057433781972041480623001315746370383893676523992429656411416829048809355883219509143705366522656260617529731858098889877776528356881258211626627359515991595515528919631061185200880664330202305533202484015621412263836944630684477266287252547811151087477960870852553678557125927004044860076001995766854887513673931408383803147111520809075163330856606899903225705899853368855409015336332458384784420330166094431977018510999422459679308453016992112498679627187891780360392264102607320453711448007119778193698172641800364864185281823867431764622989226429096724305994749587769114092604746520187780174155184229738404936349519404148105253850851094608827243233138169952011914984651752931933149064350359698918607685)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [35569538438201992588809,37635880019229707382283,3333000207026236941,295011697790203145453448720,3763492480381300689676313406993,4594197233455869458,3763624253738522689202814823960,58441194852920746946073,162181069709958823165982806009686142490,19797810766472360037661335134023203,2535609512847940792173610348072,3773381483992360453135567302190,308311358410288846150577726,421300393807925632531269607738906560850292190631621392975083482691,37635699906023689301600,225978171401102459143261777304692010730,3169321156518168462776132448087,421300393342020040940359671215595551346538790183210019793909460915,3711386148812599259,2254131430197807832945648136591569952878557,25135176161467597122869684536765350707392631987020394515313420797722211499407326457850,159158978892222611268077330715538290775660587965899107814403525813027545322226576480153599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 11849219644586794390848210674402102987602200087321258094775576216556824327367131055011591221891448570091894717023459072774582855145235257416725408203244642332725462243806346407335048896893808969684758972027698960271862994309178102096560954988398631394548670056567619322890139481020715412386255848087836931291332139755376964528150145105102620299026278361602184861224821985946540962250935046503984819668548851046642355644237759165012416946530311740280311664342601049676743633370434330711403328494780790329541947202471668876401894062733755262942090758956525036079180446232706033197964731048288157196413332122452310432644296129027988519344990365813335722936890853077145354811954521507961968412455086439657838649035748776095726708111388271337223891644770216216573399546591415846695769407935326603186163844455145596037796588983477147248742855130393882972068977573240212705053084722799178391230886838543535164080024392838999231635213043681713822856694382252953301819446957476988686111097541429387705826523036507420495661327354213553171160873015135807090914256720060184335943529073843491615862567995456695815969126334786824341565931621854636552733520677794561335165851083358355338575453776076713217081249586531521956788476891886278275817157284818748098504818574405523652785705156343273992081326123469976918502807869791286270299087660002281782332573334311019111775200054439021221813431024777541493464833386423733644615701557197037425928482739329478611954086114620369906309154781187700285548723112916833360371515225247638182343227979648543195198017079939249314067572338777762873289867435349613039261508758368879010751748510854272860272798224422078552937807292799781069864685607726137011573796667840335589674485351065696294572646707639469235139891289893309400760567978570676100358031142321350203733224296153700444813753550130081121238513131397640011583427200619711074515252244816412874900350012508300694487837230640429253699320751391024507357295779174012732699468308300056718669938573107462013639464385247480656824473535200935211721127727784872679249005988874701082024237239101461892165163164206836986740991126599294623378959789851960461952457863338052037109085690405045610186187196492621894894318480616411448173138895139373649638520854449893625932332067476932406715609930847221164737797594629506542942077257276086519203253509731018036410284181670289200381644224654153430560027830280098960577581363121281339522505420647479907037068964921458031373721773241554377200011927760134109419630668636745314435491662319204442573339496850857688322879739896896692832534095540142377275021166955972308787473222917938290765156159583508238312417746020189946025859657227399895349339070770425452965110498980255606947907477717373327352320473795816184945094446846701777960914224682703911890252829507271815945821914364865807038826126739689049399074258811863596960567990193275293935515228)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [28883300214535773545686455465160728,51428270671633305778378820555450998491540621697256311257968848,4594166460014342353,294999742732520198994538709,5517630546505467820656931298171554670643985480096399110359,673538885071125229882949193893861128891819614682624216,28383014327474626359926215703578593720441795318564645149451965838756294881,673538885071125229882949193893861128891819614682624226,18256308026141091786465079693553892,18256308026141091786465052044701927,401548312415724454345087260062239223844749944267595992130574659832,295012141214655439283826937,2416677796463207175065404616961,252568654493521373645191966818897375498,26713858069393739002125,272041074794409155326161167,41967579004537288991093751526395426985440304273482931533748756523844907291,696981374021653712680776631060791145672989,230706500322927823738328257207047121906254749805386833289492740600860999037339,76337894800025359273888873720061593059943321926679964513087908,1239249994932720803746507193856525703910140692605350318,404839321677582229918107689632312236854473783876206763916469875144,2519932603329730189122823105267831692518631595630747173281280351010241345188704722,89522684957933788478152869608737755516313903444447,1245242153965365383758585615614675981657852377038893553,2179001774795802811204803113460,28883389355891336869634971273409013,2254113484646190218856530814700524784464376,9318674489483445548980402105895829509533340275840182301181,2228560484715800079739976036863]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4891876436590987646033377430925598273541316331795655589049158898401917269281260670398819547138192768605148534631390998725659789839716972191343882316652957630039200234658655698375343743000348782145216534178962889939489404011608566193037688927083049477780872213592044680594368411180769238592902096333335076510016149411074162815484233458438290446310042044258760375854868476747220509741611057696010708440359393450344450859956418328135444836876870100252341334123461530484431683247033312229481974308528200810938801075320257463172496632037327501938285021749694831935279057032653108264256084453420606265020272337282972984112335511580972887573305591215323484794278917199320489753036952679020185366563526383791580268668832007982744044843449234768801819265758337702125236872932956918463938570235558508416932419515866005062726319279174586603573272038193176429148825418471586317374771669962253596742024482036248363192002954630925675532569229799144442119458193374237694916588892126118512630337910387146184945693534173866903404211348586552772880537900884852956731192985353205812263383589138388823325735921270647437539881856924628943976130484228793321232492528798910325794209699684439920043191430598109185408450905695545813578814063949709322382740508361023040491792290186093355522715600111974289049188702056646731773767072173452888542203665547958776662361716879070039397814949375567800880432372733730193016844721953036641051647300823056391552390235815252453584176743305692774885396547002920450126218940232514812901204743057498287909223842978688504348401716632321865955553821563738135129037556775106040095106722775723005760223739712747826447548980666204591221442425583565916899893931857346316374829299859399518352679674101514703695278700220987150935485009963754669323116881876046891464950290635447305641167685224674571539649011812853813019173368631223850805244868862218391375422286191351483581727691871839225098531413898005490511832483331363611407923067985633510470352108939774399139614119654027613573522967841174140226908118060723981917190325061510145579226051410935969289798511571528926888367472681773674417038977368166877067695015877165246532352442269147314878693790396103341222209558579714058106194802055873115536869792395458228055852621081751453330720404963991370126321161852275572468370892234348016040619375569351970705302290327121646890066453390472548610363797692953925561811536777186136520668439309624959312351682455699840987062909306765529380216992043770603431513445748744704958153267627806053433654375140246982448157786905391414240829007238961800276762344211183671936963779032917930128138534232523568418016821142699057005742501762101449735334949167264563967300623263839732048658702812702364334187537790031980176471004469631922160423935175633750731785637483931189327336395918329079558580038170250318613074721870408522968714074941896200223296139327654786449278399082545524)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3437784876753069934907625071264566118571080452935704545731821156053750,152006206793912006289231765706030704359278681993985,13884861032079616866505631973285457639228532244066399770731071373774083047244532912174579844002572,308309292032646025866490638,33797804233626825143076,16950417572040057576789806998971249504626455346,2069068997870655035339776343743965546033981,3621195402294604606,33797804233620110848831,10151935942045171105114812780525994519420824185627960554320,28162333710361149029434779388695520169909267659557297060938211224757351413,673538885071125229882949193893861128891819614682625014,327668424520696,2684411477176923130,261151591571659518334743547,10225193418219527489949927271450552595712544166998096098303]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 45419957039239890570235570294070116390029710882432171088232057892144680489147812613509685413677946361373363087770285501752128905166853693877268977972450550072379569337392127036119562532240230851881297766867977827036347056355115329973119480183771450008119657319361122615613007170727761004925089206706985192665274337960174880027982191869389326106436809803132885712789640367714607141768097878732694120181107947004290240736821851637809177936835122002561893630855874626760620237269464723298937946353593876483339843168122125352262895506346629144581622927380387930897099941249772473021205198817144402656831685719456376454901685961236614999723092108362516243043251762050199321443865273866293837888043786281104049062387351234608810003519841418358189982543809762805850988027356626673514644084707449288246110953944864839053687728995169332315763160710157438426287107123492672067095404446187939817867483261397244265896525429043872187993315765058528255403390941767319324334612989408457091266842419554212437188135121946359759066741672675698240910888588610918547080753289238011324009083132173198820708264987352860729173009701636821287340784618403823966857097155510995997781019663536801457203184798092034563820558616073959984500022878094445478825274852061118025755104245116349255092910176437634499079018192561804834802217317340415680054058637598526222827293911337458703194980415486641545996670076159401551546275084338115442654908574298088934232320833450505310883787422304474081895185432885655368964767879669316298412874726591276663523686214594664085144561234698123325796654344161325900969398338462328962310551544473812023852151667057539203745321507594217207198978562107809135439250164339111075582789837960900688424788720270201459576849950994364235066201856568711949477025846833102286598194621000073520277275694823728725534101101697632729529341546763710855847206066206609932032874486583284567844198842063935165528044865989512355622407033811035187183688468826270905532381817609323595904034018691371770411952136585137109664944210951019933084435284863331114392908383122385040867565793176109967113577775907824921654523582054518385200575286611173381936299724005564328262634881140238968124210481971871817470421180108108634101994482083652410154873637390968002565064870335041391126131166108174519756512692078229691906704453951684176561198284241245307711211165269456075042641055774072421561527798010136828844782462296189827992742369161027741947761505188896049344672928582308335769297631558125008232232678660971493533266319342041603917378249094194590536367957287270602253723828817916189113202466114341970898063717007866521799112586451125003232743753395526515375793842775413405079939248284770969500974207336229257082168369070114856679981047308172680469775444735199736111344140544)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [265991279761195515935077380,265991279527001735822717957,17850105204286952136353837123187719,169494825770623465445363693231379788817,29856974738309073029393002677154948,376352452179728595076172367685393025817257935555734634961795513796556346242204,280501931785687406357165217,2416724943979461872136324265254,152214131589349191340581872536205800745,538787542873387,419651474213021232288528451082100356161919731829828113217708242335,69726560971024944197241461406066657000479988760031787620753992474768378848375121277780853078808999356,4053593715431585215,673538885071125229882949193893861128891819614682625472,9318336232972651068844007160698746324367480808822454236619,20690415101969076453852086119839186,3343434938052520778636896262171388474025298511997562614249465362396659,2816296127218170204760235723905062910651704791443553205763189973782200622544467455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1895069579245304661407933271494934688766016926734361756555674062171803582866494679324776038741077685875621643400388293409388907510621649260324955496210606983174929808997491500152121502694940298995701571979333333069737647697325062734343714187135729668350299464095395203983855806809219707047603562295590555783177260638010089258280239061710169313468715646981944515983593298625467900910069276946654734172041089803585874231362122625211384442918694062280191653158826952054842254143846995187506421841048107724881216206764397632598293883567775938790324848266979315705361175505444521402993668018756152522652705860017076958819588299174979579675262854178691061345453223975759004767996909824336624556747529341914986845218755897034511482483658524337365159734975004910794473536853979788339282149932133744049752125775362127091766365994379553239787947741871643806778702178302523869171836638394925776615748229050745180347268169778231262711315255488123569006134828920878231150731158086034074133047565758767127675581498945368143295686609069879081317560286050137932613194622644838299258433897855108294378474352280266220070253205421325004109423239965363933790228854229798841536127184037296216730393855456939141409690686652144901991412475014147506186488567953961794636819005202479352833260012433208916872018322075668522685614486545156642689217085888512693751684018617005412230743714967135993783900035622186073479090059845052426359559501506585166509045396252999183568325032607408680169420842307419295488097154592951059581928409892102200463720435687338432249079432698132373026337531829699493471996230505306972492807227154933927140549823096772959101944935287767996158761145968608814985588107849035565548345521216850076211437719209922820867355590936951578737132241765859835519063328544740659267831474830235492299375706086874179170818240942214417725054461455330516896786329648133134139388182907974745138514245585253458132958450616134203134055588853369967301892922169735435249255245418412186930579016151120727313269636848987518185075613695823270831029927522744759509114864316897653048072004550782864073588952837667185960341817985797087594769474128703807309188356692197499197084861268231654044935346697066585861832239837029820818852139293437776535948816552011186577922307932463459706932657160012296903082289126217255607484918851655597904084285867985080435010159890006202412788867809629732399916618807845105675459565113509412427109459740417632205047387605752128795916722425274227776499372329135584497892454434215084752861744305996022474371685402274111432126342517792454783256289542739596399764006370226494936788446595018175212669176767946403946413940482167447850715189544768969168203463285145959921769681567128141162812237030755972744688563561065138318636635788792270912285503726589066415731653628137212052621991036649617094874622)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [36602664210315654477358,3050424501049752422387882276637,299847991454552811915327262,265987294813891301225674527,2069037098021378679838680594260784024795016,151273627123537619163955136656000814951566762981267,419651474041354784542620333632474260975099694412946343251450935240,3437784875346778394951588534763617533742207959389868756296792820299764,15254164748946138554231537517639677,673538879763504315160467010300120995147951249647876094,138852468745550346427258204282099480367524512348159]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 19925342505520122916019039905652162811371697335202565119684991799706888349961224151226392392750845592785447911900726224117911697642573411979119432429567846324707271055539647919858535412697885412987086012306045046398383546029377658936893934822394166279292182561911787971090113779862378006286258431954850342678319491324071001564010800655600321917894040117870448708965227477486225168815611044660505895760921003944867152750421601022836373418217392427063761259258624039272770295147259488933953487395357769641901506918129336017770569036600748070734250752955608087751375203891302564767433728071703557335099970115433641156167582875725977032185451507062911671421767973138398006959336864179604061275031072725683676380327129847780267863138973982581668900738587524355469589012391073158636837540556003581687989999240835806218282006321390484013212710224170329805032564980666365343448174865371063220292733163946946391852787219407711013649065337845364548967044102889745482263921391845615869260381055698779503397088146826216712143548955607878324671074813504197193209139199660282351169340183142477494066775386289561300918046173201074158255736102477272883833289595589534141573168777296683108106861838513937539871927584369588319947324498623838308422612503450222332996411868988767305645954118978315685009281374726074375152761402795218236487361096304885427688507617309758890770741286971622534146303172855920372196163872046371983804926058607100646412186635145130402562224264155339028888612823753504585993170325884829287283557114345390406241080731142681563343079653654191962311129675707414229970607369866467241018377312998091899930527500225470842748023828719931456189019296686248154514616545068385196028063180202206622736386814463053838111713926526416677428571805715864719188531867873722296772115937284684475875658808610887602011262019029095809243719815676126585053473434628955881064341963428057756757347578840544301445477284287564992905650238759082798366940071322300997773306979785331009070531589085406488879798145109258778649796358422287234258581274899962765009116585162338096099799581498831125348313496285631356706008165168357209940297554388156647996608243475289957124268151802564514827106466511833183115651880386291509519075598409336551406575987628411711941470647385667909097999509805287745772347708191070990313420351532017400322413804395757728109323706679486066797729693047419240223789823000015337928481841679387081115695435917066868873720309014303096460201708317961935603067027559544322837928131777064734149279578126886208382215897079067747819324936396293121512064406526290440410081352601078073297229161295100304154638323528206856584383747345665055715526683554559182599543895452523139459317558372258246828468733169066897066473370419720565326841708025854676888210103510843673486616452241949036)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [51226986577313816472166601823516968282127402025992228213766258,6179770400233652087191783473585975665815883175044267784340,230704402030263905041933483998430584272040474489947890794949199980725008480516,370283123323030429238894870460892477483938750636877184134054328615,2047343430893508856515712272018072604031321,34831632655246777530715,3405101791461587293,13738544065498457930364320006780606677332408674,3723965442225992714942181816677,332092512811366,673538879763504315160467010300120995147951249647876456,4679272537136896348945623726562773914006552095750352762612329946395289328191558965880332213967145188156652031]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 42964198321956819717843210139742018730218666299296211088552941468612185346211338956991564924431023989219003380310148103752915743095705276510432709524273532794388386927916800991196297809122625865424407075309571281900445750501291795587503399187693738960414161416526233083112666167313856404315458259443563785076429537182137712598389108938084356058953212348550828008145557810363036893346017969995148999746033624077122493862083118744735613037230435838989372827533303886803436641652639664000801617738661633784476496898808223030706340772674428956806720481087334080322672491942082919333931925692084292415897983237316415834244162726210013901808096461366547574523619910493381559305128549042576752310167781903838466855385275723227365736643152791813626272204572967332901478452408218032718075450446358192886650177289833936857144502533075475725588612592219749583507150482029037938668050118143424656072111027737307494730963443417678474772573936133752743794902191306471329299268354705723046083873768109409968390584168305943842292467730721964548556741135989465890866636814289877491114741210667468594655648380169093987611922471217960577185754935108696786362185888180819954722963993085390480604472166762678436632524460461426700659241375010219771233005886042821190317747459868167385338532284554509919634506497646201693171467753512677377152120560760938322486006565745837563367590444682322933262353670492415839605241320480063673488202960936170808950742939144003015940404065200659858513217516055567579120412948224226271367466353268761566132633629244641871316029929511489080541890724244454876147467914754116788995223464000592810128702444663766782917841586613516298937615131550003127332293098675752604174534754832216621365502801046389763096285264569353202361878754308112214198726862699852869851483066327354515361312154554593557516684529698017097176195040880372089171658066903002307606006425804540710740885593538976267731630666882603131975052554559027152279616192986488641267162114148408512670700881184369988702098490576764610581590125679374220597550015606234083845359325912228628900098387097310018718955838591241392860681324064229079283853266819513047918999314901622411745652692228918028616470603182008035969781568559809027977358738830371866980931951811512465073750770865358308564700579148953382412952189414280591409571372360351407793599750147948500646897610073539244987829171266654101159128646350987658803096356442628381299151408873016178008221913342479318884840314504201000914036843241081803858467920830675621975070458124572078251718737651509973778648700432074006030077296598816986359568854420128396376506753676165221049321829545141382390199916364107746732696320270150486149196456275545907527074074994191513425406552072029863259616310549942395189149145204525651196)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [272040188702045547884984973,10385792154261403776670171677899407,6253255345616961036033600533795210830125896206940528327432,28162374138762015129743868285522360471383623754154852479181979637296282389,35569466310229545761558,212690840539371939283139993321193487128,30506893262560674916353164030262041,3909313615108520731,9679220397536312097135554843985768891568012060,464029343234845,36011575443127452580640,295006827147071980487457570,3909313615108520741,3909335605877947176,3909313611885722411,295010368921859365391842094,3909388382436473649,3909388382434507572,3909388385120893751,481642735680312,3909335605878340411,4017487970317318973,4017421996933462848,2720464469087763267,543190959209285,3909313615106947911,3909335605876374346,3549129003306859340,30108635455094245342030,30108635386924524419921,45941003082534824581178127624853197347689367705702979181204746671277357908,3693384928871463766,327677014588248,48599122449634216656312924178916817839673244269403,538792912632669,538787543923551,464029343169376,538793987554145,4197618765568031588,4197618765567114087,3332927621004278632,3333035391398329194,3909388382436080492,3909388378676411246,295010370038993982719671151,261158675986180504375540592,309521317409705596817259377,538793986898803,3549056431244458870,4269685152475921273,538792913156987,4269863279803906941,4269929250501573503,4269685155698981762,4197601170159844229,19797929617176841428231210399316872,4197618762345888651,253900693057180352771144588,3404994012745972623,3404994012746496914,551988125055892,309521021829217316309449623,309521021829358071515528088,393660598139801,2792522055609629595,3404848873453009821,3404862071351163808,3404848875600493475,3404994012746759077,340889142705062,2792563859868564391,3296967002833238953,2720464469087959979,2720363298985622446,297428516934245598341315503,3188794843964259249,1822441184408178196353467169716,3404994014356585399,4629973125887441850,3404994014357371837,4629964329794419648,4629973128034925506,227298716170479831587109830,2900529283439934409,2900529283439541196,2900529283439999951,4630107279459367888,2900458905568951251,1584749446703605406305039694807,2900458905031949274,3332927624225504220,3332804475701967837,3404862067592543199,3188689285478366177,3404862069740026852,3333066162691521510,2416674169685748197033971170281,3333066177724300267,3333066162690604013,3332927624226421744,26946952265777174287400166359295829399091090650963053640161242303718112246,26612115992504192394536138495114232,3441027209422126073,4629977526081436668,3404862071350639615]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 372965717977820140767807229182487469629985527977547177488117297120778765288108171174385559056771005470566797672705467676438433043206808543019499006293167311516136510190149055133092761914043550537675944893937718419166538887891557831885716668372651616872431859007016759383690952287275169785856116851952571878612061120423390348145898677774472057920296463373808875836772912228868035018800269355552031563351599333497461059713746968652286288656929637233151820225135542508039114887252877103392478247557188715250193861612505368724935067386065693619470855772792279843670495949711287288217880722945247186775883497065115093245157259500564418060919987934899201339342495435156071811721706341073504637662369590154937864764558377211818248611995474387370042077848796980247388674250147266759418932978671577443590500423785503012857067314535120829057996197847843347037858384140879801537820901550106001074397282885121636220583828114797171132633598617903310557623233514716947138937737726255014651500380099301346454784464698079449316176115782066273901293683118191179024540477470698529200821578353853916584993456544609043486884066491730450683556230299192294256557494305795153064077583769822265598100274109116513051086636585225127104568021710427851445903712697990875742234415937680452637401439740011837236804575103683331207538181835576791543185385002107907753577576100560297790995617163849612295368565989300747483077495522722283392280301252228668090426127260060187196051430219069558357833994947175805542177441415990402211683599856113727320650090214303448790900575613128146750216334214849213513138788073750950313730737837725743933131410856722370650327733726641124438330558950294239578993915462282821217705604474318254455032841845499078582634923392912966426774020290718946219995298333485949318690867519598743775547818321783837263458030894891076732517282683331231629805600680650301502413103702854486266935860934402922146464778748088129222942885678938557952519930503805730148231768084652372737827952127450496642816179682695364061589761877805349203664494891131059724787719516706657589591733444557831191571934952397606310485475826161880335073668928599451177052938389988758189245368165053684815723926988936186570671577358362783339823890787505201275482801680214684704119900356435302471368561932798390608177081187974734115899730549063803499800869636085754613729869124731770396887641427690984018399462957568092151284617779056681306005170540739756490927136041374190371176790139934941791104442857085311266853876595884142613024686535855380553085392289634303964572132197460270703497217795461200676502274157300886508890277300753226887590488142654330663996192235533146876961767543280490297147708868455519987290608495407998841615392820708651395516044645697432384366960119048047320597771834528817155760399002383688645639436470650138170336970004859751908942308345964982096523789925036659444645789768345639572039159306294311281222895702209625505006384549137777323987835420261214319176908586172300946461805039660510703787190479309573396850789389614050740841223307558184426250172854664610006255976362686359553877464449568925103130880859751615500191684485131505447537422094537661848982431560271524455581)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3404994014357568514,2900529274313128965,2900384138241260552,2900458905568820234,2900529274312997901,2900659049165962254,4017487970315484177,2792522048093436948,3441091004450421781,4017551756753845270,2720464454055377945,3296967015181270043,2792359320372526110,1862040760768021310176846822434,3441027207811513379,3440890868369669158,4629977527156751401,4629977527157013547,4629977526083009582,4629977527155178545,4629977527156227124,4629977523933953078,4629977523935001656,4017487967631129658,543192569822267,543192570936380,551988661926974,543220756855871,3441027209423043650,222465965343991384744148035,261155133526670053709986884,295005647204031185825709125,27747218096864454392902,295005056800169633320156231,37783111678449780800584,309521317409705588227325001,229723652944902799149251658,20771604159083880686265386021043277,309517479982482315373722702,309521907705524752689806415,309521907705524744099871824,309517775202445088764476497,309517775130387494726548562,37783219778036588035155,309521907741557939702283348,309521907741557948292217941,309513052187373504032685142,309513052259448690256657495,309513052259448694551624792,309513052259431098070613081,309512757039468324679859290,3404994008987876445,3981597723841150046,3981597727599246431,4630186451814726752,3404994011135360098,3405128185109560419,228505427822304283288058984,3404835679313476715,265987294922175630145371244,265991427100947726281358445,212794558642941571084336238,265991427100947728428842095,251482546378114711788469360,268409573888082164520533105,268409573888073368427510898,17525487604537522976166258582240372,27303343170230489758838,34831632582670418066551,267204780931709796950391930,30108635455098540309628,552017923554429,552013628587134,552013628652671,552013626424448,4630252431102327937,552017923619970,552017921391747,285334240503034159461448836,4269929250501966981,4269929250499738759,4269929247280348297,516831403195530,4305958048057801868,4233759698275679373,4269929244057287823,295012584026615990945004688,4269658764196854931,4630221644776750228,4269863279804300438,4269685155697147032,4269863276582681754,4269863279802072220,4269863276580846750,4269911669321383071,286545526587043738820197539,4269924866682535076,286549955228785302863789223,4269788517574786216,4269775323435252905,286549955228785302861954220,286549955228758911361662127,4305962459794521264,3188794838594632883,2540322667446680756,3188794843963342006,2179001769039697793960267758777,2468265085219912891,3765255598414249150,3765220414042160320,3765255604856700099,2139341748600321390945778547911,3693261764239572169,2900384138240998604,2900458905031687375,24794892168196845518034,24794892297952102759636,24794892297939217595606,24795396701117885365464,24795396701117885103322,24795396701105000201436,24795396632935279279327,214005550966207424289488098,223678138114762767283829989,223678138114762767284747496,281713661005989285024939243,280502669871779273676963052,309520136601859309996358893,251482546053851139497540846,251482546378114710714727663,2540322671742041328,3693261792425688305,3693261768534932723,3981522957050461428,3981509762910928117,2540126954376936696,30107626648766975098106,223678138114762764062604541,27303361114260523236609,280502669691635288582143234,297427631382417280946879747,297428516934219210062249220,297428516826132819005357317,481642737188102,3981663689977642248,3981663682459221258,3981663679237995788,3981663689975414030,3945494130235161872,3945494157615578386,3945494137751354644,4017692487531314454,4017692479480085784,4017692479478250778,4017692487533149468,4017692476793896222,268409573888082166668016927,302259497161586142177213728,285332469507516692287601953,227304030166014491901705506,281713661005971689616751909,281713661005989285024021800,4143764709392563497,4215875087505734954,34386910944130993798446,214005550966207424288570673,214005550966207418919861556,33945342142012089974070,3134881389465746744,230931693140550127529606459,4215751927169662268,309520136673969689182354749,309520136673916904034286910,302267762383909433500450111,3711348761386597696,2576369085911153985,4017551754606361922,3441091002302938435,3152834207538494789,3729294959841918278,1709724839472539217797954163102001209883976,2416686261009979831313793170762,3188924607005867339,23761586234516103380300,19797870205722967851824703669189966,538793986374991,3981454772028718417,3981632903649836371,4629973128036498774,3981454775249943895,538793985326424,262354761052221473750302045,538792911584607,538783247908192,4414040056906136929,4413934498418933090,327677014457700,327661982072166,327661982072167,393665163967848,340888605834601,464033908145514,3981393199377562988,3981632892912418158,3981659301863243119,4630186459330002288,3981632896133643634,4017696910007614835,3909584125302160756,3909309213839211895,3909335605341076858,3909557720916966779,3909388385120828798,3909388385120435585,3909388381897637252,464035518758277,4629946733313408392,4629973121592475018,4629977519638986125,4629964329795468688,4629964325499452819,4629973125888490902,4629973128035974551,3909335605339504025,3909335602118278555,3909388385118862750,3765255604858535329,3765464512067812771,3765460114021301669,3765460118317055399,3765460114019466665,4197792511221317034,4197726519855431084,4197862859297275310,4630212847609855407,4197862857149398449,4197862859296882099,4197726517707554229,4197726514485411255,4197832090420264376,4197832096861142457,4630212836872175034,4197862857148480956,4197862859295964606,4197726519854120384,4630212839019920833,4269924875272469954,4305953663701499331,4450068853925100996,543207871757765,4630243625345498566,543220756659655,393666774580680,3981536154948091337,310712679785004512639499726,310712679712929322119511507,310712679785004508343483864,310712679784986916157439453,3909531332636327390,4630177654647832031,3332995813542215136,3441165780369030625,3333035391397412323,3333066177723907557,3333035376365026791,3333035391398723049,3333035376365944299,4630116081994841580,3909531336394423789,4630107283754335726,4630120480041352687,265991427100934532141825520,265991426992848141084933617,285334240503047353600982514,285334240394947768404557299,2476107382894164710101504376311,2900529273776127480,3333052994590621177,2900379739120745980,2900384137167257087]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 38111413311299628316546121047782079038027391801439382216548537572220780999788563886601531246381673713215190466842497956465661706970218809827699264945518925401711051738056564024629059975727612082974873413747769426995246998336500430495945144505673058875673195411403814081438278589613140415241912990795989491843832117653397028250869047197010982989911416785583746686510082121291323655499965212444321982691631030618734296919201100980037421600374087803850654562232554560711907676676824679977017206942876652579934102155186083698513849819727346259806606139348138167674548377031378295745970258110390727267907811092581420858843912602130252590687992552817283739048180967151722226974217161373507924646162268452679665701679978045456468757529290392492612384025506419192180370102378069473209837973291845706678492885093415219712800787514063769747796909733508888379150008372666816975719304038658789342551242599629792900380220522684205258301706553380958243477131571972599189518917153866302123002059098603968727263426401726351579274300207178164821250752107325291520630242228152408630406098459274874529840304202193007710696903954566048845798551041041004259726742353881628088068253030274778709004534682325678997685650673944727846531213184334745241040267892820679326173219357638621343661740949447250384521772968789917876204344086148129213015602129015484035072909969065214545150078522720690851438450541369337741045705371340165721218928570070086160382902982912744270192368411329308562646644857645790786654457334253949465211307808023136448655007047547592561353382458848778886996785964224702456269387226158666306085104553850474210847935134475383277108846016327607228938852264830953700108677417259867199810412252900365222980352758706586565750121565547889160114952679682880521031149607455145574107625789159637462083353910137660305126610534392459488882058627703709669543937350661852921725473005075220999488400762968538027008049011188130736775734915632337039563579959138448895979650474684525914536809043671307215189312011971429190114045011853348190375555823555865315881755300414518283863843577718702974721249767108943503096953279964218658031632265387853483547848393972887701326975808995325670836747958834881129951616759245597065331502798138934128332262446552473003466271349401091832418509004260820872985726419444255548928372612180867791536409190683698282150347911722628218720008187495316767837783601835569455473666107760254738706742272519690601957611504936095959170953561036648131653106586615217231770561165522851953835387869133316017042680842738257607328190723809858479261059686060083907681355795092149232924734719757158211612443217404442750413717367227891603870968503400847220102790985802129602832251401061400782257588487365237711564953847344701464694303694522390037048953921135753685827587314488206424109447212607411762002972216517682054836424959981048706765623854569199320069632325556916114953516532198675565031637039662271821434812549063320125566244994065515033498975043514685969721412224072854431425976265820409817385724978525533970952143902636037377296870594437510676390049325315967425222016520358226652033185192424572829692610918830191097008750444340758053867883920611712818955656373012482182506818321017422285930054235474986712990579922089698438944942682309213812912121199614563903897168942187169134731668177163566087431318436012445415658077239199290067792458814924084974898244662506631031495582327241066521741069925775936294936164912478758772030789359856283703440175570112253870208549265961011665980965944813378985422297556625804251619605237725845703785489086915510460001679546393371309911903440832980787482769292503070293670035919229835212042055213273743863190830388373540383448607259191288700835317721240961225335721923379079312395807426667898328662964211186133151802692886404703884051272774626506325717182312319435478501076063424711030969236236427157362491680286651206465648688146877430020824764782078)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3441156977833557504,4017564951967120897,3441104198589955586,2468265085220175363,2468130931916422662,3333066177722990088,3693384928871071242,393660597943819,402469310053900,3333057393710480909,402469307432462,402469307629071,309520136673969680592420368,287759176700890805498822161,309519841453954130643533330,508035310173715,3765460118314434069,302267467199971058545212950,37783183744840985624087,3188911412866334232,2972668238117617177,3080825021809442330,3044796200899722779,2972668251002781213,3044796222643256862,2972595670350183968,2337513710559445538330243382818,4215751927169203747,288967807336567059718389284,252695900208876776013217319,252695900208876782455668266,3044734633616621100,3188920201175383598,3044734620731457072,3188920188288908850,3188920188289826356,3765464505623526966,3765464516363566648,3765464512065977914,3765323785583476283,4305900887143366204,3765464516360945214,4269872090124402239,4017688111767109184,4305962468384456257,3765398553447906882,4017666091199184452,4017666091201019462,4017688109082426951,4017666099254083145,4017666088514829899,4017666099252248141,4017630924275400270,4017630922664787535,3585298547746291280,3188858635233541713,144901349133823219849134191889670356565,3188933395314916951,3441156982128524888,3188933382428442202,3188933382429359708,3441152570391805534,3441152570390691424,3441152553747693154,3441152552137080420,3729418120178450022,4161781306925268583,4161763684406017641,35274102256442300448362,3441134978205761132,3441134978204647022,3441134961561648752,4305931677227499121,3441126189897170546,3441134978205564532,3441134961562566262,3441134959951036024,4305949273708510841,4305958076243983994,4305826106662469243,3729365358919302780,4305896488559984253,4305896475406646911,2139414284150363155545570819713,12982267467400806311717228552011395,2079920626715704056644019043973,2436561007091750084027724611209,278081128469113808173678220,297427630913880183925653134,14442541505098924770530442886299281,288960574339203587943448213,261158970269240612908383896,1862017788374426322114429468315,2535586537648440792181857599134,227302258882196275537264289,279293744088092273029693091,34388009956585591946917,19797097653767791632988659221413543,20284826289905448847676945359847081,222468621639056402794036908,227299897410698060177751728,253896560878381844193492659,253896560878381844193558198,295012731402221048802197177,261153657138559822728281789,309521022027578026697703103,178940503226575527728791235,215210638998255837792583367,222468621639056406016048842,2139341748600753815682359770830,261155132806010540784631506,2139339328978659500904604516054,261148049256180663871880922,1584749446704686358186202906334,143569605772624238988365413941470871266,280502668286327467560156902,89161457982718273548535276255307956977545301999337,166828499292906827820227497280958906090,2139339328387931393361793924847,24352170440183073259249,170160981231656687144048347234068348660,1676988604602991792820275881153107396804343,155969288980203687767850746,261158970233207414619782909,295012731600467404611927807,2139414284445511014554293714691,2416724939404651450613618491141,227305210361248067991781128,261149820359863701973778188,14929438187508089520926071361912591,2535596211121753634608466640658,6007669897457321341768039221949465831587609504486575456021,1334005251587331226591496117914216844148502,2535562341126368820440664424221,17525249891035613190644769338834720,86603829616416445103703673678057666146123270373154,267204928253599367701544741,32470161141624292917031,28041321078955369512747,20771623968550035493797628031811373,2535598631334360073257549315887,2535603468218824695829374123824,20771663611648611601989458031820594,4610297361858717027592756911725363283162060082271815352121,193440528647535644902178622,170161468177813165923924059079623655234,2535598632218290407786259169093,2367204931050850553443844570950,35273904049691459272519,86603829975777224531653655314947952606622786666316,2139382852079269301783479730000,230923870856338766511947604,2476109802223452991498623008599,309517774391616823043768154,2079954477524385385892320919389,51428148128861814917894289134835321236753977615119108199464799,34536322565486465269601,34536232504485276041059,11419342826653051267887532238575831983011676012,3909335605876375407,2347304792507642404501835005813,34977260795473318559607,1290433157317732867077861960576318361452409,2178967919116730649118830903165,4522067079435599742,34684058707055683256194,2535552680641041085551484878726,2535552680641041085551486451594,309520136169463166354866059,2139382852079341359376980787086,265991427100947724402311055,2535567196014765604528758210451,263305839957048983478664993598704955334084962040023923947613601687,4449939106989621144,298632867258570470497599387,20771623995146403237001125813043102,628647025971180832547509070341111938846191876064329974965519138719,309521021757291681923481504,2535603467923100116571523137443,295005055701117575633977259,2198842661361722366229431205807,20771604179638571621174652308570034,163513948826649093879038051512514002869,2436527155841175675877981110200,309517479477901026290974653,2535523666421370264075031691201,309517479982480116350468034,4269801719767416771,35273453658931121897413,51427314098049576071506429679324622901402598216278877204004808,646556636535101185484590580918512978039063423039455179,2416657242362676021826424553420,24351954225629182443469,281707020430324315832631248,2069015164136825738992925721650736446193617,15253837913429559394656975781248979,13738544065495780246155582180547462574132314069,261155133094205713235591128,5296681761887254163642724407419620692102415229506474360795,33945288105411483811805,77098404377586823561284778416884336722963928858590,332092513107935,2337443590205144230533671567328,83085188219319142924822189584050438122,287123064924724094276169424281807765485,146896326942410581788856879996879028217,26611640623529107078737551063007226,13738544073474069125600190647202798552849465340,281707020286206938129121277,28558900509164714133691705498058751]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1595509346516639801473838854677348084340277563170664899672248185577530154023635702020465725649949184089105472831807479625833287108053416786856791685278522563172636586222322287654671025105816031377044958973017635089423248096793067368859106514331268101232410536630671247358332270891654631137004412364944810634826406430880596682657652723787136703130593210276513950255226736377924656221811558347656845613792384609439034402482564387266553687765774739503807046450346047163067554051298181440576289937173523851887806634711008897348201079424342096426313072559865969491758809746911153716583779839029950022362678069134760325750788405855942707524886810203909190923071246915757976590540471925104006472339739247117310461551645028352671285392053568321486637982007959214605884896815850036697336867755892362889758718925643157034190580163127260948618230378782910722141728707446846820420402242037375351065351895568381941116971938734756269506996419205913012070662328649530676752922543835286411181889211486700085616556225138541732191812384095072468751919574309012670325138297211064668511912605679375481464469033617683606083851896969506133070863142434543872425467337153396095719921446043306620749330947361356696300366985210391250664173425109838838123391285077106919794114289339654766515185884689774323499351414581345155047576416485391594344772955940330592835395771262831586506475090548569083989031945567030964210736057037448517203967392922303025567845126683643737386281683344901116233059623352558308894087531071132737642348320130124285598477076125817823188468146035474345180596689034631573901837725672430871469895439569526180016467423620968355907100751721910664839661910062119704179029904484237309091398310558671063306860109526525485281360987047443990735862416937792823641795038868287284077114149912794962526423877563371751406460579949535333611520344427114768351442763079801394486494636847117422299686579343240231626080083485093741187495270627742003295196280769046477781609446521145454246053021306655237900065964833769458409832628916835587571734450203147079463720729421934510590865062242459246506444605150247811515021100917018566464273271305825806986028060312782879759427750551492690606358180543697175882290015028921045184850358175147653792308418390171093390567355907545472479112643979480432841500250362839396302127844716353665513590569543513360715570491487332291361860273547453275536693216684461970378519818012969595454714293475567275778374986754291489905004555365442729551395587840481437386193405657824498603393345249126694645994154150283214347176608243444418543033389724006466077729788458767672869366700880225067548530811300554241945538530798816641438938369747370985609541357559476591360741142016030424107330483263525231287918987518315787607508916754907423251980253387654212165240426456303489773584434259488511485853531867750732895431050979191235784684605913275116266578385099274652935566949646768079973812628885983543067024808038385530170300755324396298765987210795457719569123226182534311519618304625039434500360665182652591455936709484094402785029079689580060638693608260878362272206167721076056017794345504353221468775833734470275894339636338083204419170656490731914505151247300625073372947572963832889778464797818606018853002510295113112364148684245278727564075006025350594725590305701905220059143988363619201120533678309972800960517261149504022081840419701782909120397336472374641411531540745850217260765234086040175362805963356768341257158230711640766139461271969819307291118792418457370058566857084676476227766318015552443595455963177526102854596952361360331069909283916254811646)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [233958488471912458624851263858265604097,29856974723800044570442618959872002,5787400643513241617985233081961445641275089938498991210588,281706577618392367849554020,10385831768338971542009828029907047,2535598631332954807236491755692,35274372424055123099903,85142328420151972753217301883756465773481353429317,2416744296533735573023362302345,3141197484412541470734862976750456794378071934931305410932686207468030,28558900489821458297993287369540095]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 48208444450074718028683632276851172204096517182484280758936053629019777387230235951325859704550381057201061807548133651764537905580552438772941938541431919534036388365432300271861606986706269678470062999791689004871557269143048037461025094508235960590058356495770688506262409087820606474183021975534976698505212481409143371694818401394762817924218837461197061594603622911914956325491181716748577646640786678919852453987453222493062681335996678289273760342797469275520696744341119699475267111958316082026982410420945993392508991703088879900033628238840745962294150507342795843351642347748358495502551138799140715734257635294050643789116190825809961497677324267697661879148200491081407808473586828736128829271825315357099317650814759115779575662057818737754129587034534077343003582325542911163084282552280094142021266338309202570450128540626465497995877179353978064735151188511783302825917342811117317515288186296901945685933875899146446259539840854758953896199142116314794301099374036234118491723184724538553140249162694373182127717318549311796163652366644301566228525961129900503753640574262287360831222651677786233896589075391835423895164378878950799317170108717510520650003309477619999886687709913432554403124452011799499711999787751490759587976875484942488797988964984184980942336662235180036867075642854786753476089202410079734680472542263857605136893322081481074247300165612945090162978605306171358961640775288796441049135660465444299173072202747067194561230525558779799093221114089066914776579098842291954830088973451888984539745129417437255144804628783535274512845110747465173590725635364026011593122675840722016975666077073632820543444387756975458496358589357453357818273988123295371660602169912165206657519897184547274236292993853907635921575458879200294230852149814350549124462731128940224658617359210281470388222356010235665972532611427503045255895997589633384906428694210348644034774352999976387107321439152194978947391754909791931745495671996378444879395480998558516166282469758565052081239810880813804207806877198254118061034582124565009968117445673933331105567643753389775482196539934431932319080201446008541112912179579910220746863758145275757085386375235521572257331387225935307322645497760207919999903391051998111250507248044362913420492964895339967465528446807398984908229205713423390491129219851777525879046378284530113440918474795694665475434058239816043562616291309895351834771747961991478185998036990099404037594508668087055818857331740362819392820725520561926089212371160752339376484398033485002704899865618868855298942373506603899148984374715833610083645272362154222294003938706845445265280823164616426002171930805347388514300166415649064492358885206609583858237441409504495066795460534422263157670166767016386393701090817413032726382486310748663964878438087923153624204830085893551257030260092805)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [383446958546452815885056229120777224063413292790134992801252917824,2297877871589615669211180843585,28558900509164714133691718383452773,199944919295826933116352974556600293023357636609099015931931042923466553705151,2535588955499953958034035720897,1916587937562055419905010845448511697208003,124961711658218516564607702924557566664,696981374021534855929304634939154931466963,1198452906013359217077702771420,2254113484646101083546334440602290145608417,28558900489821163078019504096723682,28558900489821163078004110933934819,2535528504486714880682568467172,227302996751809671010337510,397755486299115418749256505,26717650116539403921139934588598853309260615282842382750598052,309517479045548845933937574,2535530924107241687664913040315,26717723700273166205308920663579662970210882743427782301336543,93909866286049974149907647263672397996089828328421,1393954103679779698685740509165739033641962,303475654573278418782077931,1393950118429958826380440399029102621770735,15543100258752604808090884218942153012365967842222630262669980704936089109861462066170,421296777633304825001877989036713384983770752195138378314072998911]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 470069880718496488442083741093909458372652229045804598624624897382704030956844231163171245171575682482454278760843125997002817437403026254714236940977114973859444482194267643701271358500491376948024447838221908779835391371983703741984154198814905956586836898678583172445587622319033726662286725803598650886405721740765415375206904778264593975977568008787161158847928044309974997451528637756098420551393007424758706154263733133383956073497506541200621451991842210096574646192328186269120649965694152799504188513933354639406822972106939687560830762612923057939237735955930868761231975167588449456047683240853503077550656669725439962591070042120608951421806010742528130162393340759888875149465420373809372561931617438919783699502478549777247937639715594762749488178694889652301171873862298321693479966268219374165267858201137102222447963266952804033610844388981619436237282273974489620101483972394867981553413879067386214309269741740965639331286826919150785422284983282570499851381289517856467823191799886305365824784172104835664758103377467225948036485039079101045752399241711770160351584939087776003103680710914193095135383267966731932216184169901095982687311286433326844605985596091457917822660994398545700558798686900529795733958976574524560372386143872501474187278214924655745312682300579326451984826945269084301752016044924296126634951108805812401096856511144491296030058952528898860440394179672223901632197506494497475956659972964622743528916900624446582912502975882820372765548668321328333803457207791868280981191566132202581597520336887087349729505664228231817661513242891905073518393035311914271655735099775395884169255564962288280742827477102038375242940439065944496790495156917788973356838431667971966030937265251100831272892718130881578428840351860974694287587192914747319743432069970172255966141737334529340461697388836458391663518382479992465122963581042190411928182364326172059653010344030867023320637399212020903728231925859716017147202105264863715265750244602436061993087242465776002798289092240953648255451497212108564790049353273178483525745001908378917257417372336040661733541362269792908998792211970214968968508987200149372271788686455132915230798059990384036452222923797203164814243902858106674869796471475456269602717863349672720929985039765414272871843394691845139071205539460943737580070714216782599205755724541188992432162082928421012172958091307031897061625800827216547816873108098508431192474003633374136819041765779628068291520752668895984741850867661612553698759525547870968845712933149366841558733506374063608950241085811686114992508744783141212017612778005485310950360549417766988403975200113898242996642462478336219342490417885769032666146086189816928187844055915674948110967975706936446360115049341840152593410507216593742474743614186336671314440233858161570315194808978767044703885499549342783349827866051572183729144)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3261431898991626406215286295473281369022365523229169304623,1257898213499792208667982185605,1393962748367885433997987246779476648936703,2354194538799020202067144855400298332320071962896476816854,10304702164991035805320445764060635,1862040760769246302469631133149,1862031088180872759231898338782,2534537795307457441843000377899324226449488066929338178622214719555041,19148912316904749350100104012776930,83086648750906405624236197271744300516,295012730825764712262682086,76335834895522817545884864991429680258954283066256039495353835,253228318989209752806616308317693298161,3433071399568605958351421162514115997587664304913732748790,1862077027363117149589393524217,227304325025605711818475003,1176114233660762127469067890735437126190591]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1243056439376327529262293215135264128350110956638579433947729591085891961348405820015770909840739098608167332330036625589654744745015860808007272672767941134761528747096196279379580347944826906923898067567733603525467248435958942578594611476263260279836772840529837618069770108381309759614504882735685748797790766521667574611440211833876715139126454850597494893596203512893827475263064723474163934731971078929745004771020135907233518359395718170009783071864529053432074422207403578261111757524192753163743208158866526559930137324024664561945911676761494909241652639367890203036918717562090750372557250435520621757107054452070304973164363915308777364364854759170414738281107394017749435642964762752092567648724031679913851872676300990240092635369610728465406970233903627766832155060706922990115657709321219339026397431170552107154033654072023436847547657952502833260737155065111536831878410119615767521625014172138463706290692501170504378451968957702929599508275573376977889480536801997772039752307741168631716689633283306070130384121565596090659307094274137701542419840939056642593139491387343337232672318593223218941429776491998664966460303769859428019600306047963355212122387369330367341483064652511654575904066979474634267350950052841084791430556262750806524580183419037426904687328417794005392951688490011030409845398125822721890112662420274087020970501141118026266499391148044078649567722615294571862920490413995518967290834234559502691802718920146634144720859870440548370837263548116637082448514683885399063986222500637225107453948955426000756709171515052534740685079031050875973268429549849831512820028874512314887403415943489016200767042799519999003399136707788734531591867634753288033512310784681630821386492562132055726254119345846463278274217525051206059380793955466878189679637860983384760566460456769748600879128020266209756038027331236945565971331711247363765843674769157537885683577705639578913903091252010549775205703428533889872198877757271457528372669021544918006321248386422474373678225092709459931451993925329047386819542367629060169500879755342112855795861559369356170469768974579277831488886268782737852402410323455562206721083550586428265745738684224072313210491999655851861773728457392317376967889564608199011280745550904770823108157172931176261171204113289318965986756668844666856549047733300475002055349922191465382158772638328397201472665081687334553742314360118765796002931697538610639447590920148366165073780384935092064572931707444350775798424722706364489324757001761890551411162232029881442214013143359176250826430499916764500877614709557252752486000657308657515343758385193457074212723372470476614438212331601464309780999690009611683613180485510368873660590542239817681066353172016105402968313022708294317314897457733294826296825596539905208528381836432322491399098975364643436)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [10710310713965050365728785441900033,68697178672112576322855961288889438056367640954377,2079954476638653338823041107467,215211524946524076824806928,696982703574217560394462159528968575796757,2535528504486444589916928034326,2535528504485831964019036931607,2179001770810855669714056529525,2179001769039679858728206485110,281388029014915628723821697423426281688671222463874686,267203747914057069894878848,85080734153315734698410127704976279181,1328609252161371889694249463030917960189680,178940502614072778361292530,227304325025605710206945012,2786536641301138179437971793920804281874075833701053683771916674301062113780713303,215211524946524076824610656,62868275123024976572204900,3763492480381300654491941324646,295000774993570393043650436,20771663611646398244932978344478597,374178768281346755548063396665314356329487065071896498,128623563351684304423847698988058668094094846773174,2416686253778423729694073833400,696978714916476474264982386881187235284921,15254204377536866687000707178317760,3179184777706098137872320186305,5709606065818255174866026295415509058041989059,460980273525703741666016646249999837432892210664327157,50222797452138348381009439716769700968104516108386404748019711]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 54247933851579782297431467431647064459736343669455783349058579363460164365646679352114251008611355906629356511131321935799934930724194693280366689347297694531326550337401085133738764217413444333609274063232452056107540565993613949487830577841658383994168430386689998163099526238625498673012799384426439660604590856942012309150229955227998225369566139863021048628880546298719926862219385570555024847543949733212630152687572291387546928844863396805418399544756377934937540908308514928333999222807081546143854982737917001562907825740156801856516439339377846059836754886044800542356881132515594704800669158485106592249826813803730595644462192122976792167841171526166057260695954192862733569562917232129911940774434492888889281056050264573897226177951790380892285458440869678395606047344646968701503502899544310586606163639931914379009487906074684328143342583736885770960153726165571408286640383504287366138160692075143133648769611635982477180698470570811756201467967407151809475332989083333198474777399450937969665226144891210241505544501811187205064010875355987506262385181901606169104029234711587442951402079460510532364546356694055991133313738219378230879075905179493300067979136497195131005468634657123174102720114761322533637326045997387980278518537270614311566502594258507522242086518292071282838329695742182330008168165232321030680465905636752252865470078139178364981183370594542657133424800297962333865757682111072638546804497466756322510224105608074979620912539931650202431685734780472125207574827475265188803381157648420838044384131605554621061444972960710286300734048081995619274798535874426689489139409754263621343620241502522683318622012653982409142200696737017764881077917624390833437696615284585919057258006241268214598615612202832752973142669544770775480208402021542284527766994114455696207219199900578463470888965892887477786260057685324271940125298706350950324069216850369720919337738758475490840374009742769211844118889844082557886696523407498357647936757591688526953661204931034026064972455882051706391018734485977830157638093549278198824674811975450179306341847234919817661701340617535360945914279422016184587197532069245475344291100374413254144693746988526730079589585370925309577438171551981296583476704412317555303890516436560320861952202904581103725973549121496604680916532037761194009190395743079035034983186445007944219835124263943534316286992297061444896490429719644674773077122252466231549891167673244640194909293637499819887292601732455439606839648144509359472414124675047543240450149577179024062584029738803310573794410057077081968273036609906077449418998373556005846775929018185090836738064856413330646388893685086188655284026230344995396402854799422598800357468875535276049554448894499581030556953697599533976696519934721565939171635890523372918728659320806267299513996865136403246538939571620289726334670068824245707428750259103009681923458521930153796)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [4209121874843481996410426247174,5002556376946000352811540720803510617968274504895884707854,6130718568842627382186591825248397695566911414311221872660,3525789856442185996880531572831,80427462394490207673849234980856186980,114633656421,2436519902286258062873483036775,297427631382437072156182633,143568631692001724794939685649423026300,34349124635608487920079489945903297568334070040787,85080409446566175342656931329540638954,143571390723706983691033610798794295535,2476107376105762890976389384527,1862021415593724234675228920144,166173459780890634394043350048433981782,303463109778391991545776490,15253649722360938671041627298875758,309521907561303985727097232,288967364398536516628859281,278081128271184132114958738,363681417674865304810894824275065341357728971496791143656523450841,85080409585234804917150802399112743387,106350248047708567896282029534594484703,1862084285050123526472914127333,20762933615880337719813341959054379958992756730149285443672896670788241900,93507940103007730004295146413683764122426077590540086867365378126986815442773149272001023]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1274167694848263600242797830445479545299873796091469249518264538677286568981802952259801832495505772387868633255067358348808152156394072403876245413933600156756367048815585853003175554016412777730448166752049537622943289806691421120298277859326699887502214950085476867564572044489279790320748924500772839446999720704017467570318024526249913976514468914954313802360212401889186221207112160959753377376975042588063987895532195598391495850047095454438154395156219814966995277848986577807285996347709038253914609496372136017322383548561635484767898398419109185651025832886102442777887481620160632066208675276199371476985171475846867865815544610004011393973131772649711935581856057984381255832615283943569097918796289418940094651147875385602613945696214473787560334122305073963963731113567931366712054583572541474203588052002587225683308755224906110987068837797672853820867692095580740945123964385388350108908692972743410626951832426929822762512954137568217951833329644452366099977853394261654715495884256428880284553840051568333480383983173428176926202206721769101401277979098677897606321537788714666798700972948184765458146862926957481016788984126426876808930559663146052913527610741334972184793242706421304035624123850063738692504165356328045581249087874818053000060146443989936958361662910008498015643793595143035453837035078971182348152687219872952196622915510296799571660929749986718872283523197664488247740456199890458099760211558818731693205334672156453875646361304554291994006868046065054244349725823120766963945995620403246882499656185599042350108998917380165083096094481759498479561745063449802552599249741866800900628869006475409398209801390528073443907381421334647783653102020372175519588533332128434840696822733055019606987637315259637570577945270053027633800466957340435974819723263521046878801196650706492176039356925341110593560652332448757027329705877305973211203468882581797121467747814648468887022268665811707624283571455115212577976950233786616861496342661354232995626765236072981331126587257589516075667251983721396999172502060832980208680914892990556540131534353558075685523005470421756655123715063337546498691501661723414765925350975978493264967932686819015259269409840876973652458454125055836965893961857095200922477622784595150169290427529989343660723557136435782755577486686201669927212031030708084902319613426288352749249629367320443870391208621138180726796326089068865750871709934623190207503351669373491271041729149904147587342226988733259760643379180129277389105420665828076767426198576230241613528163878746115402163849010849905708543634774904256745541472618204677454208077065291684328781988245516380182988323375191448251863050798238474451916970590877767849873164710239370127409497302100974933190195104951468610375539785288837694075850514256126218805512598375983254438189076721853478159722648657884973821588739753504834799610893604418065)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [20365975771641299059039754670262818,170160980676984584779034500592588048934,250273620558495683493513902,2535528504485741876639500749489,20771524928510009045533165497109170,309521906696472113339321011,26122913731888301886133,302263924560206647998696119,371185612928093066370933183296735133202839510263679678,2416724941175538743136236751557,19482031767178800024267,227297536119247087384545997,282921259344760264836664022,253228318989209753544558128860113292008,843988009397500809115655253593214241557230,137390788555235932468236178149551065898082968029942,1624356273226525499034433768183,1624356273226471383263620123384,297431911243254758980143865,32142022397896915124504421366963953213283138427388065682180863,12008493896336434057122874422872833,15416493375809273989673173392968477,2305130733690188830501559661305353351974883246440970341352,2297853678904484611162687851498,5709671416650406949497135959607394583182625776,2079898862656587903586022476787,345582474654108598885784250991475239237838875158408796640081890303]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 653915163887968183963348944316779951233798567230145888252573189697483694160045527477596783105159320439428814174116572908554079016097115937797547575001976884025970634548078816385103290992161991162791078845353640306828364856228551506506200999173632893508905480653438695515790628493746983334796945842139230205753645830591946644319593604846024688352610911406679277934516521258669188313768816405701877357764221423151679838733427291158296606364487522882516463993560148108445548557626405944493225105414478639669267478059837466625658206970265299180524964554726622344720929139861300876703547325259999186455139371763148805970754548890931894155178105967813235504322952407740293276681673365043463708168014556067882361042204151302255271303462710895425456147383184723444079876374772971212162961679295748643074411594159907519012698427046387346143996131645211132662146803667560200639508246991786121831759428294118091358812354577105761210083506142465901210630227755310710411363332797763776903569110394854655067892927481973021507030844564017526737461059136838871485010573069225237042909106511173593291758352219256361306402287790027308312828349134990671419533835833393589444262796322013500604609608532339665641206058859685630554907847760009858058347564268492233415285491756858650032545133014571538084617972873114443319358633035288569040895116083117642669279358439659217481758320663269383915866376391457819541241497328252483423980767413559715367221837616100862084218626166163142429105709737121422027520186654607839768038755802959126209537335143035858746827472286407813795654930961650754918191352531834792383798121755080405183762420349377472456362287652016344763644089132240997605985949368734686850767034434930782386492690811344891491359954259986220668828496345820782085390995469219516059534471930757455254128372575566482337293102380552938316023799623498530555230552297697832870249143055815065571714227960579848934056950157297536496997820874431413615220149745025295950053317331804408011257764728616155443574025343875875203570968080019131688109474327311581574521208354083986523177878272568644597866658687490292144948331467117585447513467161977475447783373205837235834078510147858319982352552261728733077831052383922427520861929945867016526964929720301680811915813149143863880562338474455697249775786737406911631879774123164623471104073860671035230650528242309003466477734199344427832260124697441894022749703837106546275952065905308738077293693196504688393568635042848176389936084948283032548508504421762524667654704008000777078488828863477640413369212523336317262121085881745299775086165835811700038147767641370315647876428979977789954454986158262394358350828156630226642165123451328544979373226737070329583520429042591148320661803919336916640683424060118739422918604504461503316956621163598591059227969953453354796161490975942164211084268471685356615368006661696941348108175125668725576467011439490456)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [34013828183881346922708339089706086523372540759376659485461608351519624201,25312216875894822383383722405428847001646574481118086704548995,309516889110017677432474766,261155132914114527249058959,297427630913871382464187537,25914941313970941485909167093366471899997833085044805058317518,27155877354625513442655,233955243335930953367348563525986176361,281388029014904729053607194282092194968384718678150563,14136461674526597389921454494557797346775432037079415884698518684830944685,33913100087572523981766689873874351,85080733846266708632088552369308716472,14136461674526597389921454494557781011892591836248253769813554899676450237,1862084287410189730055487114687,318443265328312447935356699752044362009074867736095147281902636753900171054558,519676792522615085556623419051926822742056956720568396322361232615428302735192646511829132645259751544696700250770943]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 64573882145305276986161531318688886800300501858979609937758022204652516979006328115477467307720833981281967947140347323714603338439288870579913302447842922757677098199063657140824724985391775303360331825688545344921258740534041842425124600389651438186999778103342776238745272965419033980640264521071925402509404363249365414287617623603545063523891583637964772316043113157490058651546935428279607836807293081977370429504767772199894124840195011715791366665775553924776299747003970824847782312465478802234073604596002971540886766365858443413018287507508784933781907948864589379908114181764090198189147135949150791693103773874958561887989754463705598738274744238432205160554248689614711837044909033598450732908585682344090706445462885044562535484539718412334489019012879385685237940481575998658272285314852125998048961504601132841407062661485334328026868749145350652322984643409850360933957106289469425865303059886910839377113239564195900313293265565979669158204344748603598110577067317440386870226718709369105408298693796772853937293825639707325566909188102438055589738199914146166685982758547055695227114529433418870277618387886929785525295975888176371061081694194212555594712898857228217495327052104060843186188729091910924257391459962507517300898639290181420845814981338913305785579030325816268491186813523846611496440857701995731649286164662731755350983469006049016552884637672482018812811979574866972638940332579827150277471623420899720751226755923276250158917182332280793733005836067275572190659369878748733112920322615804948745775760329817070327676460032922348938102523986259496586998221885782108210134092888075697378297281505271960596267693745154461495577925672781886164592810842452055408373167025476110219404616441412970477833347161188545291092096982022407153758803752870212131245318656603071484337955467387432940579575658693985597078478545134198856337302203780638361010936785187917469899381458404118017346737820859245996972509115760580392676018245358445023626641197641412192159325922060431645303251270311386285647881908276510766630838354311329248067654228241595377375669822627842812336932935113005444545031651903920646347121547183474020591900518675176574728691320211694468902621336836045326593832548969988763523305571198942452751429115094122077129307530267986673197133625872809590016760709559527032170439774262144257562464189706547989457624981910701551286446341603311779615682291597913077299203365527219889640067060807104664145250520718086146713449454049992395107589351145178143546523378207340971075492250482092071690303087578143275826188533618877479592471132648958636987385121019482286823580603506697412059516159125680911273167985874834833365785203252909760722336646407262057212099419063700265040709032531699424288394319728720878491475590180839098595805817362724722223609639456863599668084482541720967276)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [1725642294253735032949396300605197876292460153412250247079428077276863,17850540996659252407963183596752577,766326699907311701188855170372429553483757161670037199,146231631844632595875175642670782009041,282921554708838226303340278,19229903306032594525466783772102425,45310833001288916152050739774459651247790893879174,1393954106276344124163386473274206493560714,1023675710514405512932405553099498145337235,1007320886982410251457752455051406848184217,3195089382272556963687098940871647477121828386323481915924205386485749,122298793249305984977644480471415803903]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 807013455922836400538411797062100559760588764731438021774305439827341864901860751494373219048490064422949259164652637565211915188836357785367765400022307075871037444145504862225619432994770794474150176500848003331608921479393856266933219673532329280077966651951003919970517692977096586373765214220810866618628713284523797947087454182118009055178747276458099200071655336310208854368763411171163388481943141023864764053646943097113200796735117488124968348237780556502181400164211413934386426149620991356441700404651170364348232430792938149379995060320500191501818184708686710427191337058528719642638217800919525197175309755805665393955117235352288361575590854495205727928451244107804793619094160582817524631226979695137089588720103015875977618934076157398304225589929056272811795511691191686890939886413466330470902259270965230836160181596543649871597600369486783879508122027751858348483706997888298337942659433324221750988264244530749082026728946038850672374647227667940267271836443986746024995812253663336701711461078353319150791251667562346663290708906413666245404629976249346084272928083526166764744162765865090357545618918864385027790525045291316932071787984756440019529029401979018619565412278204793928454522616602541818316742872977690180161676242154759410953258677477228834143249536254467292539697254220724404001989390569959518538185300686056618686353555193695017514552472080717994844364410412901503763695042033664997257045381943020695855683435927961467372641324573804428710801125060968030782791959328678981909002192766402404510898756243592263555853355275514306570358631506915917238495892450424550898840241569081484486123159599904463288298609544926750173355622411439193335904592500538631486323565323919297281311540828222822222841336485150043912189720173115304450938010852751467528034953977405545998705330777914138796137600294715269615482373688692074550461149643145513649973337060196632946688770542864217312786343333055053002613004610962202363170877691318596909927440218529758114644444794379286359304176358090033655479832639501657613356092969546373298749822479641848724003765255146626551395525262909653257747750558228466169720999784383318383082711444007547887412302254014915775405640933118390942867214323351485710947800652164966361254780263766833267026211486087239382149253181986664727138262531781705774952646243967233463144762867991801518808578183361030243062897828278239875814367982648283114623930676453165664616373733186001154398852685499143026153281884739668584326713141707470345582774047931479080121299414951519150424631016024255388627786671710491074742435003366040454160772361151542279074641725941664145760982461370500049694479480082942186162468088398494988626503073319418426356751289168338715188626384750601748756819389628520889794070274786657459285009545036006788908998724220)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [27747218061667197407232,20770772142470139824442782507389018,20771009875323865203289465878892636,288959394504172196780888157,2367161405736433252528250474590,19285512621986458039346579542792810294135834826621304455712978,30506011840789780536712614140760276,1125484878598530002393701526003539062490792356303753536,309521317247553995839918473,2070073923553399467178153267615,2476148492572930182307738702240,29856974733472189069180194777518503,199125336997545734164930634798254092833060605677063427993819566532,204716121522546432317279392719275905479,25952264918306328083431801681028133362957145143744312927304290379218702825,1393952107565660887469795186319992816456170,8251945478917522665645625362517447894324892142,5738214091629763980142452039135309133781719379633305965055]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 880501544334798504308893906836926953333867340364481767668916825941254661340045761494413908990192060526719152406393905438444188209490121629758476556270355416877387964851448182505073076179608700678703203187038860897208928563575198819418839918777737767258930993605482998023942532851546349312848785864396306040950684647430344185101344640288368135052274332810828449500698107660991337403563065913504668166471929571176467656154381289529249432508733625262509136982590007212892855809450276104199358101725424678666487668769539409499406004987533548829552286452607462934477849103014718691835048356929305793074198547949515814141655351700947705431809358899507960321927965110725694836978400824008059717420090928937367318664756661109474286517662977132433550655829997269954463822054648408670525944985774779815567067453008272131491686802011342180611831705261741251709245896673446001368773322432498552791609188694731616887365736116018127767551029059811503624405923194339604155891700902887942251629045003081952520364882691888555072272088056316957164111682689796678357080927657053255179120323577844427027887177628025854232659125717913977228493987222372612277554442365821062703579681846261212278229686967745902161006575299681449035264290588813619691298366477987553893432728084804135821292907402464372445571950586316567433142149775005755245531274202735546514910147848286226916387483542822610533253176352096607564220585738978947870402500047601578598044746545614199796088536072339429730137596423108599052140634914343383163653712697806509542330922188522402321941033355309165048293003357583066374823791813937393956435266956177544271069838141222953476682474575256479444846061341169977129644824052398599874766551522089396419878167734495062634606489704557616902250513956349799900246756622607693552125605692972997661825164168138626251030030532744177859421856998344487733708981537099356365442538250213575445661455470356459446273083914675466659336244042144941986081371874089910167391464582739445066485130024247353361416922427134063729924817468851054971183993285021206131508346338239024082690159272102224841747876460016528440299299291609608140145319434724917253882967525048836443142804399730999272338663158877205320767696250799753797734550478495546615682484844589064803577337662064172759341947928620346569534695183155078931208893356542264143117831010666204308671304947785882806403713416868764004097973647697005796368152240786956417993139814142209487774374878270868658510954278843918231144122662069167523837789668128634846493921978951972514262047010989102216129649196298199672704045239410589318482953605315203458547995339587245203218362628865926463885013461183368174129830606713615653372325824216517973579300484710676864457925267214870138713696910558968571299616404800857526132154747945026432703190380483685681045572028932194861010446918707826219240604110533688755042131599880470)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [236611995357477056886263443175060722250,236621487644028318372981568469512671821,162184964378315542895138662998074643023,84775346932452681655967062449780256655446239531624,19285561679803064179363708814681730149565935400264528637874866,227305210901653616742781630,83085918415786321121067889502779396806,309521317193286483294442252,28558900489821163023976308568281869,2297839172975367025300565152581,1007320886820101421965167302425823148823368,2297839172975367025300565152587,6277832133988982715198365256597331125532059459810128352121,6277850113384979818692331899274797930913585920587795846034,24106375812580035005989595091705217957132544381612907143779321,28272842459327308934662197197151139691055940855193036751648221048876094463]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 3369623528635734418504723759112948750562734860261061845840699344055084898182424485937764946361875286211870797133752268794532205551557016011183868280601665847127686726644662910409449478350650553872785441903215238424678309724864631320677407255628702983018856950979081483695819735626308328058712694902835678781199489922694903884435448728670131381895423296656440228107236328767346746938863144638297957750976616412812654619535118165873857528990922026250879574018718325307247629344229977696966023752863200992443279713232031656620864197258969645852169142291058993457841533120991402505113484049012559501261035528244834887449694848838817260938730130748357123237916612355702426908998565271377891228613706833938963570399022472576226636801670024788361217953575768212292887433192416173227499088545246850670856342833462354891940918155049018708390754540263367773272491540163870972844392373830219521316897663784748996162363895563683150272789912566369714954126513439984783582941218459163900905508335332604453528829080746244670037060028458526766406457812214993750212701818666417911919882056412350929025450254664727302951835806415261443665093726694209059037463863068803367747883546739627708188746697606530771246567460076927971583600501159684574494101921151684610927917789343616562028569367853946246188631050658207921387376028469968290284799303013254185918556272504225594997733865716973881836596076130333017902561925197628976948652519072628030203276278926999394982266513096818137159668689736182911041174601768834711292460992273943127262893313164261268790309912661278503897369300470732366462905367824397831665307047234919539215189844319699295698147538781569493331613578654618933317589668516857821146624836272649960665526990732464065440121828540384123418621794944927199835876495587523558141938842194869786179016874301990529899862840856834894294930742115238435922333979770358292289441055403716659370334704265630895649256368512260724861293114333484591433478635328856947110758830413842519320880567523354442679358386426538827317759502393805134393517984280221910461227533921240100850877550796702200434449756687961558983406883609473991227783275726060754737649096923058503583791343541685387861714245347313734296362518011064193488485104840518359442737245990105817319127142734084834335486843482797115848772334810146532268435876704328938076297436862319514429374126387513378263177067406961998505042122079413770372520236307333122970589392248493206502852889684683991136841768954736011280927106316673307662607324819342551654794346277436764654933872968600753061279235677649177287237648491286778782209292679554159788229090790903819571914773321524574537235619965596729323087687986432868808021733256656423326478333617106668310678172305158299578750183759154506867794270021317531695576987102207966002588498899988424915523954275619223067185973353098424987945006)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [275159607076763946997125635692680598533,2198774960039219646396269220921,85080896432399607344208680686349734971,20771663541514236550072381660648630,170161467454786049934808116672653579453,20771663597138697861373962836727063,170159196122080137613480484889288037675,18883778110921710470461089684321517535963220530079136387061037,30830530401702795198805484865246511,178940502614059584221762913,263306241617994273396292158021098584532472077973373950986652112287,4512145823208396377165244993448496500836186201074879223213,1056650345516787314425273733771504416367110359436678587,579254767758266057798389185682928710758785347885564539486448702924,20762610050439374722356252651897191991845521656182089477717583375729481193,1185824085365352297230258849746250732854331153931937746753985382884826840607905279]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 10408337311863506869532434283907022240413062924084137927948546791841733628665913174929306486749987826961968751219724256722858803581262468403028236667230079161669039440843722579584164824334985180352323911782543303672509034769470319112359444649381754175822617950386635157855929590186424793809270498518131218657594848284263345909419966006306356057269324877932982327668470744167813459202159297599371057039544354125031600469225182740778148382090006433169701740173417752545204124697442604342267619782479956052067907971399063953649854916259312731914404523696689909633220374503002796544970500047876548733626840194376586577167762769905461343797019425644321826424755843136315540325341114851178741864173641105901939965106140383550370536291885493735019431598417372156461680274889401480123184314495708083248521503476904291101598945850901687641069347931378330196675645791392256643043235402735317118793268567208897536568336831798411959832953115712158661354441801953456249684919929485351527687182995435025532868853453961483030146579106376255011614490262175872422559365136342553316923264338816976104167153279541571448174362904979145996130762963054139706095602456785417521386800699184831726854174542743635656745901620452624480672974035714974243600238675845545414888651688104044897629346592950783526860951250994794073158916309489468979087001879974639745999092554461338034999030227415130720884647394232985068172464293027698867246147982388280951448884375984231275025627317339580667613778125535900871814718871312851214179988517684253183946418528914432967514541822046803753862587366982311112489631915382896840047001935512866442820625334517118246538679761620777192357591354878709499260783324090170007919215847288567423058761809298520517705518400819968076813744156051087036920519716926949407996542092674579540850262729737052528595954034298092054617749766041487152929961576141725526800297826163859996916173860819099728613350993342977455126095059608686817310007093152777941354257463677357737628502410647071961065439064677633781005913948474578330317073941709899725145358007201748377377552384546483007746640224910733285896079840679354382496926330889567159994348662939111544308727740334320189095017073750796743122369362067045628414367864670118235188705899782927286442640101724199540065553198896522948543375326176236165386164314691695195612823568303416694766175384578229805680539660646801419342965462892862969754446447487192172481586599114907482740101310355494357513213420218170744527309576733571834998375316994843203682665160942594264015363739163110975474614178352286193068038714439017899460483778061804461489722115730106459307587169646812705388146376502778803761903587718636327898269862249681484701566101662674610610572901628463967037480499145755665378491473151345872404426486484507422579223720014702721529679787037963976782497188301129677898480900772597656161617906)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2305148695180872860163706587778919299499474871014614259217,3050424500902124420003460175396,2535598632220308038011507201656,208998565208710543493882352228692754600438281662151062671872644831,17850105091843567815125831564973806,208997962410781521793420507189858732581311374188806498868988630770,680631866995914133150873128832839021385471,265987294922151439010518785,691536856232048346562072438830242864879364,30830520495764186554722439661016838,162184964378315543928678748691175364366,170160332115212391907878313500628932376,28964152526570973050110250131805977,209003185155587788090924535369708235442920532995758188201274136347,2476148492572930182280358287132,2179035620733156281831045224261,3763491271455481086040643917722,390010092531709179344462244667847589508298685143071533113352017913,3050430553942991833956418377724,29074789135630457395197,2337511281490960783625602783231]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1270627233209446920797581283347740381839426852061343873615415207667085249645621011829360786970795860068953940155044773761355300345808283888073220343230400020806482650425882881869574015499902196045936350415317608555949912903892703041581673690576143160776415740036897911103408659850173490964120380858750767365567080842791755415959787964576079179414371987222578966068429136218739698833349656737643695557393346751574477792723761552750956641716974138619124118431454348965265443806169757361200916187351612464667851301728425582045558563624602882067662067178272292595203447171134386956911119223814624725003242969768930119349649363005699442183812354219837996386544228052420611100354649181155790398800099519472819274583579932771262177799864380623139332300591866847697148460004232379667347413456111230507033540030082755899432850292609616108055924556436646697283449105248700137167244695265026328892107924620936671993148756737967582205574817164002801448455557460268401972109549266207065681483365316058528805584758444409868572665662054497184875806858080742533736628944854995523969492450776615823681690991303514140221175013915649204039456809156618812516934425625484116466719716627726775795752195669992534565211619595764442032763655961574364511382555367094272107678172847180470169650009685502349504044661972320261606758333929000318708607185022772291267707869965356135544915029725233326177012998016134268571150060860752685367713018562405480571898129156951547794157525470945015702629433122210911135938671067364390210851175706219393238725531999386005211103904805502968252735470194177862967105052168465376493060755270283595867992827465490965311507842175860507735027604442623175764513524091402840178212321218834982269212995682854173161538414922828451664943056741039741286452647101397568139382794425116633168518591854744739416436013279755368571427898837787617744792496767973160943919324134780801303546439458386087077840896503730468037935641262055108703111942385578310430248172183591052380973772098834559947456715436412645383144811207881060363647948601703061047154207205660266560159223535240626815304149205748299787331944033793329233845446003765143658000553411787459553291853082738237007973246400476017618784260676850739086534541737753982455894261351147798894168378910971936661709731197864276517552264893060687111261893129374963379032651208910799317956422250896784940610786385795281590990763226861491308764919282560127515193975327622691333091396369863660626260702413194017966294497237225780425501903529716444065245918140421871691576543583703291791498125866963266422242301666355398693775330663330043052586244131371463115943946908126094988788054509771768741864718575826038717998705976210438004545608702122138225733927752734396432065062252906648366687014174150836828380169888741165912838196727278765866632168518338863459125695447249397651363738635634319235972715911876)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [29074608980639240214562,1393962748367875472442148667154574142265464,34388009956583444469993,5174360963117194666684139023187884317865040107,20771623995141681014752196869380332,2305130735883110319753539603871075245015386803663471270211,3451278010908712530061440383720428126431117183543822777486321060567371,222562328990027998220818246957725967563097129390532683223889095123963891308891,1307417024586530142936145746269,3486193907448872413047189723496,261155132914114519732607360,19482031696802539788673,4511948260338414803756780876255977475701874016714294974850,5296585977261526810115170579591699203199230367878629972463,13805123929987316026844994686216831399267828170052093419138179854443371005,28559781940606572618662489086286335]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1058666611333546797036057872004114413498462646271171021863922943996871248579748969946458017183175423048558906024789467336414954063589752070863183976267013543796936902334758887879410393481880064147998092170073369991452698852974794677896374188526302666844040154764304622529738892721712941244715253497395853720252328828227378214866424127915835040310567482529218939825251243332859957820637235297170320680055475623016793439338102289418725564167226556874510914701809512775493578253552166092629603133576123130007813590261831731372733172846490340714842649927503449423970218701027981137591777800639522809298030405584292586261727835694759840891341629289683363350098642397666020556421626703670607988621821633216583968032557833201412693295263169394169736687274324313976586336940557584399871440044859961647580755305134965396647559345222184708088235966217167597681026311331813021193971050166909541177015902634302080525473939758560120756918226691734049953661067059824513795374778911646383726893995013154617111757730270435645768791982627490953208336235382625631103529298265749997851274678180194822386267117539801964707343620780135436001096204282757389704035652743261106615867470166192982388581027896056368507442279047475802633200688509536213532044326242029899135523943891566359153194977654036629761157294569066545777305178694967613017138200459761176814817483031792660619554660544760351231386741611352656663062753714149505982095307025757502593577251066426834697526229145919984049018186475567317449121660822815422942788478310374025540224918705915099609573861810909229483324562951585108125274447049363783914763848483744125657220565650634933791410428201795914872754929882154642212642678782255072194246361602566171519697212346271533790399524755069787713783729144436379471273748356252430492067891493160256210886150618500385045208350302305674594344069953744429340315759881868985167120368891991247222553722164336428876315402132855459742269767291810511710393941510837154924172228868497646350906722247073542198038189005781734243352685344828411354503317732105799706646109577627620691419944467945818403717083560448681319460006218974421184840788320029777397574717525402767588194074962847811436061562660139694423001139076002251264574409009379610868713626052740635642698054896378335868937283266783590552811305928081531220233108038190636173639891286671224158494715849703460136906967842544448100911579389165628166780575288317792729179032501984382849054863908082495770965413684254714871059958446550303775352862040673901354173910546806557030079984112166936391539023230387030479647050906669853260784735055117182670239209240474338076199440516160016444204507975984322673951353852162277679153593281058281220977063978538655848339980659039341190410791969338886907891322212523507089558735442714380575062877965099418112374162644964298213597601732213917212986806110193)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [13174649871590045926485571616867110175012071187542463160121296646824776862159733938697,5394947051403465137828936676570783229321545347799151958581,253901430926938898808396343,2535586541190810320817108834875,281388029014915628723253760230664612867961612100852394,83086648750906403705342397664388897457,1257898213499503969488221264567,2535569614457565370476894116561,5665069925586703216749051504324589887200713440,2179025949326851566374631725794,3644709474417733114699528559370,2967198744379531662145305482824868402133147423808847764240,1685195792033912514939362689543869671138866318757499238037890376293190,343775435119572537077578376753901633890783072981506979967549445690090785495927,2967210718097293928690381191897330720833460102087261182902,1685195794444319581327848102856812809650610222540803728712079629245388,103900283913085231603146948551875400784028013264369554004666361148312075655553587073777589301928942591]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1554492687609795793993608882615493997463662509764042117792854248778155070333156954146666223706998942328717771318308914391760410305981751835132544692314058915100331526557320042000907909529163176966249381974541169875349654270820880760077740142612502780948299806247822921027096213670129578636092079109070771454723969487793219202318749005240189124413418121038530851065634772684025490758990374256894379784791215453989852967764886170522283508694079018045119647055654079650643866711297890168107379977934314957919121929639338424836418776693575575755047068655184040218734949228029753943736154683083297713764646298358129554034682281700168716613695819695046680340487809266198041652601917273871849514232559034286257880662767024431582002969064989736037481637135172139035877686512033839863626126158237247170431357071336429706050747697607693978732011427915420636266597888113141880730167188443995209490575216466723409957073627505726993673738495665054274970228912506746436964438844804141532147710286577191641245299469378471753796886759434798469333293873675418925743747737254383355730305401342479537518556268534454037876913047581909788136378845871358958618666013830905033754163916333823295320007617587240177186822217603124694665042837216285223773665204633987063001358094955402285074243842905159127413614855617388853602219600223758978631778427545079189312646329756382401237307423735524681229175189264974704474311139818025175793301958095749535118297635785921629992105068281533286168210841218325005654215436219071374948745580277452041346933723307026698365601907584782041577319400545057238699604188979637986336421019755311767651048861702531100921634553397278734919060781762453875576850583972485108856770221748359354123373982092691346943866687193374417750109927027224262618417384972280208958484186067965674124805465641065915326509637676376957701771516816007461084550090325179485401186421104983736261829344627306056637642840520505114163579283585759463355020055008237644251576300149804795072146465571739936882665097104147418281392119023935548001096261490585700446690640260472368448715577077297125086432152567666329633737347021913316028075909777735969195264707845325030454100241964281292610833759597877504798389105648692918932596717337830204492363012285303489905403641554441530515695995616859803772753031220187129291992612901716520829409894876921156795333178971380268555399141929809895496331833875765807086639979106539692768821790495386054417495947670626637760828038176436798252607508872505896870579963793328721274266035647374739026539551972997294472205111633774420198151921498368803409120312307460481607116826511570386348384712539691064083160010361392903002574329176730316534922413194789626009373407499795509216974919000387902657587436887066789770305233723210738016559917699510523431157903546827473594550529034996435761643453246863495400425501538333485478273602249283010962026631687149708643516)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [205712376908200906187477550504522004697856174060347859595740470316,2967192756241814265509207452097710799871036631403334884397,25111079895158022180427763373867723130572248830598647910653033,2060145019929353439854069308524,25111153454943983743092964574525026345413062530076512723557632,205712376908200908015023630417129915474455450343898248219254218187,5136075552469105087779122855033700577664745385166576345918984668995036,2967192756241814298187614818303322925618915529461908790749,1393355174159955651929680366261417454995244941975240400262554937890148526086839790,217231712940533499432887020665746763593711069767261052069178662399]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 40032104440978095738330079467515458252946166488174987338218457658943015947621336761607305617285673444330707457337963076559296571229942813494479381810256360510261877435928814010417247810043679671019362524789650181603188305162931432328527843235283638295664154537352498546297700755152565033179051502588290680766693083230678257958803530942587024310571672570074330561327343628010380282995805054028271868996887927644547916947959420936348061099746505969273188690758205692768375498640377828414080676424613025420396461270000561083016917833832546016546826048179495304071600299964081544441656680982513947583519125345063288239481214267040125119354790938273287117203669650576807852070601783120058849420212537174219238210919903794184387206946985312402930096584572299655424250860383434567735982888012789116175501307066256801470288140851333070105303075707909254842338315736660780468635485048621579551548146683328829164496999218587077144941286604158278988446362293381153313651016962293773614779673488133313157879003067379645452630264205810269279229170648172926420916305034568859520860314330721007233459352234475935116475081064658918432756113470904114532114680298234680957866503558697281659507297284799520992942323873335732625119764661524324988465402813509395708770702124128231939457558260771428038786204527973870604154972049207495865999136872076377013552785095365716322158631847386592777481128596344262276655798500004748804587836939285517870718885452286679045959092783124721326444897269007148137688310023942630988487456582595716937282216976445105478574695500266996576253308711298239977965918245574828558247160907053556570421430124870287796919192941962648148185039110358566063750370964223331251812361806304454711385450243350363088480791034554786480113182768204090459075409543206511584006484701929175618369847517657617863283791070452671684713200283896192376856705276385043327301487049817236415965332598050371097918864989709211303956693153524944025844675488995055722144704658611748353009335437094416334109626137825702266396145818840804017363892632314999442693875740205837365838904692226370327986208132100818973017384598897086074004324038378463335588649974720513486847873267587733505709743161069967019880846298491685454807430052089564612908495932138165770340132024418205301606511545423616816534665304314592150049686037239616890180623488559141115283466739255928912411680038496983770828896868099583540337288959334244631532024736505422034240677680543340873736026456855678335576284594060887529883596665297194871100715592845028756329580538116560168693940117259880320122823404961463748571196623246355360783363781566597247309041948380404141326740593583199203277025302982477869551090643176236393220794434071900863725270441395788237340082183106780792087097725973894356500034356868669877076109836039828060406446767029622504)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3065272469760792632345417876007945313833449957788861226521,285335421148453955318242843,359213722622747024542400513327830006110549837630037559,3451278010907339414056824547303339047494790506515300387232844553019029,281710119789571284071145206,5136179220060371999675476293756544607147441885654435939304653090611110,5136075552670609879415429191852779053864113279170255214180951002341346,5136075552268237826260072988674244237998163532739473424301044921425903,1188526414779725381285853028339,7589439745735513329077320878085623903895498459774834051342928346207536073944611315711]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 26861248039863328979016978314359749677123881205553206518334656329763167052873289469437690666293620961632968303373591309024116872128188820082510548407839151124681091345830988629934926562784451693681965951239366155242067171140878128974432176635448207692885380296516213749735303477153373485766999747537160570474154303571662633952764047961401451455123578557342423476501514232209538847221387552219292864364014719270408190111563513237448692690354252440537996828435393066827026138629947251275436865214690225897404849766414742114332715676109621378629808278217158683996632641544387320434869611568086574367535384421398433395955308550151760863805151311361659238658057304886228419246617405693692184474150939708892159343799370776386767270329751316071274782590275893577974038134868312309311122012055115699426004953277335772482527028201143033616728741429239485666522537297647887281654191580722506358970861268373445435558940020104585611120239672922809335182278038922521470703828545841320405890869120845951420519707159966883277413587942966754092667838647130847528463731178894891290936485452473909004286916963200186029395496260024063272833898806479244208501664150744086781204058071334824618395639271028262768152892408866635290895170248948361609613359780109274648586354343871172473278409276025575506281153820622659317577286559505803469918554609469859276667540468597783635949689100367929962707452187243133692762327743338850749762049637305449095048073828256778473607191251266014967855971921389461973724180100203669950010462126436272730411741045718137153167625255958397958885040095551937547118168060903555797077775543546725324724053379120213049697864505098191396291511365165278717467336005811901619268537416924280712109947712452590353941142268227591304287143871575106764168135618604155268666154328732866655128639495845316592087644707727886029652325863992405098644883073053632660101389240277629356273111404612623343642324667739823208482899822673577072917525243637113016129157667946876887663279415817731754814836819615090522966146861753197657332308071577993542698782562045818479671927303083632499333764777806668076375520509409729445350492085260358685567921363167288378988905705404727207024279665121088918463228981724365180226141401410113406241351189436081621462756791802139746010719881813835227110710787344143813680469446443897646856523313550632089360379317759993000431621334719369335337730243889979788472519282194004445865866716298654935848862221738855734767435068231154203552206689639669379793028247064117497204756422894696623530705215534312704982327765307028472076673383831166380786059790156275666450124072810281915797540883331437517408422124766218812856799130095011301175866721945429192896574256323201169381368554299828222578784554194065049846811880621432984570925847212766091265272953205839676886237603313344487199780048340992421521339176682480797758506334174)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2535598623364970281461831852129,374178768281346756878102698737896610333294214596681968,265995558306801545015484659,4248764971648666662385050247415,19797771156017880778713777266516216,2139382853850444941245515849977,309521021180690184077533435,5174360963117194696409209141979780315047682302,83085918346450797260202215567088705794,2139382853850444818098602664197,2535598632220019807642335731974,3763491271455481050865130692871,3763488851832612105955277463817,34977260815278487691531,5394665691877166786171188763825230923266286455697698873613,309519841453951931620286736,18596551996449538072853,5174322840856977451371709639765039052998992203,84415795537805400529972387965500186963,2179001756641630293380972437847,10223562592826918151480454874161540,6277832110603618429621242254116124261061280614695433986443,1862084285050087471287615644044,1023691662954196221983364078344059964907918,278645035032368648057404457735435435638467330080118571999126530629860384203201,43592706479603567269206728900580078691936149610606779386978773,34536232504480978461143,2535567194687464722361937256921,730409567712768916040561104438254665990005277121864168,85080409535697858171204295729114800618,32468539656637070860781,85080409535697858466352200908467626479,2305130735517734910420814442267250318819419800559044157938,2354194538799020202067144855410201852634355005095669817851,146228061744358005849682342809885499903]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1890490419667671517991381554921505351128712041965221813090005661742755188369340834825404934448938889337384276671223145420373162283102621726587396667686182354254827007904546573671579944242143206315969864496098014115391849558955302600417054127562157082731927784600431021136085895387234641470179144424644935768844588618347882156288008166748928979947236609390545524228746924081503859022288752744318442863194453374612771410023073053584816374811758242963764041013145215990297388166287254516688117759256081951552592455953582082750599503504202446923744045740144397346320795107199883516186330431605670591449307277072979950640944327084546011334975569369882878615426999005504544209947929471401462385195949107629677472428053989071507308302073385456511972332199303337880274201237847061846633589225244205652272438820387353030837021779452327784508679826616039341659421069545245306643841939346545663238507974591724624243688111085247509611942672222333720625354617354902350115443541923237262588308388678220079638851217380805363785246181495412262129272582892273016682798653025515275673139183455975773501525187621429995794882459430798444564360937166061958564856866436652745585971883543374651017886474147443409518182113184722812547827354539263999166314152071246327907400513283887491838059389283315433086468618579237938244115961153632426334546932864656651886398954651796145055284673610948157750479372483603535326453801771174565743602239470237001868400923572830679785990158858688612636179565271038333337936080447619207077337759574868553780408137330057008308412859476827015769737670697239500921018251949580205223033005204002972290865108102004862566054327846820050611227113970457187131282268978361913247335484745216983396988320770416184235448988415147931442255545842027934813658657727607233392169173627961205937458992545404241547343805356855087010941206746917210762296169249809720912377791180066453142372409002558351290990842412354509013449024130036460489677687337216338303247571464342200821310453241713341021317465551836754632555030804555111114495507977546362454315033142408007649452606210775718110763550881061041317110134505236824358552776786785578646034951566010780957261284251824780609892124922526529967845178678212086402890034206896892069517749477485449594630443187358776704466178354479112500041392310256274226691218660738166823318156493051437035480085742972263535421410340784690200682812308109390245594764476007031198243282570494833346391069968359428133199189498870041925741057066054881229260039480077242808803511740284170819993908453123337275763248050678025056703063225414841656196388403258236863002841563844502063564075961120782111781095814433923395105995489563620769885335067454705125975227943477567309822676921040407975595900564179925426844005605623570606526878691556064729925109195418558938052568858055302355408418817566659505417328311421312166976007508124347893510712590206219675629637147562933849508912174824)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2178924385389571278280120099329,11196161130149509547426120221242460339930948116,189993019275392094370787241635396239203088837227804087223275631794144644537129936586170923,19481311094466365252140,1465890276201089980684429845037,40640852871619103051616832219406006203455648708587413039426705831609524788,287123064924724095604334960205500670630,5983572038788865088123161797606243761160524830465726407589,5321186724033234448220353056378461770344098505036671378421,1198462580962195445604309558263,10883967020294818366358507145701175335596876799]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 24631386952196450411009548820987480264329119334542508509837146126666785534430131214533259558445016067646015581769928713916181414415326159517727823413878760347616793445491439718787121091346156543029544357812224560248222609365998206205115357946896928380143783432732758564364164348002293289719813383557969922886713653753524063283979358375462926088785258494458728211137971900211998570386477901929480186651651526742975796822224434591390201497706298682267080380681213793891580651800467574529771312283581627707015034331196058610039481274886177447032532379221489551138016427508962292781665346423830061003867186304209926094059803024448262361767446957197175877344550609382228779876354966610950932655259121678648396145609682005126765444015481002243585298659671149674187830277983167960139010525203924780281099628621249754241198005448140475961283325207482514217317970114620290630854979742585749261760617760837733665100654226163027519404715168539869955398286048929467163557133463848511566854842073818216005608800940754121914626517319695069824656350919062963492814411213990321768575744044065860827836100625274091417258971332646737991606695179200934959769993448135308179378588748372840247326805039525068973362250431705094852901453487404144770827074700344632101713981149361958901338770140730962736184825421593719515499782260326145821528135233097872112088490968979932560324280448929703715604007256955999879864460636889139250138636350128572570141093645617705721369901107321787508067505507483869767511324319797157222023515285272569365528188415534228660581920777572261873292286398399116314983006452620604820043712066262536006757120824849774735409234568917849069289011976660307007210009334264211901478879920098807100463436011040731609579892717974118182848940704284798043137246404657015009468478051063698643495841092457215474393207981067744528056973125246611961853330835384135489227759375448911068641278511232736426630465833541535221503948210731664229412610900231133242685774673582848825034071358236029671698999497762867039824885903687611118573000826549016177907049338081173222119151132879001406684920673214399759914149056048717279808188399032810133909809726510609712539212767014228548654379219780330320181526999590301910690079435558898956761616773428890450939400487612925102755885167221002668337731979086822795725749260798633300334461511444700139626544985397181067538558297368588265402684323370591021865035332242524235942082460961559637698126897306884659556344238662781822765938961834988957311163158374680329138317223123525505724400129287623715333182482406854235574531888728960167587573347372805982372872172561080007062693773902402112612129440800307812953238296161566025084280230270881894599557817259747252209555289799638784321350002711696197405689300775523666034157317806028556494818626255129139079582732)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [20771534832029731627527569276625929,2139382853850444941243904975914,20771505123888708074341511910155331,380174944614560638774938859193184476283526452909073488,2535528504486444453575875585105,17525824338742845138919611322623067,646566867046562501805018006712341992020201014567265546,20284588605422479766244762825155878,362206146868332000172178112588284819836272815204623774,2060182498991701489093278459295,286545675079834017578116513,162184964378315538614845519551117321634,281388029238004749807228256142596928324745611419215269,34536322565478410053030,281388029014915628723821707326946595971713421656876480,170161143213603510025399855116448654789,69999266290087253384617845230315414380395705434140910215963096978535842748049793527317478823099000319]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 30250233429287517000316599840061370000632605647639752303074104001355750000476836294695000467655338013511970899087266399629763917280045121511059830359950592241648443203384843065568629792354700964816757876991177094511348669403375621474373364169494372091643921942726532094219417604283829351383248281564932924069480235165419720052220649993889577171003187524578238850654117248774027773157608062279154857059042760439221988491295744083838961735168489987704042955991745831689051898063828729133704269175036493103506413333301592635034520288908137838079547850917814888971562937484064648655438138271485611443425580214140696555752146230969315066645399677180904764069710763725765291547448162577468931694995827566529425029700749842005753168721837487660033781767704867196171126781501060019027862558548086126278031058326694673006648776315251917094397536661859708099303688849243135094554257919794786319615231116649882392464054604846423872826226950861950880922341755214802696217048655678442974312189208497047701850828241775271206835884457187800106149823413916107369236622988052236034422967118121548319262904904736855701770822704384955971960545360807861090843343381833545507852212212233603438179712561427474521309812482069446662035495352404384587905122795266050236501298636959978965642451892994548467981546351214565294770237900539539701725667707879997460321393027788595454418166227177649566230959557676324877570996716759914707251271354787681670113993764793246760096589292668341420963228355405906448111740604317534563337822176637044268719697745949170957574855533089589826119433850151212547527611226363899260133062357794798771290982877498464982670933795186062530541635886174959213323596652686013654197103117587995423546174600022793348709502733958401190945304314223345195947240411003530154516597756825328623078609486121122281629015589362987309876007662098339256048049366194301352588761333764129368046958032664501105000529202884855837866591014428999898360966115547568454979878137053404024551497436032519121727476557948791425139430343872460673502197763681617574652026822346101734066401089699267766918558244844478177149270451511240971282695656983592202235917306940531099238397686967721295781358643108228120580776385007319418098882032608759596153797575662419744614272814893519761045787307761796899709582829013541635832487271153194549649280515203000972425650952588071702445171112235875214754123727239221641067793060057351203397712968134905129033909938087104170513057111330965377490472990475699796591885804067639556363794653032853241454232460474740109500536957204610798555319347466245774155738239714794213007629026608702425275232673260993570204331978270740454091597769245972776259502393957634632128448580195110020310021596258685455010043666487974872462924915889581197238776034250049095176545254560346524959404293319811222168631318041674097)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [34349124635609817959381562528157301375483594827375,696982703006042657753380574843540115318384,28041825482103433356915,1277706463496971831854165354101,14026033739559966451466790154301243466250546575164851305852361389342090876,236630168396481928782963299904695985793,281388029014904739024034146872560078304242597969946242,281388029014904739023547369042072438214067863939081860,281388029014904731047530317597880611005777903695849093,338260904042302485430046259204755479076377699073287814,529850250163088593255796149169486310373259013957772935,529852442415544589610173454696735384797788497856587400,69060145372263533224230473328162295160370521859721,34349124635609817959450887170357282670877945783946,281388029014915628723334889869079219549670595513968267,529829423764756627889211746660620103340228916919035532,565751672508712890715740116163953623680352082892842640,529822846650538594055122279055470150462691119905007249,4305962470803564178,3163444975115475950409170980695241129799530877839579702931,2972677039846909588,27156814112127991047829,37966976568088406052300308819933640360110848516623651597084310,35557771199707321441830338957620360150098133424737168608355991,36012007788691680159384,49618895952701557681740512404596520728023692206069350662301337,658528526840474461202537690891797307559808908008777370,454573966497074688226551451,625317445856059864635145582762583932568731782857496648591498962588,261158970233192013135505053,454574852319145377717315230,421293362816406950877983878252851461554727978379980223026928182946,265991426614281858456250020,261150114426746624975333029,253904972629681872006571686,253896560373899528607065767,6277628576770347997432662367520686547765061986826869434024,268403669200385184256386729,625316842960042151046128578965290750833746861986079047185542047402,625317244988849236533881925657552591081536610071921192801818273451,2139341748600771847676545263276,2535598628087192530390775522989,2297844012811094458693144176302,1267801729533547841065360975535,3525783811222792113375952398000,4278467070700948196155867686577,19960198763676741543545741379397298,20771604146999492466574563649808051,38873021591048567848504082611774772231883540204804767122297865026456938164,13805016090200647424291804887159938274495313548308183590977493731280840373,80427462463834197409725178481660716726,249922448552422044208484159472370607799,374178768281346757542716855086679575313872931824756409,302804980373313441042491934346677218273147389179433611945819924170,3089798387648668928219857230074549595988465151614671546060,295005646213179890418640599,114094040792,111947933401,32468593693245193643739,32765308862096431933149,3776512034034956328602904243927832613105932483034708338399,1584749439177856331954713945826,303472260372298475667941092,6130640691990395880662031920349773675195273589774075717350,222464193483615634893596392,286547592640418585009415914,3763566225299019050816625338094,2979411472317904168333220350500995186045036037196442184558290302822128,2535582907033158461037272196850,9168718846787098684572162750736118,41964613030251370012773959737233980113092118889273866400312482736331974392,30507794482909274384905731513837306,14026033764246351730543617758106968932682562462594069597553705568635610876,14136461715668630451631134376893142241715665424422973115978156501689853693,2535598632218290407786259179262,170161468306616958448945092270352197378,309520136601859292814436099,295005056259649692946294533,28558900509164714133658722028545798,2535528504485291532071268738823,2535528504485832034396907988744,223678138060719571755394825,35130401162714250326662263813990154,282920816586862700989277963,33832327020620519832999479015532302,6277832110603618429619912701552257204857858281820595742479,33945450215193973843728,6056952209848760799521882499452052179197163279098379921170,696975387951878086046796524675807601911573,525619979151127,34536322565475725698841,28640030157249989430477396732700445,302259497341694917129955102,309521022099574049157310240,559522975822507974100159328433941140901595751688101692879669978921,85080733895791564791943529023392474923,2198811229291168968606778943277,2198845085706867772596064839477,253896265442083553451730742,295010368489570968790263607,2198847497065253061516075755320,2139382852078620761446905833273,2416724938961929592845931702075,2416686261009979848927722759996,25962752079892577412450068074915645,2139382849865011472601759639361,261155133310233358740514626,2416681411728744586536419092291,170161468306592777276221595897541125962,35080232304323364662928839476291199907855868258127,51428000829654163370787468790765195899900294553131923894593430,210650095783715680047288624363946501332642775661019664898915985314,422919982810895727111495206168583173830090387052377244421782136776,15603882792092701363923839753461909228363475382007826958376982883003157577726322436055,70273640728009543321129986884995016958237504989486818720643813152306664409767826631936911386616162286,28383270300494755880703195651711103122258090706935149208333372411756046335]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3041061133398635243469729269422182877186954141008807231997233551969297742804498866294928834766809025687354982355917355842980105225005874283127386660120133950068062019988497882288378471040165630213940918811199148121603588253899276635627850591340442550062941797804849540566275151921349734306511893003867327849405287143210109447064698935934343952625338009911440850982388256817381687013148469629641418599671671411944490976057561837553397382374515211389880605210411307004912284145446348346007829813544006088098506732331260291322301624871813683798266640032829155591472117838391296845998883366862071790001140727299243110027031962101408941243579971178670513409921727543496302291860339594151922737231371290463100331637929112450675111346799504811657509732285160558015560555046409156674331202490688513962504537966558322844553448672056258841308096203963139019453799607615885800834446914658812218756929558149467798871379165302046423609320253526928034837533138646978877971223263877971326016589764393245926407099423359610617362045802392046591821650330777033518421622244584042704067057476227604269496206107864862987920288057334803196312936841677687124603773465937225419684496597510442810530086281895077713713093814717612984638939116966562946270913938024890203300737750091481630978049082629637137272161853100240897321397625281655205626119433198516354982723383398460831194802920033343633237835329778260856759426893825003870628484954232833977138251032231352848610721478469774800036162482762699280751154213610399979387054726936117568781172335899137754500323437678285599301771616830622057481146252683604212509010944407879497577463762237348887561064073111179542485445697448520968699609422775342474251072184282075478364671190205564679343996743706021918789129296226397915807278690714678460247029333167974156215085961974128856425542499519505187913621390216017744714927600794933414545815140956513414579204301355772397808213065516115081203269619884415328065460510810555374704324723198250478290689653117702852652739590051480533179807511420734293509469141002278567879956183734604413947370484737970961181320223890066486813550747196383209574502037256541122144394228300014390200482439449854047234187638710734250137109098863411350343268936168104056997657472322328966291655567314518867787347807126165090378489385411287064030286038980940991536918445818674463918171482485052083519789368762563817758654620646232958379266547025190395528197319829052093042420189421005299848035453814631460431978001037520169306066787273358436827132540161423604023498599549628275360728706576048647771536938649398588606777406499263856119315865150802997132288471513391794400748673071455601092991011228202540713851838230852895831037988078065331271519061536115223851559521893524886866251028303412895144473262920912457875732151819185695011063966768536350178278373904425333385907687450729508291034728246091343892287985657189159353740824412961262133558405223250467222013801815963521263837294275026179964315553323185780422600960333485949908904307062469981805445619277089826823753117262203789674910038228892953181410937040150683178376987691379820052971517488808818048882698850962329359734566342665161107138399113491107622516669282585863383127151210046336350602056725637684755855530540868)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [212686864880023669134244268087117146202,2476109800747425235229465274532,7847317132555608342754781127698286363026113341847342868647,10618069070441135398666672552786045367008793674755295602856,696962762638935159077170974856112061311146,34349124662842376523034929994588331565176347322543,14136461669589681885367057005107117373646653371605832810173076405965973692,25110785656014175929772403088622427828757031604365469830768932,20762246051664646876569265908054458555894497272371039474307994921011571019,3367308141019678125708656044364,1808325071645133357041188565603688597291271541528307913652739969036209678134176144,994182975334833966649175742616272712521802523573126859493613130060920649010773841659761420733,994182975334856202351351979100630922452369644100082976603381871258044442986201839139649907182,91354290279863872790600627371480834086513543113210,383165177455237730277107754646930306147559468702427647]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 3016617234275016568032135542034948172918405970699592449795517732417368147757522802242305246762351048388736254058454202970687110636851083867050267169074778439207502030628775049726807870215297431629887275618738546339938901336367837310699108004739493210711727562319675045277983095361504277387363204370083966387471227594659422364725086428846411397448489074239999905480490708479121491059105422427739214468834674393691838947656492211672442809682977612700922494281642715100147602922884480630250846215336482517465200743838710523551181888497100706237869209515933172686717841618055026113904430704375907098099107145895226332641468801662818056941474594374977684899605064489355178880063438608763272324226971733148507884189337838094796596806746353211325610646489307267614376498349296108181064197136382936001631494102997596148742754134095451811092935905965872012333533920740997258046433096206693988999742568579078381268893069173194561098641384669505729270943075323152440128147160189574284849202272211983426556731269824814109313540718895056087157953842720777245943237313897495587649328650558730720003866983727840688597274792621649871332604134107028151210325424652219254600756202807785690415895942651036047405601033890855772958148741632924711059909505914180758747229881279426140291233619243362229563848917520003833740640708742146172420365531181284048722794982236084027229237440083687368862566372089760925526952838282983213654203978960987156544111560023673040920098190497359537805419143283065075953856249464102680220451503286256202996648145803995676409124802492538051811401756647999051521168731626184976717104486188666338788546412036903333804729095446245816431968906173183028566030741731136195453607344032124067875046370861676890320640284246057213612622542251639335327390052986310428023955240214029020816574483897969062740687121324509503737620219174752944602177280088065146952270761984272153705301743822618542628394643559042831744003622614008493311362745024211732627598848062456179356316282763975401692027398100599836383751680233477469107732512566373670112534036721390578627338227698030734803210591450229561550910477789673696074607494484257063485673035420697645551065576643579385558532788843943268857765196766694975925837630393852348741459993881990793119879562977955737971167208273197784099580375229316880668381453219279166741255971947063675366894038068335115760605602290885523728283447631561977338269739895409434432627017433543967544509467262296534424099524749730075246075551039805711536758213892295289632380635007226213063064970695179269189593062018338171130838569852023172327641337182313249664828017741082293143497076088928617895760142202723005738514869125204706040144965650066153895191463515476541915014000675374383652185505427445951306962580402779627790875584626419532736750535979306734889968381297532505)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [696973396706349784441266505570185579653662,2416724943979443842336330508842,34015000954729020240874053711762354220628823428344630961832143556710656584,2179001769923538232430102604616,2378714467452874429245395791762164347609826509331779185538,1712162320317361748107017104122460401983380459137400506231687527689099,294995610878112840958045095,282920816586739540652747688,114901268650626004702045860553208779279100461619852488800543747816064316238801,2535552680640932999160428194771,3089870224108254685471645801443951050005685361462999149524,26946129900195901132717622055525242360580018744064294866766531112065985519,7810468602208479264648372343272312426668081368201394406386833930702588870784068173256753133284351]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 52292472379690915109581061663617717534709427696728624698288706333947100431047046711493189524775361674695418536539954238537129023240334946349693610809081874354005630222883298796703713787156190622357119105308392494042895046911261211727673656059545850860533904964687384929084534153008344784237337648166924100709259406712714357948131756675449138955981976022398057978486362863997218732444331760931996374463571049536354340224100396475139493275176195656869141529501302718021594126841888350186326098159981323055079410698380536316112513554853030363677840007625279965945747917717577629177787276896276063346891772476149136204704820844536059635603629807799716126096132556128736004927842244290743568966906225717466738482770800197648647920574646067554351644804085965589787619507994777271765812912635843794868255183256647294242527715532068977201571535119728803062078322379710797765321641058243219214634111599204171941860190832179395070654915381661632219612632403837052269381242017045843987943340124441538301717339625979220540820050913118612943767305243483807309631182287329971132275292905438158255474793073155066866453296134648656908856616225707009307011235309830608867501697892389469663418464991516117382923209298867651576014412262136573964284797077635136294375622284312938602656099674777866258870389339729311799701337797243387052301628551422908085504076512434483869268618386922315332294898832370461523926551532794553488134234539362169407926532270503687568830558722077558898448177231461658007726778364338934427398034890171792393113553155374191533511234663990479312138213392415959583624769590559827977691803834410559136408216916777468490098532674014295469968949397341351838625026150522607202688537195480683791299880807766798820752023337598133234553293596830626473507416529893722697889455785562885416052564901374449948076377636173155756797176314441650724985542840146740383268425419033665772688582477936762636615730322872709511755921824106777640468829240649285131081003961657012457047982612832117823933486777715190975130925329093658351322297389334420975250042119431794749515871010886652258776843177005492842969169378528116700343787005112330420099762600151331923504136964920056296538993136429493235002664001450789065449983247256540712153206272956051991093571822317866486071310156853461968232878255074221417062006488614375942399919847176129070841975361621213281578267598132923654011469301342646820174121267925163877642067101787462547112185561339835575498979914722606409636593450118419733084517103814441599561602779541368264968956586663407250136592661121624811171029149642393387788723310569612485033183049641602195018523824314793331457656583794097811804116109365616817281233039385480269379443499351354809619568893742833618049112095440221767436731738905575623124433988329536941152200020600076151690713111834773232656462833016481769)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [249912469606897050685832703601142426725,152332475609761617923697770,2178967915869959563756218248545,281388029014921073241205624884494633543391702828608886,210649694122770387572033512936062044863257051669935256726499650989,209004190129407540568257942126202546359548997678072427172954533337,3050435389646270299072333770202,13918056536028710241547044928701730124425403378938641942485840225963419532901906596960386980933119]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 569782267926570712507898585493743752452520627081034056823001383076406831511696293357486915155707486391281368596922526517501032687558755230242963115346508030024301210579611832154803163326382839487058965542367012647634222896894851956947391864138547838336080561110406737418687635204063507280218131059754133978283886422812976588612716218319787702215881616781200089313201905710353971167747747312915867746730903486512918326329824552434679741244022377222768092839051205528735797241409823045257340394479493448658718043840579566837442066387057284672778743718789160115706703256811986283392716279706709184461379079861489408258945372980853777115069303243386730834350783286324654899521927169280812199901594769665727063152073111315877533672591153138082392316309998216776659746303890975228559588446664432261201131086859980126989887756376094735859109882795138204776939029756179100253071640902535158792836094043260263051294136759263748448439755909202177029373694145782215965673707830843362455755727263073568334009000446261264185413484372323406474051936899785933818366453157619438682742031916719260788958368824949584922098246091711945924075681644494006329351611916375643196488853922181947630161282938594200693479433977070701823941815387154564416804754103665106465558337226110160545311839764322310885448234678287249203365357395944673182382017201433573964004966833199806322665801926145734707916536582113895234711109198266198866624118852122249826497104464325095406781180077856633649858749908680858091006083608822625050577482408294770800224812096429808860629345350140070746529060201694148947655245834333203992743701598888144691525247639849616674080003072003828817865849297899578505256769719831929341949588905864831206861658085859145366139659854850708961484102541849668420700814893907143028086449916312324749053536853421876425025842891571869322711322363862478543882813463124138479161387233918874507396862436854430752808974929641405132344418859971169910582609102982995025533723761558223993358901517177532496543010158201040550489468279654383150021350474903713550794931736538999611280038190884485603504782053701780617949924117022042320684409196114234521894991710981450822523432641990709683004823766090304225219949954582612444411442496221322452344197496538984891153166034743572248453602101474343429323977029921018360088649368738031703852383958044033211550746051958196289163354491112357182699129176957720321222155372009662343979107028629023608406663482225453379761732345070441669130749719319191528949039095662962494035922986718609387535678523890914808142400339098676630038795065338711662477550469676116717547228580055053834842188435606681733869453568065407764400161855423971524748153800912624552836314345032703465387077840442152185865004062881313546813655941280295963940698363758450657208493444147239977004681527389841625421773647522)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [34349124635608487433271935598841158569906143391570,98370742144527279579640806432878391124,5394947051403465110595047424390055679332480270370150182744,115805894293841379156167615304706610117879513620956727839402336667522929160112,1881862310573575060661037985746,3065281452150167960175300970132597098115621449190938406909,1822441183669641720330663522303]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 21899324683151664364836329561258807402229372718790580470954009613424225843687331465374054001025276518850247305082667546551868283042338340007394251061523388223381520136105199228029409439096246547960811262011496234260202722679581168073123887390164395437690105055443301472012068923679560450577270648992914587842581571665788039931539770181888248480388547752848050041479256858353418009695957515630321860536819200507741979728691689446373250898623716340608503937209731545432654905103977820743161035569382527188646144099223112920840421860533850788940552981739063699010538944860399909025535987404984555714829585209431677976437813423051649209850390778313600001141972322858916179955764738906907607768099787300501711583690234402581885324165804488631703989109715591683696184378951637796984934318865025202699466636080273173183284724813040953829973801405506591710204189733942357115988567376276813669915198758587388591222116597184462833484992504457707581206039244618026302999168327693854495470358911860685443235896899904104186912578319639478890191168854542522184568193990840506762542579496098582056793341461312903039419148005281305584461742979737117945460067880965177553667317229262594317899688238167863644143623327293127805548876809015793909411702954490287574961699699957194204866511327758343382212155216043284434411600972252751403210910240996566402748840031048228249347466766077752851532063339385872387391717793130160794211192940141458568374643568287389906950316714429293880221367928320944978045669911865374330246491624219545735050947555393967058946697970671176799031178396070111362128440579864486639374279748911856804241998167318631797167749176781656357377520474345966116312340133023927588353445754631271014910286757624022527233652849749511797041277779657884411697826323417919451227480369556319236022365768158514927026937840811825606661662174036230675554136007044609169914062127504550587043713293601381418655547452681807509703733144885600345264787650125180986861838352501430296470679185744270296809130766384516697730285982731334381547755239419250076187328850452394285905074949806695247074502811452564426807310581651656120688491968779369840753691578870832134113796358189332756935990585212585148912830566249257914145606920286778876773403786716896304410452956331045878235179032742307210240558557172795440531851891428113202157015609350964257211101263316032109103921431363354909913566761219359141878144376579020603485548488364103614060359181055065284635808364553996454857800476974986648997649433623387536769349307404627504479371157200001594824315057412257185739961424503156554907337531239819733792000923648943840549412444488178476167002412903025380391527378779076721318302613865373504374596577135203551524524788352637616917566446786823173675034151925258742963342719700554598349256372)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [362206147002174592957666974835796388489790493575770232,45676119174969086370553782850459874779110502985921,43849242128305457722799176809564521004540587307403,5340578774207271831910371292864618069400926358163472746767077366534870368036680653631246133522832,380165078987854133901106839185575486825777952159068591,658540584585805253363681893853915295352465905032524233,25255644277202251434315660773565442527948818286333601484888534051629967789094974157261,1248192189176782021130467761722295977330769825091449343]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 52777149761785889563567265215539442176364697968926421379104030563693092830544621362329290048887871640506837702548218390196662103342430264601144944588755026879907449610603921145569787287222576024599781933146790145892959071913340293195000579550660001254442505679322940978330170190376097056638771934930379937332383631186566481852730073252370637670261695488010640834908226117185990153265068235562447837210611927385196134786126131626074173835196827912712038536664514301563983683962789393394793023639516170771126587324886239751424530046621276254789951010571690809516066712569660749643929306707304876048544813037707360711055849205274411115156426077294389213590444410505606469737869973364349922579626412057623687724313688239050464107408280357862468723878311759325837235722042339911903294433017537222318431637762423076686344205884528170883309237272728285451450915988659653520244528833643271709555003692783321941138751981502448732174620822976057608118610843036340385158375937105328276640154391150968823207223849265252656561697302301953827383165640600835828118017827637717566308716852677324894658931083827425364019908535440083844526096656282586921124443793287081871859958946922266643479858303390782154274707819889577146057186299217698011024479548287702001116063172997962133857142264310468133937305116606683253787130379717508955522830054607787279925622063606691165470766975013067898548392902891853977415312895451683108942043909263457165443189717612734784440360434568734253420214209995696718493320666568939258375079116413826050517417851224560646509142136875656353076507864303796082890555742145777944878430824851544250172492338291775894086917498538344927426384978751527381889610060770204776334292585213543817793131859027680669443818994717473864381044516005478173319635423667528641030692333739968696456171856034872162790955786618607987584826198201683604402493169476878034802807347418004640315533125204054295675772159996760807450302206765993134245789259189371602570516996468937537390252406278356570850905053249023325343774349553568408613795467315461109318584355534557131850423677793954020007711556855569558754313644328713464441176897715029319759042820532875682507274428056221793214346029038313018317405161343696815383143274112479513821970436262886093490318628398854481530247376207473997524078171219389171033501633702287903560668487949070628873591103742536730718538404635028147501173362427671463568692126269813523900840628710098382701759800304944688411481781593789559524779618947962236926952776253455808032211374401475760259147043718694013002277212603476014301491805881300454710946981010140795683613771787297884810560521724255982495243804732741837671144029729147738579216124051709198531100836998484291238399989474958751495414240909053092866760668832443356473118526598184814082273951531070917856037632960533410345971744)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [34349124635608487433271935598841158554511906861807]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 240 s49 29184 (Replay.Compact.unpack 240 29184 21239671877948290223885874948796212583547608833531653855188945007803000567985871257979722522663454692823466460370342393816731264314595504930664486301135106705642199781629964659474850519651410513031873108272162553915971098600185975510042858122925701073754057733128095151193684379052852575322908321602610882001214177954425222157838558649819426215161556875021529081739734224548280841244919602946930366737794423003156062268510153992073508387987715140477192655742276189292577270386769411184661937323331226565734056442765780060184984172268715270245129212032472333133654061080846953089225949551462753017245707000668015135433983346035806597057100863121896595854976285873679785258737123002646134092010128451232364827611971501360105470994339223899239540698462440647458066438481905746421047147080292629722686396486957585707478864684120590441725874352353397424134222654800885096880627132959821510178613283015142557229132582406706349155815600056532520431627189046320795470354188358684913559496434036766333658708107161003142450360114303888764131993285739472659759918244678605319610238701780458057236988522585459263072216232429604528954284921767351248173107994256628020050596103809750520123272607436466718102582888802877521911023347624882570612398981025411108524058790353712368577500476168405239605)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19885016348542986567758921744 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29423
  rw [show get s50 29423 = 19885016348542986567758921744 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have bit11 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (19885016348542986567758921744 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=28 ∨ i=30 ∨ i=41 ∨ i=46 ∨ i=62 ∨ i=79 ∨ i=86 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19885016348542986567758921744 : Nat) < 2^k := lt_of_lt_of_le (show (19885016348542986567758921744 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19885016348542986567758921744 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=28 ∨ i.val=30 ∨ i.val=41 ∨ i.val=46 ∨ i.val=62 ∨ i.val=79 ∨ i.val=86 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
