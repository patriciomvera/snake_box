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
def a0 : List Nat := [39464374273,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,393666775060499,14765297684,46981746709,49129230358,62014132247,62014328856,62014591001,125355332636699,90169885888540,230908448903197,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,512419937161251,406864672362532,512422084644901,512417788629030,389274098044967,420060960624680,389274097127465,420060423622698,525613539889195,420060422705196,525617834987565,525613538971694,420063108370479,406868430917680,543208410681393,420062570450994,55572860979,63089053748,58794151989,63089119286,63089512503,178141555494969,239714206650426,169343313154107,459650896138300,486040249208893,521224621297726,486039175204927,521223547293760,450852653797441,521227842523202,486039173369923,459651433074756,490438295785541,525622667874374,459651431239751,490437758652488,525622130741321,455251237245002,525626425970763,525622128906316,490441517404237,486042933760078,552014168559695,486042931925072,512434434576465,525629111111762,543221297156179,512434433658964,508035313406037,525628573192278,525630184984663,521231601340504,521231599505497,525629647851610,525629646016603,31947657308,33021399133,31409672286,31408623711,33021464672,31947067489,31946543202,31945494627,33020809316,33020285029,33019236454,26577834087,26576785512,22281818217,66311589994,67385331819,65774129260,65773604973,65772556398,67385397359,66311000176,66310475889,66309427314,67384742003,67384217716,67383169141,60941766774,60940718199,56645750904,302267762492004626020765817,274910391472250,266113224183931,266113223659644,266113222611069,274909317206142,274909316681855,274909315633280,257312835670145,257312834621570,257308539654275,556419732115588,547622564827269,547622564302982,547622563254407,556418657849480,556418657325193,556418656276618,538822176313483,538822175264908,538817880297613,279308438048910,560817778692239,547623101763728,547623101239441,547623100190866,560817241297043,560817240772756,560817239724181,543220759761046,279309511921815,274910926442648,279308972953753,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,3723878398533908750322635640994,295011697808224143180173483,398064284766385,25962752079892577304330685226324147,305892473645230301950415030,468440545136828,3909592922469372093,2416735833167861125340178550975,25962752079897299832967334202347712,454574999821002989960433858,468433028944072,3723878398533656513549465063626,130083280804198016664320581103066182614669075943642,3763492480381300689685440237787,16950504684325989337030410764894259761806741726,27585315141255268490995351576252639,36011917996005155180771,28883389355891336869634975299932388,345287726633194,111413072107,102286266604,36750057930947762262256,113023029489,102285611250,113558720756,99063206133,111950074102,102285480183,111412809978,696981374102783361978077160749058582122748,101212262654,3733781917667420008022474756351,236619865813851644096680911161841193219,32470161148251430588677,295005647095979992025796870,297431763849446150641553671,101210689800,16771336546733791791863159814827680542777676047,112486027536,3733781915305948501027127824658,3477198968457203987,3763492480381300689685441286420,3763492480381300689674971222293,32470107067667943395607,4053716909859475736,3909597323735077145,249912470448704741061526454027306045726,111412285727,3773395996563080669823899799840,4179440331810156906986159477029,309521907741522755330183462,3763492480381354750475570647335,2466237714718169757560147808552,2109686798245625031410036543787,2468265072334999853,3098725050708693294,114097164591,2416686261009979831326678323506,295012731510465797989470515,20528215269236653302680787537269047,4107722697297137977,295005647204097169408266554,567352831906110,39195906370,24795162540335207420227,29517817253581004345668,29517817271173190390085,324003336069786156507730246,30107896891158669955399,30108185147923100733768,3711348765417247050,336094070185633119124132171,26861305980577678692684,31584104822205959606605,27451601799733551108430,32173968282603196322127,32174472690159777059152,26566410312165588341073,33649960036470056161618,33650104151658132017491,4143711926126645589,3351060798986621271,4215751927441756505,4215778316257694043,120960507810140,129756600832349,402469848453470,411265941475679,398071264022880,411265403556193,27452034198080779260258,391706724319651455163306339,391706724463775439332184420,33650680691584670011749,33650536567599693697382,33650680691583862575463,4143764709665116521,4143782303461773675,4215848693592887661,472847183614318,481643276636527,468448598135152,481643813507441,472846644646258,508035851194739,516831944216948,516832481087861,4215875087778287991,20771713134087215073809799312281978,2047375332365407694500056957029581749096828,4486062474086584701,2436561010782828160068721873283,2069153403604909313644324564816465576989061,295012731618618168333963654,899405343494535,111411237256,102284431753,609134273761676,19798018802064361204413032713818511,37635699906033354150289,2466271571725911845520245133714,4139811735620833014505708589459,3050424501049752422387882791316,2466271564641623431916009689493,301058541002038669656854936,3763492480381030438512956445082,459410703171527897864081820,3763492480381300654490598871453,10385851615283155049269660640612771,393640733708709,2416744296976998177242364416424,30506893365320402961585727690510761,547623098323370,275160580959274943604685319674409390508,251482546378110312668205485,113023685038,468448596136367,295009336769018706898129329,2416686261453242209024809800114,36750256177291491479987,309522645467146318597034424,696982703330798930958641621352487905661371,696982703574227489305465317472948042207679,9679683183549491135212634941889117918527394249,3723878398533872666537954480586,4233764126655844811,4630230433353634252,88066000787961100660617647260485692011685762961876,297428516934245611226206677,295010370129103360006689239,3733781915305984529824146788824,309521907705489559727772121,110339330522,110874169819,4110115682525797128192438309340,2535609509748563508814213517790,696979375635865440794415236090391373353439,2337513710559841927693408276962,114634297827,309522350427347328759075300,115168023013,101209379302,114632462823,4228957926297193634582754234856,309517775202462680950510057,37783526058004213338603,114095854060,112486945261,3733781919438559667069225144815,3525797111177821447951516570096,2069153403604909313643881680776333404279281,101211869682,3535711512562530955135843832307,261155133526665655663464948,95841587702,237277583079404843588110059891242177020,113021456893,102284038654,3773381483992360453135567819263]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 1736124701566430813389735279212142420253566828038551610833625933172291536339502043739309975851852005711994368185695912873368743510385902554557303025114455089541441947991413788784955891268939870682383137349385525310035082930837301187275692426949654127378629886697297615530579945948206376400463210578905776746287537851749855469159585044699036388529111766367333372551837474253438909701921600725160545907096611590238937104246315819324925385425508400068296018318081586363056935918494688867385901996131798733940214421710657486565279694157961407832158624029704790262062032683232290770608413745129486413208014109850044309659007856579568136800774527365275828331859211640796831501378019529923648257678760579819475473082362407082440982028595946596444939717177904275141624388376553451466634062944634307285221233684847734326354858264337361460565820139045426364292883867274605251834248002618231059526462519491802549552290595015475666917450173699339022951181374357990171877380653955550751987261547038431119061927175965377941104745387758299020764477815512250041035266566721191555425307784371561146725985809668632873587096402701050673694540958555790732882606439168666142003029825024853669641830827033942254784166436255108972481662325433847310195740757755870642991414602144140182552108784132162350302859641341861017789322811540407797455852250437697881498232048907741890156374417153342967694178851050917148975046252955181704683411510438077021234392096214550361643906870524014352401890072581684374578598898634771589229260252334864643515428253525419161276197182079774040230789825824793078339295571893224621970972569766583484077730748006958863189166021810730954290361527458471843923068182515074960685003393491016062587252996887743068474379994207151712574670476858697473740569487853134780164612743681940459841432620426141864362137119588831758481820118170336315061127805964601983437277075160073441629519510389481196531322755178969396620013965248564620493808540887572956444489364187234387280626223503679256110957788858574578136695061305146725561522595019222933796861223703583671310101885378420335228640219073206572803162512467488195149857103545906227733493031105979105940086936661799500328859381234797715735920169818190005108746309495698416126548371710763454929004488936437500655955219068017480218291204942168009583628383594243554863946412515361904583941079283759930502390001518883965122505527598104030227686596823309656447033504702707652007127049238369643276500270376121032445045876728975354869128088311666524933309499549486120045528040470143526517306882268494003267731823832953967746717928243394810306330922676939521965244717480785156498266477066685857439006577874501265240258959998503709665000736825875181098605463509884754167364844305846803498543774189701696252379737992002244527188011350379036861465475698207278828936741988024606301290803622806501807131750002108663854687838408113884301743660635961995892152039279698114627133448799192224994208972440590237786980525053376377258937061925538807084878819398484131086836248791107283799723766437086031260492103434372374635913452733896705096273186820723309491960669659399976057597665740370950278108626826841883290453777616085070086151566197424990462113287173902871162454839932996160672212760737364228257484916774486565444003788842307021571016632747422144222280161430995947997162784950358550749369215668141209983506900352084347753020787673077486060335138011092069889573162995309396982782471650785199686058878780561585389089895240962546618296667780232034622928461334313265684185761997945050283313515834546960983528779604612812428924834578524767367145994098461232651672963947214329002301920205715739124796274242959076309865516577362727995503600539571866458306919750969311612507181527921822842547660801312592260506706721375518582717862245483526454747056302783776611081201140316570858057138179641652012674531412149062711332769278733416122975575583531969774405071337303347144213688738419120972000536491560320598276497913132514397656587236726174288461630094054809819905721705460766051081078481610145401111954426551425789727497397654442336135598621084092109519832621594590895324051797408004236640258)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [696981373615926288814909220071280999535108,2047375331797450693488095628601432407675398,295010370092931609294213640,111949287945,2047375332365407694500056957029581750145546,275167477691614204853775309866681635346,3486301506421700763510507573779,2466273990020326953752115188245,28558900489821458297982288225145367,302259202013680962824376856,301051014243997462827766297,461828554846755158853521947,3621230590160048668,2139420336602033732033748537887,36750112053307322602017,295011697808224134318658082,308312834257920928134238756,30506001942105612290022095569293861,3763488853161065929439659823656,301051014243997454774669865,110876398122,82955899435,113022505517,3909566521305731632,4149686241715012907255869084210,3441099793833660979,86177124916,3909566521306518069,94768894518,309522350517476503427224119,3333000191993844281,4558164037853516346,20528274693979708235415442967007805,86177911358,115169989183,91546620480,111948763714,101211345475,309521021829358088429113924,2900667845796958789,111946928711,279293744178296237845058127,111947715154,116243075667,3441099793833464405,543216461877846,268413411711560621195203160,538817878430298,2139414284149948771611616121438,309522645665377284733538911,538809288495712,152736556182827011896477696010168569419336030360161,525612734583395,101210296932,2139419128709628192471013134952,658863766751302283940482779332308317639275,26043881727981985266321210938626676,3060342529211794655077980967541,393664624464502,3367337155829644656380692009591,372358007887384040822149753,411048357058066173695496827,2047372673909416101696358834950747172672126,3477168178373071487,3477168178370843264,4630195248981480065,308313424607778891958719108,94767059589,272039746142106232361489037,115170382478,116241896079,4053699299419361936,309521760131528172884660881,2386991418316611182935186608788,30505942512520507894589773817057942,547622561387159,85078462236202976420017857306657690268,30505942512520507606339600282030749,4053730104537191070,388074043542374220093330082,2525703575124884535462131929763,36601799413621196591781,295009779743183624014008998,102285087399,3377255188124370147898277368488,85080734143383198393100473984323556012,309521021829358072054551215,116241765042,37340551996459176792756,4269795122701570742,308309292032646041167401656,85075865770813903167380887598541705917,696978714916476474264982386933970236347073,4110115690790947402684741456579,268405146561409287078220484,111409926853,309522350427347328490181318,305885979526554850129711815,479174071467806083448149348008509034861259,24989127021736596126433122361938637,2535602258555117275268959965902,3763492480381246631094869955279,3763488851832684163550658040528,2535602259293131199588933604049,309522350427347330101252820,3525793482629349026009961337558,116242682583,113020539608,19797543371422103634332423969346281,301058836167914263832040170,229719520333741153487622891,2228553230422868340097043960569,2505891698054791874441326793466,115168154363,3763492480381408725489834431230,2535602259293131225977212670719,2466273990020489103136084235008,2466273985887697764501454623491,11107099720120176975757126215014334220005675787,3496097431305398779741196784397,3733733552221550857218802979598,295010370147111160102130447,35569466286038946714386,114094936851,3050430546416612128104173409045,18256347678913287934654244387066649,1125508632103991030462686182256869025419969172814435102,37783417958417406104352,2505862676308218940559023149859,2466248598445738116050577986341,4125695326173926184,115707253546,15659842680596105442085650321675057,18256308055159443653868521228505908,4017683700299797301,1911594632919551361721002005307,3260977809439724348,658865094681134689894542967947734140195647,455778612383807453159625536,2139420337929586730020476228417,309521760131561166825886531,1911591006289756746950906516292,2505891698054629703074910245705,115708171082,170161387157154585189711884206973064011,2060181287704392399250813883214,85075865770817532453831128086229947215,25962752021863695295038106232689488,558584391504721,3763492480381354750471275680594,2535573240645719407059767661395,2822658049934151910196073206612,305894982168248144163705685,696959437215928667055878524734971201327958,229723652836803212342006615,696981374102783336584288512231770889917273,76513317722,538817876071259,25070296340731645169339422460744546,4630261234711532387,3050435380791725033106872865636,4486062470865818469,551988664079207,305886717450398385488663401,170161874024146978508079233787874284402,3405132584231768947,34399838300349620723728113476440951,4630248025539613561,3367340786149004507199608329082,2047364698541441415170712255066095569474427,205376111140952779020607747143664014209,35274390528624593081221,137391190420599654524171460926016194129688696460169,276875892503038181134439306,19960169131705718057456368527971214,272040188053505202720510867,261158970233148043407823764,464033369691030,3405119387944752023,32470161110855148245912,2466237714718043645774659851161,33945288105427861017499,3525793482629348993020049101724,461828554846755164491027357,305894982708768070848746398,3060342538067312797524101567391,61149356139072222536005628373580256160,253902021312825652406752162,3763492480380868238557358756772,464033369756581,301058098532389076026004391,459410703171492704633394088,3773395991840173693419876520873,276877220307995825177269169,2228553227175755047148752343987,308309292032635029942899636,2505885651211994240328923124666,261159413819881673613480892,16771385549384738427408680128539856009919468480,213350911158652800849216742856032129993,631625224633317973171051116414000811086795,4630248007016649676,3377240671420984715371491234766,4485992089236018127,301058098586432271553434577,29517763210385475900370,36749247195020614603733,301050276302176912354677719,4630230441943569391,3763492480381300654496773182448,2525669720921750189614031705073,268414002115584923433702386,94768239603,4630261228268688372,168167706273830821572112055185643934715,44396960414862667052513592889944641946679793495714896422245375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2180722704915925281901348558528458563815485945259173901590018873402178174300711063152242929237011924209411712909387502059559042535654750850822351982519917884446329466522418478081115350993103695315002820452314447974761595159553330752105533161078966531933469768216275204880358321431299497638395684030845325563512306268134346276152806028316046140890035723197494905040860715535040201126878016505356675392397781457125637028560527074483658658271726372947329039255054761487992417309744754872212718281074384511300080423822245932671465492871325151502308754305015492717166923128411469958489836345826310023786273085190448411994597347932025222253783034186373044862693235302722012417368842095738549594423812002562792252514739243751599690268525313362830750060843075142656558478601318248358990181346068752681939567062310514146322140137819446528991223102389960359479012792518251259779516855570468086104361859923156161765764472631522447880399907795916991526259819751551338311018698339535315162038282260189605747410192676705680229798995331555105644060617056637550103535012024617823343008325029675830983017119145199491421436604372525506504819608477710853771331091103570343821260333542770745198015967705157167187988494413697337380512612622716628503295059690375158805211859411066818415341054525454461614828537438698898727958349709656291011147328603622306060765525973296588511309619033989851874359718082655566839114335238060125945334148859312884439287203275556753546873931982869684449838284965262989079932062505603396868748554920867178850558198298961394117017147736380911087830658754101449237878879618696314383719660238440548542808919336041037064996912396991969859000735072374548413796259122538574082852618800877771492726222679353114780538133162405698321747956558006108633329665157968423895560631961095644178308275675069491599010550723564733924163065346502214635301033111494562261920021179749346693388246871878230207130687387250964771418825719234840023079561780459888545190504951169137113094890722084922505508776671750622321117281688728077776343863152631204044592369376855433251496625958691368266970406282830806993024754364819503773537506189085333424061924619917198766916595133774309576171494356846721231873210270389270194816564424053533314234813705736753712246739655689648391401689576407167043700534221473144538532978690810392781349228071920267675237454093523847078849824656442500183531605183002361093072781669884357046744592838406417685511212560889429663206219775196088342524861892303727282578703880352998598791092201309111850464136125091728563262269743838835702341759316323686900812772441497184337183984429961570483189355447074800836765323515664942032717831402142163914543659592168205915476006204169512266207389910383848810179152852297969496376913128160773301273987357174645517440137916295889175337248264136831136093467085309343414030466886627872956480591936625268056922507528594374011736813396140077445267838350385302336423959204519153062165467533546770648615899624956683686488223261842881544043939844930994022246516486043664583781410348738645773165903488083076917275082694530929800658731622519686360337852062385399669056032023676623099331526718821635239249953663568487796998411089011322762631162908201598284869146744261244920645948931206515199584888956655807363330255350259299584217281535708631745626228531276393276932993197681810849769763688138381959456202891512451762011184745321485022594678712234975356782580583471697591912616480444396541394323399039001180890938853842989838417734343535254141825453519694906162588602642557822374364538568238297444783936489780288014936250965485756295719325618540719657164037452903045910983168506762801388810574554075062936106515757527511135703547853)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [80757600544266084901756893431337685036722810917891,85080734143377154207030551772196115462,295012731600610368238523400,277818063068330149456789276096889230347,305894244658814945802490893,3733767402735228284338795320335,5174273838200919420804549104320636114019161104,241813648884704646470439954,276875892503018377040204820,2069121502376488532259658396730630276256789,189425375231147869802389764286326641691,2900654636356604957,23762162853617411593247,3723878398533908695342758237216,308313424697861878548534305,309522645521213707139388451,2535607095586705494855033197623,308311653197820287231497366,309521317409670403855226007,2069142770024421090913625362110526580724888,275160580959274943605189786606227821722,277154422952952317414545497196648338587,1170677028085536417465327225295806397322406,27585275527173273435013798521607335,3367456857047807555323187467437,85080734133502650473727616095751115952,27666474501114692461457323891496120,295011108088938316237149370,20528235079903912113953252200715454,309518217924320462598313152,170161711527160271948743985524848071875,3909592909584798916,37340479921228655137991,4125765703511381192,85080409446555291025315261403993478346,3050430545678742395942117086413,2525689064472805861817576264913,16771358326800495731376374384681169402238637272,32470161148255189767386,3783433712218764044866279118043,37783490024808610927837,4594166460012500190,25963078914196836047053282165560544,2535607091159018465829089350884,4486128434318415078,30830500685096632955806379701867752,295011108088938300935804142,4594096082678387951,2756535063925167344,1239254016560233637583203050168456558859303836875396368,137391190420599654037205455089185902875449371661587,295009779797226819542521108,10385831803406527768505412305589534,75531703817374987649873578764861697613608631225931057593226545,19960208737324494452344765805172020,9318321265368873911149021615724841558600435135439221462335,2387020436816935488611519829313,5885456414713423216696800889670153736423710820679235310945,257530865419563517665383790,291385068013400438760281455,199393368086580535796344335724540630386,2047223800130499298846135365848633000629620,10304702164991478401066422056654199,93179248945156726300742232150690881184725665125762,11374420037250576941008572817698345023701849476,8519565311665265277163746653534361046068565384,2535573241531163122596215526793,2535609509748473419240485950858,2535609509748473419229479867788,37635573774458804376974,169497097578791463902748609843068343705,281708053610262798514525596,1393966072005891313583303992896390014178719,251480184870609704674923936,37635663831053085709729,20771713134087215055784415351215524,302259497341747723753035173,2476109802223597352983478244774,11374757671803687619100892375554918967401158110,2900667843649476063,37340551996411657491939,560817236547044,1393966072005891313579614427823081800898026,3050424500902124420003460683243,25962603507745050052967617268815342,301058541002001273374512623,35274444571820121527792,58490900147502390790198005455852803571,4594162025190331893,308304272374144298986018296,3367345621852282965716307154425,3060309892199630209352917980668,3723869934872273547238477403646,100363853684220560317175689643628828159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 3152353962768430705601896191938793656359719502171539538139561371830195655696530885715646799258262481389234471185885798573827056624678879068725147530104850027767271444198738009666963108028933115457465015982126091959833141330750751220033901380321403322464822939314810159903411428335096156994867127300906220816816981632120428139745666796785127225849635893953544658039773356875630830655342941192755948437830834278488364672851068330257561806178479001282555879540424634336199414226092114100979543143259880503170553809514169208104405625302212627145068214998219109509810025302226624848092974325823326346025410342659635028324277383192856256308684298700376316850446136766969558140168539817458804813025755670883153380162199573096269086245904490135281140107705774915236517188826308061723317261207797712692147269114942291070653676915486093501237139915152365394223581254321112894215105139914553609978547353925959396742381624684738393179182839637877192960783647958865194666438236408479317688699985038011189217252049757117475973058356301191970262432544943747088268462143527195320359797550611183593855609880762088637583792047967016287727131917974471977008898670059884148781855362083775808800871311074390903963514687064511438153290183883921200610649313757025668321916059180005853982369472271947658702913154792205363659430383913257409101446040530736081942814600369181278685096414471089158698314493120932289901727820337569527790447271662887071359442951081192432444101173077859120319934366018760513531975144710962324296514555259107788338294859864157058113383449769159622458885042516664664153086334075077641421916229808676986661112066835750893598318430077119446216905540152014835245730153452764409781271946218429401671969547799671856573844381500875220633644783107432931822539975482748819790931971113318295162174203256369819444973355007851546245348906610169964654784783276896512517490300180659102526289908706351404266057087510623355035767778978206181956097437500008428585901586072662387588429176382325318202625697537696514057480867038966069885884757007966091568235875772911329227340802908263408918256743272952254116429316813028104268182664517592326394976102827569056368724063545195955100723218940801126239274557966248770671706931811905212566174113793976783491828536284188807982968720841034091966199406392654824375862519267082334020603194193316908627385699078449883230751853437515788998512263854585923498474519745946874620739258530569210781725190858963778755115117058437367102655486928587973389249819136932172980189920726492287348678347913209126810604722678834975675078724995379142255585849343289167391723907506250274653751866975498528599665644342498671958506669188529076284501414232738181810696163096390334070622877836505841697096650962236286435498368355514878870692513029285081362548775662181725437618601634607565058373247791960718178324680299496908893044074755620555007311651192279336258147718052704298684462404372340246932199557379710523137887878422317135655649250201260267988148648453737888342260110444943581352010809687332827235410881350225459936713923054226023978124736)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [1388520223608808888809147902498366238398042,3477198972749026907,696982703330798934589699265315005591983726,15165884363526664913915083203322550568790660744,3367308141019678125708655859337,114096772787,5174360963117194696409208404110017364249679541,757354908203164599340677644407125240462948002243090204,757354908202952242540685044139728064698901144533800788,4159589762029295949456672954197,3729330174547203926,3060299007143878265346250643310,757354908203170043858548300165362592139832127596074880,4120019207563023184390914054023,472846642583455,225993748123297664182642430146966591396,4269801720039970726,309521760131457778637805480,4558164054496516009,23041728506159402222755218484402094,170161387157184811581522937942889994159,4486062439458412464,2535602259293131225973182371763,23041728497696921485452814261458868,416360263961185540139976948723185513889726346223918032662117029864,15701118581849149784985176502551632722565011433,46053210477673385873759538518887511339701673117329810136896788490579744767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 17500822475240700908651038897910926191269270371248611692793622916783692878570344260507106641053675534720207474673016525878942629633107053866794939762303102308188133113049584933751711860771188951491009003028706740222878049334074598115989291444361891908938509688762342954859925350357728663407794959678348418938571514200095574734762938492933775536913798616268368416652620933746215758689990912078025562947215344769135126972171047809533718089148302698985388598927791721814694163414923259054462586959108916134731868602225566398466603428608029424435452875647798855564742390130880734509729643966009344445349087313484690070848172296881023680162427126186515228846743663902397828955219842542740363413910339251788315864895510942570592216154670151897343210721437325280151798834864436500366781048946794124313194222029925770319263595715579493326244211126268775463962483187172174831622029789384064869915812656565021120830229104540811799460957153930978273850988456327177557995730830373271442324816449228057482872800511201355914477453081510812127915315865530186162574652992445526089748042928569843605845148269945988673020801452633944344369766782588149938677856043549122075593143114711292180560880112532835130252762526160124058638918832284639238885500128920695121621917595804327496496513382149279247360619059297456455166037845712455012689727472021772209607564893363844701257320137988780438651189216560756224249806994220888234829943274862538341512098544535884507980279320104622539209391943927247126506759438782907615158251523377038471758611404877815788827756306651466165864274669488783808406505700025917906643105318840749561900944434140215088277074837881999783943710798245076875782518205424435758515048127350356292283864085311383990368316713763329956810824257990610427500484770443854478499739149699838461274485202943712305396708311564848867235429198782119075196543909669001811012067156577628653283519601092931469287409028428520491585102450808060874810595421295050332001317058740411959188936683358767753234555467330361614338066151342901029864495720119829588829868845959233254243934053351946669343043666241515488547938171976510686218309530552175214257500642485852578198732346012535917250821037248359307633292477760887530510516397917740320257422983752356628048122592995394964397296915491904244516378767907608964310273097403142293745015046090884599972989234804350334311605581136282507527280426737603234629034194297313895929519646349832836567491715247222110915622279145072636138880372682791235722409752957182448939285069072080817656303095983449846017034652335220667715388538477556478190037332076925896353066745103127334851205405502929671851499810857413084738585034074906941798153461137832501541159587671936693804043945627202426919204291472110968871908141187758424513496055797112926288728319919427954088966187183979939688083728800718156674981280064315481746983955248809945662160896059757305669)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [20528264790460131840080213330139175,305894982114204948635260968,4209277832177764939280869234808,757354908202952226589705626548315707491294271215835358,20771653708129330787032541903132897,1017766367496576415380734752994617890031354273476516070,302259497341730100159813863,27941464330834065646280614755383397636697541711202012716142229621513525519,500954137036009880975372828121846432438552,11419337388782780924555013006094598384403454239,2436534410725430138979679410464,50825227534339389912742774729197511812374473988955266635078049,2773168248785530329362929949090,838177046122818416164720236507575910690925366393575850,22717170354137377278219939782105516,186110175648617515027247286822346824112,3451243453504933978268702630833232892552427342329543322578742944602581,10151923998291448737321304592361317083118221979045138668013,309521760131528181208062446,50825399185820992073577790784561168215245405010866520539666934,36750364263684964391416,13738636662847365616144831857027248774571497980,1393964741804221002479084519859043618003455]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2561334271335053090846803420077474942136996556261637195546063047338716523557833580635239218995045304815370701949829539138775031044732358277385455601963428766206664467668302318402717869272758115484305804642646513672773261404612637586568891883100485577578398757386066369489567523640880956634743529066215900920973931617634546615729674007351123945327457595379826910576107799339128900128401472811158108580757830307385077837940062016653821998272779483336869821504603578943507537746179309315479457463775386139771327978361628087649047645121632797647942304589783729170664451454098732344346101832385524766629024781222318242033815460290323117281114910382141427181152222633012777584593204516414121687542248325800057931583242200964898439910839898561074805564903714874111603576642238002826506614425709790023872632940463455398434691279493293083590365699135045909089472796420298778897348320116778870857288570462312623011525837846980613566395741428643924201031732306558539480259944696973452837971939939415421278447977105340751079046967648511125715718396222313769348685462123310863622741675941967766968340756140579200403578160570918252322328936377440544186572016714183094684756472661060362716656885460822073481743552379076157461915089039326470667142144396398832717510246042111280003764695517858602680977531175679264447612462257108927139226286448852595968692320015421380133279041530346456578461413675837452809363971502963432666630901591239505402128166120503888585141070081509289863552033506402596101943148675875932072921156128505814571432060415753662669172057035342457500921888531405324516079168676959823396879793120462610603865548207387923319546845294236608471291150894706293577017413872873349582945493956160208106990945510668687229475942504684487774319644680386708174832623454530537066094941647208636624682796167890679030800654189169443737440752940553278270930968787594564576418799984012734242568085846391330249157790212694980793676795158768098802148709000930973722125648490957993845450081768096532136831049139173747394257976958814724414454049761663415883197548642664795589053908125494553320521604206574203137391698019531280910206474112253865891788880640586211831984159000971896890564102446727855757708974264284626962146633127339058231147956075840402953650533359306233829940160652615399284808972174517981953969750763391803794279747380152375124163800530022162906014458036289407892374481732334187222970329146975223241266776423227099904405791295762849318283145667062125406914443453445282938565879836005595000446742657571922570496438950234025674444473645802305536590277457773031231083891211971088550975837393353669732073677821819418801750057024673475806544735469648755295814655785564181817603381081199905516857172293385341399922154778659396155590834593095336239446807147980750675497641371756796632127554334624957)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [696978715322035523773821349377396588550659,115706862084,3050424506805154581182138685957,3152895787706751495,13738620298054461313885115237059477290586085900,84415795329816962539971963397509618376,302259497341747719458069193,92450550317743191478908002693878832815781404547910,512428528081761,163513948826715592325604758328233827203,2535609513438380744113234320277,35274372424054317783958,35274372443847674567575,416362674760777302383311541166579189155202733758510173055110224839,4053730104534047692,82218789905788782762706350968488053650607573998545,1897367392932854520423123068983719116240914406114526134467574130366801047601159156,1823234218252083702488869568223340693283152156917971753424269431833346063880297471]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 109380830071186623425833751564430937379609427916934194679200757700300250574298976624141088682949734482618381040748561242277481326432316204811075420668258283411005809669544003716921510596625774781265438901781855061852163351057423480879391084835508822538024838267037747904396765473329621673593787078441946307008337433526371129822323716079308327625895191024535523456886848647389954911099548918719131287210010377467945891707005218681356002682238785473394804476867433649817248429585210789440122012992594220198101261907660292657087115523061130602109558128681023903640853031062643277487102383924149367262875512094034429165615722811325948667219137453052187518368675949216948146577120168361746934789129452306010934960991970394168222046551080244923806408557450539761045963500102878938544002100504609701158956481659152113874026730936857830561512593659005986517469340244181633593439040029684664478612944639717999077053361735042720074724706066206251116327990499756341314589777968381691318671368800194460815547720800183018407945055043541608323617078155337329509971935175408496425836866147403718694100358214362225445445124687289323820297720395002097666593754818853790388194495860481317601277011131129303695684903826143425557500135742216597902455213073726833528305510545587704004161293596322163871528722259603492120100480066400010542031363874423992030025280329450880274816836896938450543477364028000687199825439730359403699345356536033368450669993784703117336605551383780174874008930934425972348341516206993106233900514697593970152520824181231892566872115235161616090147025987712387995803461128446314951088231104273582365766636524971540936748206328750801325735490165704488738697806264276473837034746085381074823239483497070989907516121699157162537333918428031661654092908662033924359750609346422493806480033221045075745792742289819896993025609323808367831236645548387870141824586550033271820949017014783041984346973685750826933380254546347976931052332667885706789223924565483870356175042926446681160788374740036589942639732892822562225806874919580011821554890799114284708097799769691261837092524445042978485947286184168782237624247352583805333132256445968124310931943755280857316517114679000398810696846363730804815818021552886597005497115539761204893984688678178552262623804818666788243774421357816014023897112073601310020098555750444018728960090593369545716599362725809739705687810472424750719771852170803076320897932481162772786583272325091229225190831040825191576434924164153736207264471605137378100061592645391316673880554635452257476126350200238601352851022185569533365195953945888517312581012910107235361557005925647783345345097316861932973866621759456322844484676548076892220236657278780644764878446399703066143028895149075026125884776906477184777772466665375165926080542809031212983794181387674153253941497580159174010804022665546867474593103634066)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [50825227534303213242108960615681975871820854711359024329792579,1377623212498373719080254356883194757389386,696973397598874853085415211177519138511950,85080409446566175637804836508893453391,4594223630059445329,4269832506096917586,4288379048182891878979671694419,51428221706615113706693948881168495756991311199403445704268884,27747218134252147842134,308311653612226236653706327,19797890041791246993900453969009754,25962910554358576839112192779361372,4053716909859478621,2079954478262363281442927647838,3723877190198438995841274092639,261155133526670056931204192,2139353838155034741221621406818,3733781919438559667073520114787,2535609513438380717723344641124,29856974738307892383735692444310643,3477168185889266804,1334048453120084124766332600106161297333394,3773392363734387113647961415024,696981374102783347463882910898697907346803,89527011781667729874065666897684431922910458617246,658863765777508899787310347042164147002811,8519897429249222106781460716506925042263465408,89527011819792652523129920685960500215278042160633,51428270671634768351029110999242778773171327516605420558654973,160190635448336850931326974705978875391]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 9440418770567880425398813149612016753303634481789392725171937720530709286318335529861200906945708615558280807824391575071523699868516672095781554874931964999149036614132641542730811910493395122071408158457290419005921818502481589856353226714406206241264103604499385712159547989388802424289318871444616161806109816462742900421216040355445820648550162809686656796517679325991263614484965226625419572745765101557475327542781296491926764352797573651267541297050065993580688910574151577751316614493131226466776137507432862378463800427059701727410474582941967151699835154364862281093118614684428673129678445579078817735975364754496461585566214972727655427979060311167030837169507208598876248024898663396284732168992383190555398004370207723963675896215738470318975734035669142611685072105558524094140326463138938348022652698410799922776024096769142484228272611614985687868723788592163080727369182043506992246000088313048547322110340184347251340573138573922120905607477475315120855563404361863857130167298527095370908528545973701965810263402515026854152416172602798525772502534432958810982415697490013918944406518772389024798933322916134677105557931636981763774301619747879258505428098739136029181852362067994719910477269142840959405818909074714341447448248692865074378280608345985676684772842158031150714688906789857370021943836701407696523627599623534978667388634345538253800294467350963259469443612292008946837491710954155920949340826844221414542279081332341809943611903566442118366556101997494251610112079900992555201601544632715332436294713384759702202625636529168018157127687562119261052068873298070840249883722528346820864266320344731608222529879029512792666031186796597825245555633436935298763520037732398572223223850860652228027518404097084323640749852967290366348227783905270278504776774514113277650574532248012668349743753531575760108057884111122209161144879441874983349316169420230110757626276206094802686058747943027453880765982362906222541422716609921513458273303506602188175485361410004201483853044662229185599258507367497829902245921124823534662000016566697411066592380750612549330188204459905943276444032101170295504578894368993210452259106621554389635010100071435603085063701877488615691989852222619356596682128614535896048743303079306237972599011912430925615263656591260936278424947706054225601982734087846529354252753705454130045250956414255772969969487842908143743260602472367773311035580288992716713343992685898922596872785363015996550609584274057180599929774615023965218780501017299311165452829834302969975165249167069665845999078383860242299275202895111201094192158315074315672012384012410451073122488894063298647524897659884535427684018213890873707915757612750981509839012228344818000910961864186327386735177153180260645842521180747262288011106807033443182586746907969898413974015512421132659581399688042907472632579364560)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [10928590305379361220163415969423732411816812088,733405280872342834064725410640365189033757870928305850,3050428136091370625695794994917,5395030903235840085204618004917285911649257956047773671155,85080409446555289696609179166680162037,2864621454982061814,237277583079410889398664550437978119968,696981374102832885625458337764288428252961,696981374021653717518251031100181190549285,2535609509748563508813944889126,4594166460014337831,85080734133502651802055275002784915241,5709649635920062280552764076766525960737660718,1815823524320039579577382625154797912244695756054470910947727282124034492619431935]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 73602576407629138323631610182662348103736678032562496044722115718528889891676070452103387085913941354198609312624483400809907248984212429017883000583316576013731010303092495266943725355927247148458626169708888951263434021024502198303896576720586745170821815908010625395813049642281073725307842795597637173851358537750162933485362058499423070860695550301235094150364033746993673065088554973073211439949762363203802661042554566511186760948272564790845543003496398164670265930675044867865524617215999361018807498274088758363414639837521159556713052250044148611514568306683077923611774357766002237952523474443609848973939640635023675155457549589751084351940371329584770091169198733977607578360825017730886187884148249770297942136972783086748775342530082610477189009504320259016613171168824674718695361129301140452358038908855583246369876962867453901255983224649321462675434661928336656213487299183719746127280978307423530405145146709465891257136901973134968148412186377044555018188883266660276146401877771717064857834099581367137979969847617811115723151947590979858566081499848152561587455862923842417098846157381340248583217971423980382587661088012972277217822419524016176897749381297313424788623053717926609320584036235383541396408808889985162693881408015913888742774872899746355940831877404775215183968087238863131901368619252432520736109580813341983513237460949835860170112707151681465297936330460568597355134382384212398630956432021139454919727979839906005698994722651000934316162352368404736201503467790884975141585185573592983816455731289996588623884752049860097291489444574355744800990009901282489753411762712781878631576725553097435037614042024121870829469810803132341648342014282243714856100969908234533390842503133475016531548747480143426734149702708894051435232471332949657040430742390980815183416535387672683515952216028547808678220073050632360888945043222438722134406676096417890632363950977325038384662509614406639492355204458161747364053864099977153795671936306056230039704938128801461944439536998414774710914539653320544398814393906937085567222220571506662125222030688171233813479793969691469976035869530108616419849004509767981541569648209875531497469159670975512848006300953499581763979355100851227149512440805246609834451654678928934101275524327781093770121560195269427843563615038514501000844140496248192992343073921085640405767830680269518949210507920505412715697694753505633109387382146276580675791130208526589192185350614109372227368831302150983487526871043493451009880522603227698015883705943139175025921444375378231764268216815315578557002978857953195051646692380088441399980078677624880541922773271896025761650499630742448974679945221983474365699282336810052768827682502325066010514755868223688931907560175245146954429518931897905463388)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [89527011781601929680512533092348687482329875226638,120903798879048162997313554,151279871043618473493724145106590477321612292136985,85080409327713050205361769213288128540,2535609513438380735317409570852,560817236549676,265995560126508718927519891,20690563683795981453724519863492782,1328619227943772035129683944087328678748344,295012731618618159744032961,24340010744287881665600222415855816,2594321892443201824,6253339157256301259094601662474357969605981078507093107055,2535607095586705459666366144881,20771713134086034446171294494171509,19473341764272217500552294321594742,2535609513881156660471224082812,305891440393341992135467396,6277859085910423754082988590049641898964455532243763241363,21156363475812148447045801719540820299942529816385913649424017802870892220126547608920892963192359837013908784228147560325583,8511604202838881862851006277956337050834734448940503601374750640762707764203453787451186867216887,6277859095045790323647010270318190165775545429489395671546,309522645683343297748869628,5709606074459535380157072534850252750510367231]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 6184323802902363348969767218163289029815545217346970497648695841457887375619767686532293765778021130202427889183414064128354788994808335843659950323184416878441967343373720052433286736826395339633136375455798797847893995097862636660813694409034135381735766833995670122988029578607780360817749963554472184081090141267457104172184375930961592396671800596302905738858558636961443080809820399525898197652479275569271912512696924165991413567617762239181995645560284691771951096307383828681540819299008066743546922402525334304410486918743377256616104375807478043735410889258358233601807705339044811211638775033052874060862749241832080410048128622730371406566241962085210257613945369668580988809744181538621178537857052751323911432503545627839889925224359157903799241777657819506391287175360204288621973324424060088181688102233258687133939186311221370673570558075063340240626246406819781816220831181219054479150498641656119581182094854422211544844292863560246999263975859988717176297362898210991728400732434378188041486099246630293335470740075688615968387984145251059587924963754246997032598483226032432193197729323870009165038845145573197729131247582927843578463325386770153961165328276996318691825800225358479091714359357538424164461995724085811026028664584496691461977239643124474420160860364863122416120543223318892858312857257354231532153315245456709372214765202312713746936169085040798593808594941233361395957693005071123769020275779330047988228519601206715797233084881151360333094063774525171160343188805739034773345890514519702251619478971648432676938223354871275630318089575090444253480602489666162652559469900139662150665872271891913918365345609739974496543501012538709090618284374289347444375315451240438985891956411155632743618299639495956822863593865883888910985342465110156367606630458049617572751023288069966044632013495706723318837749703279741859527652403995195562270574672764906292652056628415184361622913590674606851423427905543408958668949856775739364330996334370987897761344900356754703626091521457891326255731773141479120643065200048593110077563100207042824032655415457096768498118672918970115104855563364463677342410664131018174232763652371338281678574385974479934663569997336496907049607259021946275524372877468364431276926694093470377586832500503960830721119554094239113303431032048899958973168082977059143292891405424031790373736367080247246475006557497881893122746004893734954532558202319693359150562817077528910228751045171489404395551157215262392012151197710553621259265805676984866139077206656584413038856064532099354582820207909117627517958957213205088111751126010103482263494956831859351884218833523882426566906745552345411991446500208318183935951881857670235069823480928246813689310046296939416213451788650980643587116614504278608045783591620520515442139123228866061295872137745776441497403953461429725765261693244993537730760581248052154074662909)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [27586533274253187381373096031822486,309520579431803472500269720,3179141250915274771736566309529,37635916076618324091549,37635916048028336595616,3260969004756771490,295005056854177621121868458,37635663806857926156997,37635807867068273140422,20771713134083672740419935598289715,1393966071762383533127007692584784856621879,763347065094763337291821491986755667419792577858249584,2228553225847157128276899799921,231612340889211071657107522516541197272227153543378997105723479608126240596866,261158970827684766871888773,2228553225847193157073919124359,308309292032635029942903688,5517630535910651772382718169798828264805483869811661251482,231612340889211071657205602231156837460623356694744411053245397056419015041995,261154690570570116933526477,252570844993723508733944868938359677904,3367452008653097039534465262545,2864625854102315986,4594166460014339027,28162158444377729219382173651417603053696149294841829175651375428069893083,20771713135295107641551540827726815,16771837385879624552580341709830894660703003616,1529994602086104729265390968916284338381798,1889930460988929385164104349884624695794934407696272121324812036517351084611740657,1897368296564417108893675078254017027174853939301904347942711432723926364153586687]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 53681150993315010948665569672124093121713600152914304907466314559937488573280804565443274523094258362641946890850227624228164985049298089209272932376137648233611851520845905473284864752819005233730182042846578952499312456983058922937552516533454798010841188589250524877243084196171948109854340867765652726688191132475459811557350046488399095733394609094918065672334603568607185989185962578181673183204417108594994169024402959094594353661636654486453630655561384817125818148951324260908988200422287062579290841480057700586940261901769590481559542517394482350768360160678415159846773819943697565442415238377531331510296371429938639883651303922249139024312720865816813874779492118923151399199519417876187959021356653560778186655540332094560999073140494845990586355249756463403399999120292601166029548851620331317584621416282440330476565117831190231686374120315059246356202083464001787815013153921828555756613384316490721939572816132789963605181614580955434734455940544060957279444280754219723727412610934811301279828613373292314566943078536545238058299450046499053973718726711465266514028940444545825734977239749011436497784566886114553688133865811255364300180334887951865710160782576958771054553970904140304150242796642133539388713812002222721444394793812810273327124922951454079677721816714964180508681917443861138821696086877350725120781338150544876203517354059596721237062476552237000481001584162581385169414933039472945013464123521091456209343330221462326010560038053925511983279557842598458370870159026995027726456065297217969691074104340795656865474585807966634236112835212478591422495042615171148753452179465114152323323271765994627475157207994468672236719076723481265630073946690219123391858132907121060002392542681054946028111532420457653660151112674697482001974735229024800089274488070480428859289043092382592304969477966549230925680088959239293633781159664877521529845592571653131683219332533669885800283830453334124655866282906947042866573477457820706182052722139112322439547044800874733219858704415281849526749192715535730251410800502974843517305476805255600865454913210088924226234933720605321440820842045230179836401392301979119142795017664654538918352155058911688446355237807810288600534324411467899422137338715715049739453708042277429961596955975601465639362428960603010111797925824421229926414968145999418890459097740382393557392280109489109459791135605779810900791210053305979973763156478082611655964397592940176894302727366832940390446015081668084881192849323810696825989450849462686101751846972019563471313601549955992658881895149439443432602127443586313842432213518932515935714837517303024889381602624736791795455332245384980806080446754516182489561741091191129946586944410072590616785122337853918688181395436461957840858413018968752632284683725105112386418798637286107651409557763934526399077889344108)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3733781910583041524623104549901,1897368296564417099020448951253201490182217664337988684140685745963361101676684306,275160580959274943604685319674408870947,4594166460014339115,421300393807925632531270097750832406892288143629461207883974845584,4053593748449207472,20771713103860527412232169717474485,20771713129248412454085742837114039,2525686645587860659281306330324,2525686645587860679074663113941,231612340633084996301609281515905726933052021953499661308861692888949624808685,127330230897946197888204014196010667697645873771200448694614260165176143390319651426805055,308311358410295443220342080,170161873994446093104884662605880501573,3451292826074526796670710773679173555532739203955959663417623031457188,35569538438201992586661,37635880019229707380157,28272990842721055395054973741582486982012237399735437182389864416378234305,3333000207026234819,295011697790203145453446599,20771713126829232270789476226213324,3763492480381300689676313404882,20771713134085296324112199046669782,3451292826074526781699453376270736787183742698818535480817164044346871,3437763481977398232927412374653852192192709263192124463968438378964476,4594197233455867389,525620251698687]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 481466216126457866713181483078145713581440864871812963368167718184059187631702572130613449253891864194388850116074431864095275084351513106710571153202222625706398821622508448218113088151134098381666734162463126977325624299055930744104382294760613559375739006011961135007542858557296714821238670052990191099554659523611125109886916343715185176038713822840919203843025746969553721508689358762356044129299239792622928732677175544542187421667149390621405867016716487968799244371234494043313729600417251416892870900495818735485687897521573768353786301599392875525890624233054486890106414549331211114510146152347892983639829888900238172384146277634047708762455486993881545725346056469423402777964034113217839668075432026546948303983097778697094631858360907957956449507530142718044784151175085911023332190986426933037912059133530843129684754726522164802880400697931369028989068094402406450150486184190979098000666119464399432950855754797316758339354493767493828064904116520629124431539005720191774420642488152585139884141907130824444148076806274739053004485124092583681678822851086750258749767800031453609198269423842285742185218241806651757363587821644593749926939425314521051170009434905004384325229293655917296987654562737678851479045721649699552257883329486507094175576467254631136262489322792394963330260978437454188459513829944190812556810899413075671938969634453001886103556302860035882255485865139438272397690388223353730602591561599714325797496319778090828950537782931525762762343771471073686373427186454303718973801796738045783665174495886164888921113884926387301520314935072985732926325627030804838862978306510889620740166146147471879118494108051313217227720893208137553639478358013754249830067564769316708256296613719567442452595705434806562503314877106833486761363196690728512088669192417285708836886943102396988679715217583828626837621217824871950917541551606725049463339194691117091373405168101192981768789974764389121285814217263386595916801791146366865753819170075642424926321058052550664058133798432575295673551632771683022903984650114572022934191346644610206421018472937132354583877423750247103032225501317763080919534927055388316873033168435718571334921765425938320517269494692873588383306856758737783315472571524920870176491180639953820404490101537091341378243403786966338739040760577039764690036043066407377113207131042395836423380496100467452592332665893072910011730227329038531575298897329651649112970468159989117764023350808942550285206501778887691571703802403846176493621801976788188261984852509443364435275271221942202314629785246865072931235642786470410940865344199226768841836773141312411195559627020441732143060212656134476136954890871021307573835427480837590635018422965284560328573506075900477082043800951389768445507873893010288667233029878361372768265525868004028630718228993163086396491179730369960762686455568414754375295878718921541691992872009805528046020)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [20771713134087657903736380098127378,295011108016880720856884799,2476175089826243235139169101376,295010370147117771401078337,250569863037253999955964889059222496834,3773381483992360453135567300188,3405132584229152383,9220223585974483453653818907815788383893974967462584395443,3333061792829810356,51428270728506546939852247038440573906061025071589711727961896,37635699906023689299754,3169321156518168462776132446105,51428270671633305778852498927684835441247377555914495275182035,1393966071762472684153092237799198435256283,8544987156377315984293059681922217460813095584049948352368384536676093534000564799062263908673530,83165321565679211121117835749008233087943638178132927701788671]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 62899966745025027244735120235108353969531674045217486949089835317975965062775050438579868259505936142170237537717750710581296106073417952450562536633859227153453978540540807326118495237114141104815728893010803372361766530911225093792874797684067155452752791484610692019909492006146925411803567340723960967596379649570365106299001907639262232685208012290089730688578605008336021047941165068305638035311668273897615655014322590786944059303079487465168321590907667919630186720680506347500508991151423255986760307599723695868988168829030214275907962292707499010394113607595573190397011844705157672669424284134844261649584069480709530090370018748500941364609245385348361030189146184986144279452540473638996568286517296472092091316300813642364187140147295322968869774773486781115914598293966515081972081868319048423199833249625342729953932434470706025168119063341385736586216339944432536290642076696302873168098410571404373276189318473164635375806839260133529612902479380656673014802211940252902749121877267308986438975271756274138543665237675840962191012609265002298281327351751345607855808961541851838429485175198525910055398624081523180940029539802251606196559775300264475229092301501257075507821297485349499124952902249590941645670740283567717561820900047715107546679983784339471413382554231980716504060908434201495509823892847411609636792958756505679682443271032078946584141678777917035438015372310292510452619995844116368924976130429843232250461559154736771867759261413332327262471630735123869342203742373656430272723790095451508174981720269209928477121670099375385659754317269958669358957633330225755082870808994708726305580642949553085194025265532967571345080637683316602162810854041154287954244246122646960027999901200192893110029225270949345724479371338080519120441210843362106244919799847158970368489188638777648671663262501807735680370535871030810202190059988686588479841163062366685022199491204135485749635339193172308988984402019494767437776062701501074676466990908575587639304471265958632562401538791989548667274186317454504989001523223014509332666430305607440918879434879217885458466671755269048315986498325082356041808790219031387284394813681013051374670190247024438873667902078455516755865062457519753373167102398645913436870319870640932401197925188408705012302287251670870226746154265863712225985428586514553371047111997311235893953942524380395033873554974682367698028002644741167681161419021940758590722403028133210029488720631955264576559184122772247507790167471128960220919166974338368897159867938839951364819695238037366453403443710736052751059903402044579134784366608016373561069545479248321465381127633578924302846974510701731018779222364746192549739304744018844788119449924976858799036286515189036345771906765006858689214423817998764777445375642662052116127581932556534736202384378321861187976905395737945837997)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [28883300214535773545686455465158711,275160580959274942571667651546674276412,3763488852275532122107911186617,309521760077484973330573518,6277865072220862521774758368416941729891037175144264116486,4594166460014340359,3068230761510851549282743817691177863728810653859688527821247308758708725951375629,2786624400043946248936208729233732600410066275569291757095667998723622815920171279,14571684293200659119877708805882725236454006618196126836892976132582500935541662558505,3464723428646804975576930627878246303764699207363814929723326579484983,3437775002319434530607404902593582812254184022582299171507451860232555,673538883778155733933437276586771028418638167701105005,92084639663329703523092251314549716729925399914868,295012141214655439283825013,2416739460829880724130621466999,16949894967450083475840103564243658275897092486,26713858069393739000201,41967579004537288991093751526395426985440304273482931533748756523844905367,696981374021653712680776631060791145671065,28162414590201150358682648584844619369333536500927073680646026753734748658,211387815385448743892337162274562016947975300838393096397011321292621423053157744865323519]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 58179533260014079492508471019717043795149299032983612655919178415806255615422003694650625386158353446728476758730472724270647199732808314886872317820291407600283245864445540682898456799082119064587556350603017686344341958214955721681439795588142208182271537327625190152354017293746851792404556266610088117025693833394463843028840851717592579733186704597329275822098347018953566037541629491346079858104995200278351549083412125462907397456680385131482867132923081493651109094838236655608607908974018814922819343527176534636217949331628157554784885315168888127135059792469287794771006303467620392808015073279227945889793378923747796838985169482639796861268213769764392918424549719718812577596303416930331262005036284333932157029632481779218601162960755632911951531928435057931601177681169564231005649922203328607893590885680221444495736727654789603450350801431974984948128209445672455401765883589799071718420702467973629510113104805686913410165783812472312165546692244839649716030692222250914946759847341321975123706346669426462157889751036480357254886294766060162103983408879941787169470565022943163748271973193157176765290743534605034459699138751652852501207781689450864388444758821511841052845864267087642962758002138440572365199995170900368561904756260405943860329757629061949417334616595817293575199515822276023035309477847921864588713163060980170371608802498673508633981548823336290823970501046060776020492275741457484992168559568040117562619532858591667957798829637730107742297177421361620128659491252080677155247912802738096904409683743918259082564838359697194582948109588672636096904567622812093780459969387289744600130047893573493559125222084399709511218261629188123910218622179432946410885411314241334923965389926088893457711637475806015423669457722477355294993350748530752467797769009602881544576915893596929984006259853522632016054793478400345727386134732896888393406254263962973192080831213268038693235458998608265450461607127660748478937769991224794066247413632805500969579473438483071329780886053917888943811311097036699671198081047138782339605469918235792022924552371703202061553050021335043864235022898866033493569598652366330595300780771544165969544708592353729464529034802920163373103896897546934004346289955203961607751031733023040606313025244624464924010941352041125253237120488072044985990879207602147761775500616341845953813356984342820335124000500257217195231771835206933079370815124516325306537933555484003318434668214738049113104880318983063367430954901967638750475761563931119353731544590792316599456723626825839854206571474046048494619383911713774721583934647147467809355797651155880273481875433386310152334713256704591971130426409823724482361830028488340374337515506460658626498878103532418373917721135943926822046101034935326824975806098308563326373469389999697116717520241190742443018919262529899349003075586325)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [327693661153818,28883389355891336869634971273407003,419650268837821590297282145666682640929245571497343263186285111889,13884861032079616866505631973285457639228532244066399770731071373774083047244532912174579844033127,308309292032646025866488425,21842746550680366230147,16950417572040057576789806998971249504626453133,30830530399284500837718460707285646,3621195402294602383,33797804233620110846608,80757600544274061323891967377606375058472657889968,28162333710361149029434779388695520169909267659557297060956225623266831196,203565078921635350452963444200694701081302649284099879529653072628015461182313,327668424518508,2684411477176920942,261151591571659518334741413,28162333710361148906775273012359337717711882556784503418971988851618360278,3068257901607023168558404139658224056444270064847490809857690249299437164045675492,29856974738309073029393002677152742,45941461447720775766134322227220828346833243918008153648504682046149503998,3763488851832684163550657031167]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2970298321579287658512489635928669510719334995530084858198896030955999025264760474889156766715555487034526709913660721951836918308147728326776079195818268416954316872534848419280977212236137018541258283655559494563906981971548794900635035683750301005323891078388669218635161061481977939618208661052726154840635298581892690559738902599361016089138443748536456175307762299097314797366435302103865319129866511229876829027857105325590039372097386411161630522408371924393334601445628638588185395463752947035603429618508936760476259698002824331894293168910362817412896956227553022654567197465005752307653820194851990937514290906283055609738558599702013325376914200784299073899590254633551241627781371752511754629330967882943440319267556564216538758901107846108564224675347004303320494204838206803008697462846915569955159253174448344220927207950881190175167169011219767886993782210700924333118917461310537039481660199366145654581894914668980914065851570264545656643157865966188025749260253130979229576785847601885071794596775849967290227469519900988239718957500115117836321170749528579500561490796918219284652684555425888233592890487905444043356064809099772427196175043248034301473735137700510243302053185179226506893810827800670860481038148046722681863466915884208595095474461735219405811025616857512173231186702968374024445761123579968427042706054110410333598290062449660229256111248649194007711653919807704210677532734854122183340912286819355001227644240084906944043328930988106411913715231053898025285056138619200325970501902572564047703376224496107221921895730147573283640186784747233166614468451388440280580010991190916310219963996770192979855280227849085592660012899968307354143016968313245889795170034800663586477913311068784119728603180665629584892902696202437435648209005371313541788644024123024953250833669872249126024900165240251540202791469961685034069150490001316360429347020000762847256581446276038851964152659063292238784193732054142033875749396523819255471148862631682929438628365334255633858535008127030658824218586234749565543289749480045815403054569338828225087162735946184865902630036472513609757675833701267933136976338352528830377282692497086868099212021519732882058621102496667716527195520067552541383034096689243513073122964878880590448967647239598791258170899264489384735383940104014813010164983313570420285613546303707602384311009435685128625615377804004536986752881517155349482870128726619727459191249283401077925579904859372834328257780955492028187998188313672734338241448611259159832325856690833792566191745236146176144901095675084954985666435750457417939515478027705293254482831604011813175711617691213961202050972498145000896870642436115595717564828343619849410807704182474173603006693610632921930621854875946182905771759459695118436086595772935602400168399985050493)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [538787542871113,419651474213021232288528451082100356161919731829846127616217721978,69726560971024944197241461406066657000479988760031787620753992474768378848375121277798867477318478999,419651474041354784542977145555650750945364265905326731434056101131,3437763481979654359717272135867947345810489344489504603254035302198557,9318336232972651068844007160698746324367480808822454234408,36602664210315654475159,281711595204945775912856986,230705837660913783000430509874289921873391953423993907365348650423010103274958,3343428354628024611539916685723675963668017595711370453584730083208687,6972806994785176942765678291763340241483552997551338265129188052033304394902515933829164319286737015602163199]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1909054331894067794001588333586004984856493613385671407888500034333132221915724721046142650625970285202620657768962665469162403319132253869884687263227697282430759535148804452843683121094006827737767046233566855107150286629719149212146731411391676135513616041774113903610566398789272078512463994864382238585140630733438479224125474476495309014671410172841833747397528203476493913543846258912106070271219128595526584254179661584485450958087779239569785460880000476004691869319658814936727914042568015471979744660857855310264089598336452223205010295418890141196818522669744465801826814429345224441595347567159056868443296943647605492528052648600642446214701226131252764181305981481692775413531085315147178296595261507812895800546474292677923129592495503429235687182581060405697766883956225231140208918102452669204870743135513775113719475914366439217966117811355274438426005682121946463969770164356367848538538803138656538032180842146848348530129459562599999077051512394767758672650680793130563909465836467577738110991868668634190047732461213014973997629509028509134802175758379989626753217140336497921387661165804528841249846206080287811143374523534827257442394861078233919867202373873635087463621077934635399255615525839996613618910566026122290665580310093504114480097136779904100900550188902781058295290294156097482587393396512951190739957842858695233346514647323687341081164940956018924880578584758774500943216696295329086243071688259838585070768408531030210823517819200006848321468617915377923793001976153250313536680782805888199399340968149478501795683025545921971299874913196594172761423690633040794592470910998536160014567158750736528777416280861494587078401072228015533504129193950730718875483606353983964953292204516849507541291394146746944317265708401638962954931806777313365667989506220659770228227489579531863208250692012685425567569697551595847460139392844821169466143545373781192142492362281384226952830933061534611876076571035549321178929381148811134665613443600639214758834706195901417825053881640923198378016196121358723173798158174649628294326262138205491530900216084355437673125673462811982096497339084881806348412736746851015604148097352835903753106006778750669065968739338977384418251592442829217062346785310934767593949764976259903709410948208233722278885040536293308571641996212988759761089856184880283557478255199949091711141973728112560962325620999713257816287268109992109399825096815865081394359384751395984651541398559406893890404530901727186167896121801135962461535570672984972461483767667887204541600020256124099706478175558496578394098079345794893903811496019910434195713321779508813173996691737409860943356512477891303400261234762917836459519369719897487461753464415122930028260150587132761697535289796436986943900195664955389)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3050424501049752422387882274427,299847991454552811915325052,2069037098021378679838680594260784024792792,2254150705626369203962756380703665930809050,85080734133488141592878647091749596944,297428516934256610372693841,51226986577313816472166601823516968282127402044006626723245949,4540050653230051199,34831632655246777528193,25962752079892577376412467714371461,18466193160548954174859596292389381954543202191,85080734133499020891787108883482062738,3723965442225992714942181814165,332092512808854,433248119992215,51226667803275540627497799481435610284445515406465943401017244,51226667803275539601015617404929588330802471224992463293919176,985556772474555569828106395452872690937808,376352673440019119904039050274870266295133767974296361884811668831889376030719]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 22653559636835077792389853385294917211405378907530476450567690299922097190126953494291507542520201397857809578948034532262585986937733787205644887468173842169480838739302732433513394915949800549750788783817610197597908258886294714357912879969379086588165814513403820515685672235953351214811613124149045282555531854960197472088723005611852786870000757063089075769450630592003714509200182921273846707110413212384505157176759439837714458376567832250268105982326410765697409305529444134671248689654129271756233654320025590223538496798483674126464744087729182982629629861655505538497540131513001022282544313935648221597065466766616697289140966596934378556238176545275941469162001827699985995267703454224003773264603034172220064590771033327036964612863661877650101167695243791880672668427081965488436876687202744426038993821918241506974104510920812506556375310854435514400900076467209321203232069724167578658555256053253592770769939953934194304577499015212047277548092411515276397203969525724003813887216160589856311561666083024244539547509590128555358187628802311442039037707060572365855964156461860222677045061869153524272369882668384422156134639913651777472633082048782731702321599596562324454796486310033820778326671348223051948854964820655879446536458223828370399952778847268207303861487880535310051738025340009373444568342454119237742552131759070093687393472950010765515762030432352783789095603139245763094033393861758581080333927568909390923577525072655337165375399480069305357144250082744023585015933505372131447676670171505395900626659993521547160823704436810310435714330015198752117428913506668460277145589323844675005941486530062976787448697703460672324054462362811401169466832887535145629218146686915668422730094542290641314314576960873220443683495255461217944272236743215683375201609326736008113433178937974620315454962227390947539582198578306972347988556550458877823147826779800514437463383772096606213317207514880584134193874914059319745024920826355447804218056655878984445395497218384661308406484272206450186921541736549834206305439881392435780540040572343338997652561880481489896502862879271571771440687010809132706783944629600895701848143647301839538729438244743445029245135514913438652587483532138686497692922653035280994346049106879350316120002619306573380537822181188857060994182205514292683839653166060924960988492377026770974183340172328237867381090668407302275687977696123609125922237493010827725548121055189392049197402087488422583354371507438249472022374869177061409660507858961107507572803834883224549185483336181000181523021936353148965054869218223570585212775839645136161651089694918110715168204987667471959010817688456252368599163877520044966244939026487754828640753933004308650759503792789465628245503736447735965306271250065382633613213211337317979997839622034359567621561736)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [37192869922289237241886,10385792154261403776670171677896826,19797969280835569518417393873236098,6253255345616961036033600533795210830125914221339037806968,295011698258590702987817337,4594096082678395260,2416724952245188607386301280648,6253255345617897667331938819967155330293365452522288984469,33208084960996975358359,35569466310229545759128,1941268916937056107964190208409,30506893262560674916353164030259610,3909313615108518300,19797870205722820133627166364709278,464029343232415,464016995135904,36011575443127452578211,295006827147071980487455141,3909313615108518312,3909335605877944747,3909313611885719982,295010368921859365391839665,3909388382436471220,3909388382434505143,3909388385120891322,481642735677883,3909335605878337982,4017487970317316544,4017421996933460419,2720464469087760838,543190959206856,3909313615106945482,3909335605876371917,3549128999011889615,3549129003306856913,3549129003307250131,3693384928871461333,538792912630231,538787543921113,464029343166938,538793987551707,4197618765568029150,4197618765567111649,3332927621004276194,3333035391398326756,3909388381899207141,3909388382436078055,3909388378676408809,295010370038993982719668714,295010370147111172987040235,261158675986180504375538156,2436561007091605847881825432045,309521317409705596817256942,538793986896368,3549056431244456435,4269685152475918838,538792913154552,4269863279803904506,4269929250501571068,4269685155698979327]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 415107376066168373867110380805418046799426230652338273746925684098453211846747960140363401273728086641368229749263815258467007334136941560900291064497030297612476483967263767252519359397878031277118841835209390370552241390213153155748363904924122572586392935502364384378985778515320648450680008978315329070506334298827150488283234334751229875917927793682918235840858281747347754875999903586572928409063029887899458806637264744953626319073126739571832295469437075318133227098519388262360766759532434228832867498224784587334620146425444799345446875334653956720581678151626217185916314366673205870012071540960823442248097850925109437546194670659486450843956400501749286813692805369238335577115862690518053298081458094926105424327806060583484217892316019008981941797821339398920169959563377424585994235445772509215854120892990667980971657187505741363849938043446597716493940267875259861822189150742025487183271314122105350029240039708662998903916343445609495248321639313596901638433299772804303401825415245596516375478368646232401579089898947688846623171046638481094890866344904623067758314921704549407564259457543903752613482513602923496212511702629622173440277954917453342651122484399410247722560966790759024858202765691589486266453931695949056761969582127027601494354934046406914229140473504168464287295472743700346542563626363802612814249674644327760453627505139658959264663291611376868902306119311222988946342234337827721575391713315812072678628263050891062616713181813156783572713098549522315827005521250314119611497660921157802114175653587982807516159795649003256837314704220499086048022293956087744688110499856021401514727046336607542212571409180940113860127193513784055635090567587373059850036696971289992777555320291496754967228053328858166938211125995676675309647998961996076754555738635285972276663328373158212249516573719777539789111696919290787889805496826480619198827552454001599892218675500492920149775269814824903918736196611208809497338952608137819912321969245707563531232873039231309189671245638201054555004216555149689392972173621562397785913376463697856005117958782300748253095012987467230592080073444337636889534834307169246533130477538913967194905229970145815598388126627994646441848622947798782416294612625804444637064529569803964680695712731482218099395469762018787359883246290321238882163449894524651235183566106457479881768393508713813038681676470325519135479962835381424420453789158474269287203788044280864519705122245373205310788002046042242212209317306047496014273110117279856201918995543645619866126424148333686970083871673672264576702555514322760933322866077226412666501972290047757434407944916387678665483636286810527248402961368538756729305589057333581297015125850749407423474201070873496878796522112894128947030249472733393195353238685880684465331755581159827861294533870108007706435552253967606104499480193305337430067897538725382559775667318412083429618709347922881465449146866735524028155008134041168169824146288594032025939332287170023386043918540021474042905)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [4197601170159841794,4197618762345886213,253900693057180352771142150,3404994012746494473,551988125053451,309521021829358071515525644,2792522055609692687,3404862071351161362,3404994012746756628,2720464469087957526,2720363298985619993,280499716879306876570186269,297428516934245598341313054,3188794843964256800,4629973125887439395,3404994014357369382,4629964329794417193,4629973128034923051,2900529283439538734,2900529283439997489,4630107279459365426,2900458905568555572,3332927624225501750,3332804475701965367,3188689285478363705,2436561009454662877050690351675,3333066162691519037,3333066177724297791,3333066162690601537,3332927624226419268,3441027209422123589,4629977526081434184,3404994014357566027,3404862071351423566,2900458905568817744,2900529274312995411,4017487970315481686,2720464454055375449,3441027207811510874,3440890868369666653,4629977527156748896,4629977527157011042,4629977526083007077,4629977527155176040,4629977527156224619,4629977523933950573,4629977523934999151,4017487967631127153,543192569819762,543192570933875,551988661924469,543220756853366,3441027209423041145,222465965343991384744145530,261155133346521670568653435,261155133526670053709984380,295005647204031185825706621,295005647204097173703242366,27747218096864454390399,295005056800169633320153728,130083280787847178787715108692435880935307416842883,37783111678449780798084,309521317409705588227322501,229723652944902799149249158,309517479982482315373720199,309521907705524752689803912,309521907705524744099869321,309517775202462693835420298,309517775202445088764473995,309517775130387494726546060,37783219778036588032653,309521907741557939702280846,309521907741557948292215439,309513052187373504032682640,309513052259448690256654993,309513052259448694551622290,309513052259431098070610579,309512757039468324679856788,4269898481625084565,4630186451814724246,3404994011135881880,3405128185109557913,3405128180814590618,3404848875601015452,212794558642941571084333725,251482546378114711788466846,268409573888073368427508383,34831632582670418064032,19797929663126354065530604550763170,30108635455098540700324,267204780931648221076173479,30108635455098540307113,552017923551914,552013628584619,552013628650156,4522100060757832365,552017923617454,285334240503034159461446319,4269929250501964464,4269929247278510770,4269929250499736244,516831403193013,4305958048057799351,4233759698275676856,4269658764196852411,4630221644776747708,4269863279804297918,4269685155697144512,4269924872050848449,4269863279802069699,4269911669321380548,286549955228785302861951687,286549955228758911361659594,4269828109657060043,2540322671741645517,3188794843963339471,2468265085219910353,3765255598414246612,3765220414042157782,2900529274312733401,3765255604856697564,24794892297952102757086,24794892297939217593056,24794892297952102494946,24795396701117885362916,24795396701117885100774,24795396701105000198888,223678138114639618760291051,214005550966207424289485550,223678138114762767283827441,223678138114762767284744948,281713661005989285024936695,281713661005989281802793722,280502669871779273676960507,309520136601859309996356348,251482546053851139497538301,251482546378114710714725118,280502669871783671723471615,30107626648762680128257,30107626648766975488771,280502669871783687829598980,280501489100014571170837253,268413411711666180753928966,297427631382417280946877191,297428516934219210062246664,297428516826132819005354761,3981663682461053707,3981663689977639693,3981663689977246479,3945494157615641361,481642735612690,4017692487531311892,4017692479480083222,4017692479478248216,4017692487533146906,268409573888082166668014363,285334240503047360043430684,227304030166014491901702941,281713661005971689616749344,281713661005989285024019235,4143764709392560932,4215875087505732389,34386910944130993795881,214005550966207418919858988,33945342142012089971502,288967807336567059718845231,4215751927169659696,309520136673969689182352177,309520136673916904034284338,302267762383909433500447539,3152834207538492213,3729294959841915702,3693261768534537016,2416686261009979831313793168186,86238320838236439354591455693865199818165680747326,295006827147003810766533439,267204780931709796948554562,228505427822304281140048711,228496573277049315358847820,194651372802356177241944913,228505427714204695943623510,32173914188804359369562,538793986372443,4629973128036496222,4630239236962792287,3981454775251776354,538793985323875,262354761052221473750299496,538792911582058,538783247905643,249912469606897050685652550816464810860,327677015372654,327677014455152,393665163965297,340888605832050,3981659298641621875,464033908142964,3981632903651668854,3981659301863240567,4630186457182516088,3981632903652062074,4017696910007612283,4017696894975226748,3981632896135476094,3981659311526523775,3909309213839209346,3909335605878338436,3909335605341074311,3909388385120826250,3909388385120433037,3909388381897634704,3981659314748142481,4629946733313405844,4629973121592472470,4629977519638983577,4629964329795466140,4629964325499450271,4629973125888488354,4629973128035972003,3909335605339501477,3909335602118276007,3909388385118860202,3765255604858532781,3765464512067810223,3765460114021299121,3765460118317052851,3765460114019464117,4197792511221314486,4197726519855428536,4197862859297272762,4269924863460914107,4197862857149395901,4197862859296879551,4197862853927252929,4197726517707551683,4197726514485408709,4197832090420261830,4197792495115187143,4197814485347742664,4197862857148478410,4197862859295962060,4197726517706634190,4197726519854117840,4630212839019918289,4269924875272467410,4197788097068676051,4197788104585786324,543207871755221,543207871951830,4450046872281363415,543220755543000,543220756657113,310712679785004512639497182,310712679712929322119508963,310712679784986916157436904,3909531332636324841,4630177654647829482,3441165780369028075,3333035391397409773,3333066177723905007,3333035376365024241,3333035391398720499,3333035376365941749,3405128181887939574,4630116081994839031,4630107283754333176,285334240503047353600979961,2900529283439801338,2900529272702120957,2900667811167220735]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 9745526396571992783572581963148027997508653253389337348394477522192151987282171562290644479489298969908293557721279433227188066926824667924557069839055272153957390867465468249438637698899954376098941681741385677393646307072795980208928632537060535119190534891147179407196935147247440703558062730519391802100137562330677398839862748770821917710257010153886228365390792940727127562851027510480548818431280876438527343370192623404818251252511726619051472639999330867222512667213029523998113301812961919403048325077370920612302587189751272331486632773775165238278211155407545231178816796775858089060708213735791371608300068877631417463065924295799916546796301547589449467500613177781334389589340514279411599493694463265837532863898845560408935000570960854902027845602293766105728801307046255577319356828791419509527012846054876409225765137754325274501109426119906041539683090139851735858139505408458335519691134722021861850960264888950203835849105126920500969990123933675013174954333343673023303821754677759993877939252355607831337952487235504419032633329712020113654491890894155081545447849000693710534979600756173206306606789591577870091033432826500724979028451070353530737626826784390086330785151148492351208960235284609081582715308005395023505522906460925658180718233667376420539761075332800711164297347678121275172573058183340204935411225177495385464695876349167037728941668766234880004791681193040768261425489861784938762694081823822811660744913741982614909979090350622476640674837581182172489951607258580182881602083449398309583574499304938252424500129067519891003004709433245628418458672784876195806317489053012182942471005180426624308944388366434879924671713060383276873588334977848701697764980646303045012893701336664606001899871810613939104982026224603262780033294881557931088292543087712980502471519375088242152686544702214689621393305177069897017761471508886547528208542043865176632243167280704088083688854030993362682526272053307693069709295182757247812944184751680916240035408423284480670119415304484162960224985730389020014140918469353020000432223521479555795821981110910832999958386841768005400751901017341969893439534552681360688925153527406146606451174587408724573422865839617097435543130702917830643131573609335223615171657042505041452366336080468557272623446960992400889039791772184270085235106339993451535422396124995664011936489075407964958844939269444883854213185165618401350087525819213363948810456294163991325615894308804325679316061899429194937251744081090105778508361645050329922633889796123699589666820309203329027778928820711026702023294818964879501548043040835597575615162409939583485420080362917224812996610831781290571112169572863636593096323384464967107421048421361440126593484071393912690493870133734912456033719778139411820481180615522652412587430379186545055689974058824861981508175487459432492075535835086818515239855017578894925146836854236564503157864184154565744248672254679180657714329106851854358760707714987922726107456160375690305586072181360134012454995271726611689138593433589239751111106110115053890633243618858185834890917169864517520249735195052685174747790849070104302753825453586676070704157939032139585989524150087209454530418860719374535311427165783848738754831886573699795594462956743399869636007872574218470667420868377222009922240128956216062570151729545949696004322826209918955309174876938692153062968693241794076064545815552714178880951658690518115112348791816662024853574968833792805999670862572542707812624199058910043046371222912942636476283737464460901768300236448733071711734659642580505462655786932312071750786370954545970994953970330907425480808034056378887162614995646613050185612758211958077401360542188463833950104976952050653987433803183284650246361519389658079312661337773113464286893015248098208956223514877621108922003177492835140070371466909471434796501863490956957694)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2900384137167254528,2900458903957943299,4017564951967118340,2468265085220172805,2468130931916420104,3333066177722987530,3693384924576101388,393660597941261,3224940212033041422,402469307429903,309520136673969680592417808,309519841453954130643530769,4089701713528894482,508035310171155,3765460118314431509,302267467199971058545210390,37783183744840985621527,2972668238117614616,3044796222642992153,3044796200899720218,2972668251002778652,3044796222643254301,3044796213784884255,2972595670350181409,2337513710559445538330243380259,288967806904151114130175013,288967807336567059718386726,3333066159469376552,3333035373143798825,3044734633616618539,3188920201175381037,3044734620731454511,3188920201174725681,3188920188288906291,3188920188289823797,3765464516362777655,3765442532841108536,3765464516363564090,3765464512065975356,3765323785583473725,4305900887143363646,3765446946993747007,3765464516360942657,4017666091199181891,4017666091201016901,4017688109082424390,4017666099254080584,4017666099254408266,4017666088514827340,4017666099252245582,3585298547746288719,3188933395314914385,3188933395313341523,3188933382428439637,3188924613448315990,3188933382429357144,3441152570391802970,3441152553748608092,3441152553747690590,3441152552137077856,3729418120178447458,4161763684406015076,35274102256442300445797,3441134978205758567,3441134978204644457,3441134961561646187,3441134961562563693,3441134959951033455,4305949251964777585,4305958076243522674,4305826106662466675,3729365358919300212,4305896488559981685,4305896475406644343,4305949273708049528,1584734937823747352389596230780,2436561007091750084027724608640,33945288105411482236034,2436527152446596538720227439748,297427630913880183925650566,288960574339203587943445642,309521021829217316309972109,309521021829217317921043600,2535586537648440792181857596563,227302258882196275537261718,279293744088092273029690520,34388009956585591944346,19797097653767791632988659221410972,227299897410698060177749152,227304324917506126621848739,253896560878381844193555622,295012731402221048802194601,261153657138559822728279213,309521022027578026697700527,297429992673582371053253810,19960169120815644304629995424494774,170155463524823686767427400600671007930,222468621639056406016046269,2139341748600753815682359768257,261155132806010540784628933,2139339328978659500904604513481,214000090081355298722165964,27303343091059478246606,280502668286327467560154322,166828499292906827820227497280958903507,24352170440183073256661,170160981231656687144048347234068346072,17526062023222714032383129681835226,1733309505859761724858858747101,295012731600467404611925215,2139414284445511014554293712099,2139414284445529079530338071780,2416724939404651450613618488550,227305210361248067991778537,261149820359863701973775597,261156904197888751336830192,14929438187508089520926071361910003,33945288105393228625141,2535596211121753634608466638072,1393962747637560196879402538445858148463867,10927887883476289683600170700654079898223981822,89521257541437765088032765950064113035155526006016,1334005251587331226591496117914216844145921,2535562341126368820440664421640,295009779653006064391697674,646567599135480330993729733594537197766721838753395981,19960307770096206695849335431410959,2188940354106518711008780498195,86603829616416445103703673678057666148322293626133,267204928253599367701542168,543192569820441,51427118040398589714932668124197580179456183671387227595355442,261146278386880552751478069,8519570758177059402889998969207625711996450102,32470161141624292914488,295010370038774063212279099,19797810808792143845019493331154238,261158969818808070590870847,170159033932141251440337205470414124354,28041321078955369510214,287757109908769475543446857,20771623968550035493797628031808843,2535603468218824695829374121292,20771663611648611601989458031818062,3114405127674107891738775713332860405991536496715739444563,20771623995127216659456479262946649,193440528647535644902176094,295010368723722972020094305,288967954964510066754925922,1393954106114065040293544507804626042172774,2535598632218290407786259166569,2367204931050850553443844568426,35273904049691459269995,295005056259511152869815660,3441027209422124398,210371393944979154694845811,295010370146974803480032629,20771544684763355480449786313717117,3909335605878338943,1125555037457071106449221045329054157815309978208712086,2139382852079269301783479727514,230923870856338766511945118,51428148128861814917894289134835321236753977615121307222717856,20771663609228546569633141534504354,34536232504485276038564,297429992673586770173769127,34977260795473318557097,47610958836590701757869446575489486059539522773809224399599018,1290433157317732867077861960576318361449900,261147459050506075830662574,34684058707055683253682,3441134961561646515,2535552680641041085551484876215,2535552680641041085551486449083,309520136169463166354863548,4449939106989618621,265990098719082874792457666,37928235323162301871559,20771623995146403237001125813040586,20771663582629964478425108410545612,309521021757291681923478989,2535603467923100116571523134928,2535603467923172352289665988050,35124870803259837330902,2198842661361722366229431203290,4017487970317317596,295012729672812405223929315,37044827386399963756006,309517479982480116350465511,11419310151569971976482688010827401681867224554,4269801719767414251,9220223582685836806768743162725592840011087692396951778797,35273453658931121894895,309516888839801699788666354,6277748302984567391541311080869757752016935580431640835573,2786616250902425889251719522988116192115949732087447897911243922724627028040103415,13114111920998821448981931149727275135630859986356795987800126604377058377304442549754,24351954225629182440955,281707020430324315832628734,2069015164136825738992925721650736446191103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 6584347972955917520567845525688066622883334005863771985381843388947671089886480434584748018130368700544629867303011452054483483408329203769177389799108379723199061149188556889160183952471258342760831518605681631301114420723053648780917941877886139265491679224234770337570359072633798108480746704575482246346142328536378373180043320298573209004764224530886906501694803082676786086503234148286216641317499399652182281827927006023232128154050699500813262766817716452720774355932953011927925422536203529163818226240645084605504616948971129927991166549538281221102728410588402004704810093130594481643689060364236655147569154416525416670812542964549619726977318968758216589991270880558858973748602845198008180844123237928904138856429151464736928854823022724637085139932734963501016756285581632445323419464271079555255032496958424362792073641036424097254227395656231355617663684522323036181624052890561248881601340024770362759450518609546378529974733326293102872233927373814470288370435020764168080454420730784604256694039047186198358614627264357008359119364553873996436993882919498216168632083931233567294404077265788743120638361577916616059558927242247255028168299941324434201018015945953252136143015739993167047235262843999954426423044594173832495864774066433437534669352621661662666500510581098635060414278578889320033011987104641008123596529237315070207471323916258005958271438775233240807470664501526228646418322040705886420217498523644570910115560643290004481112343815773818803887982131161006608516321200613667010846043355983962406236185784664009982966567914207815697224128552694036549649251800280358829720604551690302825516155745329480144925258938265973541605910155899447862355643844630344717198119964956316901832801690743907783724195772579047700901288200144757793737802709447115686949499777142351378658905823672446646930830432619769404089966512022690687033945997155143993449864079594056301449212035852937221348278601486302973526797141607112232384564001480649966239767797515950914248198113633282737036962408834253464830285656761645928098189972957567903190931556001206166943473985060006929726292953338933032603649002755312389339793212554499409757655680602081567164416089954686769489948057778251618958184921823330942342122807059617231401949810279754597433674753037127352296026485387861026016371295174385179717829024248817697526013115335890013400203473987489919944018962787416301607880446437506772240530670362540136550938455870519342662077065221874573910393294340025604110483281915442275610936913174641401343030678472179895574035045460879566578521659741709990830002100128867247944660363579904032967654390516340048311847126050869593132292058672892432465841608599931984672535473135750320865775972826946196839965160962123852188310342059211978489937486682215164122016667785626370731065410174132107242358916849538817266618342060009415406019667131064753536605843143734761282069215476804561410142613751619174889887426484852414272841129705281230892309898033349107739234797475793482217231452098054461580849159413058080160138015564034365209357341523359321450289492243699385595629278215897006796239757170635779881795221837835091192770614472822787123429265802282852882804494934037007805692767477801840119289046674233696611426940748973344157437703362707905885830990053867118257867050693670864615281947404368620133482378358570082032909475638477949826619640439963122966388765103527563224057499590219723910241697933335722694551879882337319126366530918331628226255359658091828122360392013298959555300116379060418526053747413750079268994170621)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [34683860315545277478402,19797969277208054009418049148827141,5296681761887254163642724407419620692102433243904983840264,3441027209422124554,2416724952243531265129094723083,32322586938345965368846,33945288105411483809296,3441027209422124562,5296681761887254163646048613224020786278236502601756718613,332092513105430,340888605996567,83085188219319142924822189584050435617,287123064924724094276169424281807762980,26611640623529107078737551063004709,233958488471912458624851263858265601577,29856974723800044570442618959869482,10385831768338971542009828029904430,2535598631332954807236491753009,28558900509164714169729300489090610,696981374021534866810227271243581487494715,85080734133488141592428278340436244035,1938474340883302670392034583190332042950214,3723878399419406515654096598599,2297877871589615669211180840520,28558900509164714133691718383449673,36454964027177931060812,5296918240159771736930995282465044899543584561484534003277,613631927649310604541918557166807309013793272907314767,3783433712218764044866278078032,696981374021534855929304634939154931463771,227302996751809671010334303,3723878398829110705291095979616,1257898213499792208667982181985,16345114913037968505457868339770150913101082983491143007530842990057764453,10304702164991035805320445764056682,309521022117588448206272109,295012730825764712262678126,3496093804675423790061449000559,20771663611646397596335467165922928,253228318989209752806616308317693294198,227304325025605711818471032,68697178672112576322855961288889438056367640950400,215211524946524076824802946,2535528504486444589916928030339,1465880603761299216141966259845,85080734153315734698410127704976275085,2436553755900015486608018257550,122302606976210525231227183333777127057,215211524946524076824606355,3763492480381300654491941320341,227304324917462142935250583,2535586537500866839592181184153,696978714916476474264982386881187235280538,15254204377536866687000707178313375,3179184777706098137872320181920,2307770510242852293463073568418,93547078084425386124579238983620977641053162780324,297427631382437072156178086,85080409446566175342656931329540634279,696978713942881193163225410263440180164265,143571390723706983691033610798794290860,2476175091301586310109243389613,3733781915305984538622388876975,278081128271184132114953905,1290435816017202520108163290028941621212853,2535528505667036210634339333814,20365975771641299059039754670257849,2535598632218290407782499497659,3179184777706134175465432168125,250273620558495683493508799,18986494603093320319665847245747904,309521906696472113339315905,696962762638974782829834699970739249886915,26122913731888301881029,19482031767178800019147,1624356273226471383263620118221,297428516934219192882280142,2297853678904484611162687846097,5709671416650406949497135959607394583182620375,16771336503528364846028014775937052101930923740,25312216875894822383383722405428847001646722055070676380956381,295009779274655323624322782,309516889110017677432469215,261155132914114527249053408,297427630913871382464181986,2069039090078490595482028491952406785701606,1862074615857860480610784917223,3163444984615593443094841534134565021993262864334953002731,27155877354625513436911,233955243335930953367348563525986170612,33913100087572523981766689873868534,85080733846266708632088552369308710655,1862084287411306759111644624641,3486233806575802344279947097858,282921554708838226303334147,27747218061667197400836,30506011840789780536712614140753670,18012364437589522808855196717823752,309521317247553995839911690,134469569977220532463045815274796621343597138556689,469077976774987722344511250,204716121522546432317279392719275898645,2436547709794907636436384298774,8251945478917522665645625362517447894324885274,29075095441968912054043,154870071730134526129472186684343236390,309521317193286483294435112,1822441187802325005536764639018,1007320886820101421965167302425823148816173,2297839172975367025300565145392,6277832133988982715198365256597331125532059462009151600434,6277850113384979818692331899274797930913585922786819094323,24339961202507793713961660450125621,2535603468218554270910697518902,275159607076763946997125635692680591162,20771663597138697861373962836719424,34536322565486463104834,30830530401702795198805484865238852,103975590020780489202349896,20771663611641675229852597520709449,3050424500902124420003460167498,2535598632220308038011507193675,696978715322273232442685178436080498784077,680631866995914133150873128832839021377370,691536856232048346562072438830242864871261,30830520495764186554722439661008735,268409573888082134455531360,170160332115212391907878313500628924266,28964152526570973050110250131797867,10304662541237633958188501883729777,2179035620733156281831045216115,3050430553942991833956418369397,29074789135630457386870,30507051718885703751330304679917434,866419994670971,309521317301526822622410620,82956433278,19797969284462346526698982211893119,34388009956583444461441,1197937505223938101509312914254782700894092,3486193907448872413047189714829,261155132914114519732598671,2139382847946568092348486039442,2535596210234580506016970192787,2416724948111604731999782221717,170160088815503791401106830765908244379,1257898213499503969488221255581,2535569614457565370476894107550,3763624253295746788246847109023,1584742191379025358923307431841,20771524916418241695876078283929508,156864157677276160919544403385244989352,1938453072505124126963317885601132298516393,1938453072505124126963317885601134714435498,83968790560857883665128205353010952274606923972343530946836404,277816521605200270749173371189756311477,2139414289463565887338894276540,9342829212264654658836209840592815138541645832548680087505,2535598632220019807639113578450,19960030355466986186761991059453910,139219004098505126590474146291579996385255122319332,2476177510334591968354629728229,2535598623364970281461831841766,30830520495764186554687263879346151,1393918878164177235170451976055854654732266,170159196122078928687156436324649285615,262355942148324517753927664,500954136062493824407581913666524193273845,2416681425307079708164027463670,37782931523471180511224,1897353816589492965199953132460043784096109907130552462386267053097837684620670975]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2904816744559289317758383425332879517683479058547994843793265785791600651875458807652592380432905274774389825375889211571002895691586251933201684014115351475858108549241138229676454272053375231641965962037145868146593403160819272862089255147256678642613883041501217159895186639062639281763736927616799875482119453124832343221600163583798321589724919657531316886866140744432132961246637346189622001434950416788963869840780509510659501602600254701385317487628915765847963892769227124845265926873316178847469239906731014503777664038677113414205299890566713292280358624244533920745840189858015237239074315607327308480164521054378067371041362321564571616697799590892550641451820972725422740364425749173630725138258498770827774091641182287606181949495677131230792521889305184655794090774333486759741567751160756643159607437525914216694688082444525651616728270284954013080718092975328152777494466884964373385005246953376168828227224395596070306926177026315649159512567434525223229311792564139811119723978520576183432913996468270159037645668325195168136938446634374501890409845850582028973474354959127163363149495221084177872366116966525153709381519031822363276975749042342590333910088111092924350688903878392464794495085907177171671789188099173062477320283841759402322105003111740768768083531822941160000821357346166676626888550558374327981685783778170908575030321442451554381532970233609932674794916882491208034519463195362441122470706650027470174540269525916808908504958950515888551418187862711454041987487908989145572092122968733859004504665034240521886692945055423719581787017160917633562652184048610872148955878528870504984696976214217737497799092480919368507489368200086240884262888431996751948205504605036111212191907110569040093725841518420253898035711819264046083439995732531272214270426641104327054014460845438010239521678129503473289965987524349083528490752665092768743316736632577509567398684086287000717613570421200766233682357137570630339621540987437125989277839273742254360584303052666977361263583638514432781532510492684566814073307129030753217570093998196014460376039502757692360848672758224901014610111529114466609535091810935937303528714730882303888765909361615582876840993931716718633888655943844384236030593798793641367783081075092781898307122952767426674159646199351274441802861668819471301637725664514678659036212099719619765611878746242241339895085343705351671238048117508025932282174953588039232201647817094392294012728575340357790293884915965410588936470131588842747250259420733993319258616807371019489391075428824397158828178486562326584268358494042827787449518101628200458188475253084164787266775724771511585285405843297217644223299310537822842184977801328876042015774076078042367121222451697400392263628607572843971468245242702341617702322263123893614795378463956725460598532825390719815775510401398806053029277956351109391537213471287434886476357208645011483844983455916719817437151915433351010790999016015578776323296878382196328324506474154592689132528474154867721080665245755476890060266802319034699145810337468896783201198492271140970336296401189570338364736827902488345374114786065500730292167560734732526146422886272116446258888386391334898153273237276396317959621488003698781238475778229387948278745369421431454093735412893106467064512341738201185231780215488313443375488409355463627218191846929253464840572770562266800286709863964743965654629362321954002481610932346)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [19960169128078940508553665413691444,20771326824241697713866615808112699,10466961441816264005344991806142541,23041728506159402168703226862942288,253228318989209752806562236530835994705,1072658424582349537143467203701044407613526,1822441188097977417226865096791,138850863026540567934831976590658876759368690219103,1267796893830737765706001856651,4120019207563023184390914062492,76335589549566549297405889044357019713593262335067367876245668,5709671416650406979207696902906889940396292295,5709671415983845652111005345344592256787331277,4512041061674683240812510780957720245241588216834038577367,233957190397697824917944151030761273652,696981374021416008849387202072283873687861,5321198706520140365005424636350884863289405949569365326142,1328605927468720335677978780196831289588041,18824235340775347997534425465764176,355453291894179808251121214649723952308173449830970036112857774427,265995558306801545015474567,2416724952245134518003498760584,162183666145517632632546749664694417802,1685195792033912514941190235623782278481695821751947258642687441648081,2060125672098058715791563438546,4257217251142067070481818848150015152446339463514151063533816366033525849486201820007722457557845121324694003,113091575220976119558338894536568016574157399127881249834512498593043843267071]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 1162609176542176102785481861816889163509468284237575871680336918496582359971767707986144625937527214983964169917174392625671727851330341778922205761678498876891243164509115206810372891140568871925103343124159854370924705731053740820745799282827128512758547773650835595671624410461316352348128422513764899537574763521775359173145332857585285314877000326630834112674763944440540116675025391601567726126784274135857336581058530762274348717144190572456676345127078908098889410142587000089218352730485024822990027549633587336328685992425060976672724929286162785095644694373244795444767499008584600769059530972382445478876771195317356764424314685837885849457639392133667136340767396020426268233524142489661218273781704741599602407969120025715319753044438294101749683596971696796710881874465673403879720967892603245317012508703689693724706478589112172380035728755484264800528589140986936986163955591457275149610036535574214354111105026640444740114441644010927553807262062047459899085556939233403116860237233349873467850292373123444914625842016666132107976040243075043615535289616900101548010224805518856798746529412528546459896708047241911763820019900285673879412925566119051399488719067990852569768819928673718424727341629294705558237210842890518406968913798021358013656259177707542984307273834431249635849009182975435506969610687457003868452275523290165967162106882666277360265633104405833479579429374473558198922970912373726796862048820012925709524262670202212330108261656117957358329090119797060592722586557186953643743076607366565388100303077459667929950521627930870540470409955028587075157018840815358893944229574470888474869826703605642052286868049499995208768322688499580867032104472803334910561257045616080430451456812638542648069384093402264944557031089322923285040182349331138545085072430706215737592108299350885548802077824470313027935505854066790161813044551435795682096303066151743805154902897169497786794144046380493689990342867451767221757893400033367173577191210045224581366977337732256120099389918026553541135270823438491800181578102672526484081528477120879395301219805601295852360427014967685957266230304277844998520522916706570641334511161264650216240623046269739084194051770337012013783923253597961636371949884363436697406736204345511055921636605578793497465992541411509678347954859767701142076549462241006281137301410771193646022131774820594492597653687958547756484056674478412813648578561992394258059833803485808121713195540773797668538164437494534493217796248441698312661470295739498862897517045658766955344292549705778265873224848496342098269387268557558969029379193923439831044170891641734190212206930030219940615317366787078974019873949193654676832837749668494221445775656951284490390752801118052733033079770674012380411899051066571816729670309739380010998338302635950306186129526115331776660495206187483126871933793731488)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [696981374021534855929305049270319038741054,1862084286231111481546499340905,2139398573428091102713608944279,2139382853850444941256790129339,17525824338733695121421126569835197,17526081856871222749514195301317310,25111374140291102453162710212824677816200036904700153019120411,85080734133473633892297085828121541408,11151712112845340789462122867077162191831743267,78926798087284741428571858972036197441888242809653,19797771156017880778713777266506571,2139382853850444941245515840411,85080409327713050205361769213288430504,553780513980172237312594242393046687964986855264271275,25111374134301868431137570167372843297736169310759630625979322,261155132445660990427249597,295005056259517751550950353,261158970233154638063090643,23854120570299820578338535394987738345432897263570750542570543238428638207]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1082764750466040691423846415812741383959394533134537595512437173509966095289248707405940234409042199609710330874077220045973671435145259199684146152714449589049424013262336143515469227078932094351890429233839204794493392207413162619624035786757227017499826702019947766496187201216418501730553278801153620742976695024426207029039857931297231549567681668980916077399070374658011467074834904827329637807414800681157107435894672835324923411429217323249480413601358993952729815526909739917443680905900691352627699136523565678024948663464305154469007106011772357164873813861996657800561659072807582736344518767095702909120458057331767366433299687536889339379184066828337039836366369917853893380244235481750982774431773787309353124072332108920710488513193825617054093591006681628577641063774674596349811554731024507025723992553819717013321098287351609118451993466458480891422954482879010067865848608618769316976401477079104878599802861359276027372042823233626703120563972062412553733411225011090583195367497617153167158188981287540857082499194111222259461937215441598141083270357218450859293471227958103375330144163655961630325752360790001783108497527192996896825911368053345342711203669098878724335888296048736707979492979968777577818541235588691264884992495646685323880153534482476165000053400575066158123297429664806873674649163550168963497549168487923072128135520420170139082348142911024332617900540949921775806797032087511151809124599412853617668627747102520832973302770818205174386681465764169153363695628537832690294689409525599032133059992258543063014612530916779160789234750998935129747111800535795772728336314856411156212535311245089017308053594704234928933434358773905785866019911273065495523883116432810651361707645803255003158139692270186607253907122541325729033940085057369037276321179772570293173687716361197211893570371927724651056637610018472428306291009698516384904953137260255582286875230169516615134075016222081383023160549983758918731877604033290756004612216485046313878205014378193210647423648879571039635224855371229417154928594926126442590016383974872776617824705733441330276278039022763591981634596975143237372785264328335687301494092225254595526293513376107992660288528607374235412355222163747085335537400746322997873548792459736518303723625001438826486353223678819769289924348612523224682034971153593177753129689797596703497483342428005007787862482333357976695820278918775585642839822429146649708026768721910806455966254956288835271743740737014722763093498940082294355672535382003708338793680605195012082027775130322773562000021886258503267302526267710718829180252385432629543251528642471684762349155049638657371017604832845248231028494662031963918066829081326901922157560402333418153334182484456705494490061695854454469768439696532075018286783462772497091620207931762672682291738387203220925366595490688585441000)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3486291835015143842081210907669,3065353287878646048716866232413206652057332531580918447156,2535567196014909728527961308217,2535567181847377903568472554564,3065272472318732789776375511905775564292406882221038910555,1328617233046934563349871148308126406163553,309521021757291680311753879,309521021180690184077524120,42388365009856058952984241292279078079973869370530,5174360963117194696409209141979780315047672996,1951196625802976387225718537501,277818063226809448945831058095985016102,83086648552810605845092713786143030666,3065278458994814706487454203749771578366726147834718076344,83085918346450797260202215567088696764,467348404991294796385255421504875177890367112802001785678618312128,205706953296136116553757315131579866437453752038777630594709994973,5122745332705716884495076299070965112361176140345016010695249582243299,8631661474948665881899392325356801278245269654790413762024,101560395325251169247051241,206402257488767428918385578541386610820824684351355471582470982044645536613113082499186175]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 174524096383321198795685498769907101158473086773070670953791368993502224277058323171343520966782183021500627109064662715307293096360479791504840163673677948606878395920406698441051547023907275181351475110139609003291890034249359640558953815415322852797807478976167425215254080174172947295431044231936931805369892773548809258286690945717976046799555880213020791741009762039554459871057554137755535237622005646006158492224782180724330689571314048246579488525936679261641211641539124939626820733299407440346957721604148893028727427699781880275589808339551502735457615867235890255240721101188068163447195363917885382073391939644698890272226229411734098265670145769665184378675725961455311935591468636244149990433940528371057477470999969190327400876902327083043599782789382424578290421478803986257673991974718018691264979093052676366238848192987146247100746928034129984094804348360133906210612868479422737963494135635742397666614693761809048286688933153948258665162371613717561885649396103564980932045293312226739630703019936663955073109895669694239969037495815462750012023302508978740221021099639213679687544007986772646560259435949446407138389790993867427805211997355137981552307911815765620939442547458021389904745458125286965344664364928149337942582858785696235396982913668776793543558292882844162141866159982994820076346768188551081986697133750187705414816891200124301492415071133452684161221740308077428240084045618187398607538056449317875532276189220631895888556107770358616708102838540098087369843714054561999452138847802746735433897816569906714287142962108028662636132312885294774223787296149784870435306368619623870732602360735432209156247382495219474955836104252681406869469076353452570443165512397147363645036973526426066981201941776345062632801524126022660083569213374535645475791623791676472160664545408769968071624567152367262343510792162264739260382129944026998649576143465027689754615201867938629148928411342110448859070215261598123192365737822598149886801325374860258254015304923792394044068884223726637721934814482877182708542185122160256805463828510973312418092747805823404587667151596198573856381985260198599094059621638443992230193906249118008916295099689628731043946301251094325506041016218759590553748060635378846627340490386659464877594110614272145267994973372388172753142936421214346457484024673163534332674748938931647554909085892802763072946079413616516742696563484077660122777965463513712620315034021913473075969095115863102302963226661661990805237027324529407828460689710856268824912522012886360142545505001621766385753952263552100657483874349763432776225974459085622463513744454529712031512152366140509991831097746598876533070941592537182378791634862640764948180002466886725488610451656357818057036028565305182869841948711280856052790281575644886545909026114290897046088482958997121217747607605450887346230108296350637024504)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [261145687928841642823138922,3763491271455481050865130684101,84416119897899106855437551504955588433,374178768281346756878102698737896610351308613106155414,34977260815278487682968,9813509431482848688663910144334578376822800313,5321204693928177395072508068983497570189329784803785752529,12283180411961268638350661017354124927768907853056186622208616944890572896176725677637411312648169,12982128803609296297551719360380908,5983569022246630793257125902166912463904168416462330544115,546557873495772914723798605662561886473837814417502405837044239684760769177287378986073013449238549512191]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 923730118739705813908751977860331077481387838365842536110934155450331599321587221589130727846506542593487449683889855875064755676647867034186252345167890343734421593610752984080985599247434909076536326229102367262380618922308617418918293011418402781942154991771707053257765041249207763214047599508264536161553041402876356963205705326682133036675080845856206760142359141736031884146357630522299783663601316548307254123250657924694907447322989895321783466176528321097075643729085630933695477073310038573107918834040794579350557351291715400370176091420440752610447799351277774397544436036563770750716738281708689726218703265873786492819493660037248782381520306479815684397960381307848701554309733433042473270215546650371479556307145685023538357304760005008074091707518191475825856975199113167790168884321051640352411095410448692519752440758568550038611966848072944326301317456519450829617423295231177346106484808189446389144029213375743139486282816669763828359078792337206832910419680275728896121198859905693369933116792586405637232437217450649181722822725682723680046539968839046833447002909287327749397866471981980572149222204917555061155835331376926291929481926775634751895777477248622966022440549636999337773234475576698510277592162731486482847445218336011439117015287484293197382203219615241158923727021244458026539767700293594913622544083036952354443318290816190440442703848807100212013398137088723077738649379267570541644861738887139700080995872460924369254403210553438300620712326160806785091021609815234637208202177651882674400964069624837612591650199726712982800786467928672045730848286263552660035714068293463769218134950813905457924783780210304139882641947313595756770382328785706793843813356512404835799694543124778614973407073759625336030266642176879202417003736790061606154051653153727035582173194717189865073269984202605477216960879605711197556511794262620072450196792450084162823888058037620546981021246263411421129302381607841558504048361407986774555733721952538426678855759490476931351859086785858339836066981354348842067790427575294460496937734223811223973087096262731518770979764382194978138268768769097141601762970069506060431997065635571350240141431336319036690143781409004967038358801153905168188027667079008234751540849045547333044254250440477836731026301424120871067852863556080435810403642737022614474467819221356506408259105520745932039751351238540574429987369033889189683472007006691257010527714240528502536812184535613453742587410938235026636816598052305743230553021585521966968002974245093360272761883491065232446401609419659489166827165516127153839827016998418374001003592533482990864615207183250448898465391970596076691670730776407363433702170572328726121668912599163679123202863498592631556483990929081966842480267836365491505170925268624282830613592862461324300157)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [9679220394877206880283058678089290183173914695,2535528505667036179848013299784,5174322843515676861567346148466867138154086476,2535603466890064579184571400272,3451235209911001270266339951540423461234678302851716639689901351780554,6277835138839203726278978996409780940882912530005119090894,288967807336604443114193107,5709518950208928827360759429240411201628324074,696962762476675873783705716455694924300524,85080409585220295445897991634620662000,84415795537805400529972387965500178680,15543100234324618193337285541233326211831976421142862728893050813020537532010816520459,2925457010531634569784046159098211930101719205960718238305769861824825,2925457010531634569785873303753817941116951510430232863860677849268538,20771663600763407879670537334505787,377171923634600446054583845275299557975563962954170689,6277832110603618429621242254116124261061280616894457233730,2925457010531683633589154589045464271530094461964047799065214474928451,24795396738501280448836,33831970415302090834243164547105252,3948091672601353917671546384613028619267488131724222284263,170156112542091316681658199807118721523,28272478493464680907902544057644370155914411403712810926769861365451604478,2357257884979428295396431249919]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1455529540061713586724816956895247271554628657960953182400261558521814802789762614729087818294230982252897437152406768068975784634463918888997508009327644004815014240029877992387076264001901319732008636538109471512602172173337034866758737787780535787415686911881119110044181919459216821753051959143472848731915339881210187880014321930797243666345741325740853561175841066604180604890798606541082817869474579041694933530160077135287715926153098814769941280794510341135555667873468378946795375059581877577237205922442720537990630342471829919307815578738126419220868035300715284606589519727975193250765160937452083453817540252082544860351089833228846301684569172380722349110892000003132920305894396119725055107927843631442829829070670876349392015021975327096944452418267193213211637918853100240405078486167944421641022045940207748236034020556401719242882882717458219263031148929694106104176026731662857178395581845004779620955967118532229455912188420075060499606543581616137001728274740285827912799533236930333185827570411027257288144943217471842939123692401843410531433341918595505817020118542353973480610905687230402238721352073816518257274119789027374354404043241544452088733466752135562272862371018846939022717828253497488448347374253104270561787916160026729020438261641291921635917035974189896764753296890198476487755281121153517578803158788897555452806568345845400456564459281034218946141324999928113448067595132856972323216416942929431648349230169868940008432252893080788919954804073010113427698475498223630328913820686811006019298685837967379874606124232321092584638141336727689889227256189526464172775015078729260931746995048064577295927487008636693775634008490381217307216843337350516472994738445448189237581167407849213683364425091054810793433224377480738185731486347777494529268987371717956226152954692016835367102047138230149756903386416677469503659753446262419226864670340569913321362608988631454099062302369051081891233309032925118366151847721727186324001397283329542513584388116005189095730003717159027363083081124511818541561560708894530826218628481231503651608847099217667874724974958689367955848552868060145699415960512373748924795901855923232494605148385021704068754503204712957918961887494285746162945196489858913727658021159561967131704973238138731347217011369524665958672273605638315550307786822730539322372549600666386014104277812841135748055096351505680931992747200225808052561841044959577678667485870140032662116035562133905038762196856920374626761304893493828565473905453646015686113537783460102902043788513525949061081693929798688653475569345009555189312053119506384876707172672894918939927647436047035707235291490574693325406578556750584139791474095862053472977076495221417217565283596639420348827500131060292047005798246374351387836905376218552553209548243183978220192032127762833714052851878209634575935634523191587599074944)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [357111451480912423069341523153552004644340937757664689330285855445,1862084285050087471287615636182,34536232504480978453232,3733749273570877078898041570047,5397422868256819770357688302587926526751818496,500954136062493837708127184733071045346053,141255342299939995021243381694099061221518193363849771466671033925348203100740787363791626,138256263751080854946814046342690128653,2925353338722841945494045383546770023021106657666177553059526197003099,20771366446794585816978292242793315,5395033863871532897749426974561460188788024436688318940015,85080409535697858171204295729114792847,3195112441031886794154595335484109106357197090537434227233146341737371,32468539656637070853068,20771663601974991489778396503753685,2925353338320911269013756274380031278554047692654228357495488791069693,473911613387513664417383423]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 66451720824716087164864252932710256117890823426019761095884578213354510653784188744816962118487893399502671726312174746902974746594066017905659371405836235245929200190293198887658049052542098240665760219935591907593183545120326117251450569119557165655332741945180271857801979077966268480823275180599195177938576184795182343916630799136077472552437856293043059970931947293606655733110339328962584396025644990667480978134696205651026689530653575905111485382262584407941322186454936118217457583410556687472639714974536110761478011723649353098838315581128350399387346840981467482890482020585351037079667335624518611418572456174294112998788381316501389439185012362605556753125121454583277577723711953041866024560481046938936677196980861397004286601751654333016453529841186391098972831100852902102268010622064177449058640046994640332395144835750292656966371024136792029329134788863119431597022377685008146388700199292708366461551633412348009311414707405403888939594078896934023243685469661663520115104631983025505406434470907100918440495674193107292140203777223762256668052517668890720926327816038329096861294856670311321804385230558873236113597966342942050573641128425045315767546816626191186562732160158492720876422457747727750596045301665293098931928999327939451674293487676274190671105657636607137348763837102127627277828648681419624914046490099965129183903913797116549329422714595661067176464825796202364633256413280974478574998885047733467512887970235347490846275616962786464688196245816258603800960068991148388660912023668687589227574595360459931838721974402563664703016074898034832325119365252715475873268283561020214723882545271468840596872933188484933738138472805498401678107445137702134974704479549717636361675277556452872852051253284162806300975170796547766318588118563541466823472419130647133236825812283948486219661009840928217520495485091302458735747786752067036029861831206745823484439631823583083698061316195502029167969371740112129818913116328450329144093893554767106370751927391689844837473071909364848615641624901473446786878146503303006289899266468716859181956927560325738086987113227754715706174956510202906621154395735230672380574124599852543610826458366312752847710757797903973353158134061922101179650946919609948126642887646909281154841182089777555622166260848263128587264215844788603309721483095738436327309679002431192427768952350160879614363702683378332050362157631160954574460059472532178429435025683635882840666258961456281821961753861061392934646141815437789737983159511506208249785989411660689837875572993816427777560192745300334687100075846849975022263471271835380996251351380619228259208873409939774885690739373129256787351611425036918412873179739829947586438759706326296649966682333117988054068668572673715450849787421455697398366535052480277697301320025037804634937007591572)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [85080409535697858466352200908467618858,15254035992299359008612283017774123,1181542799902874100026554182211530835018803,144231542205185259799261282044122285127,37045277922313553986757,84415795379338193840325076679113229592,43591161643280256599821132237852358822659002527213004083316001,287123064924724095604334960205500663075,2416739460829880829690985596196,1198462580962195445604309550374,261155132878006552507335982,2416720112407803767952223388978,19797969265108021131307258585826614,1862084279737208899713297302839,2535528505666423584736448103736,20771534832029731627527569276618042,377171923634600446054583845275299557975563962954171712,309521021829408666232440131,170158709324407545182366215014141838662,2416697142818636353835506484551,20771534851374907582130056791606612,170160169955086836293912956040779613537,11419310148911515955226479741719239709822764388,14025979847640611555339155814341377994806665827486605305700417330781242879]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 43564416453295552605101872932890471004449480572719131389559644738577713071944298304166468079218847401880198061561207355145334293019190544679661219605500463873803166326576479293362865358133662447893421738585273351536117301358628466101341865735724583555652190215860147745314603130584436245361156119364086961663037375057296103391286906556560169148016560989888198062304481535372525148355085524983411677955459201547466098177752370113790928016469171092077790110538074600034870646171605226869697855386083322774618796741889583496299497773287732545165015754341739712269167298344067051990677204350744968330181257813598887979380751130894884051317042755966117932261515135496710054879147426019913687816071954028194605391958863050120573046504526318492255535419259121159888286305003765846672252662911233265756491264488053206528128875828624371807794386442651045854348447486149311405209710638863409630831920692632156944199160094566385783770908679321231079558384767089505754799234395619967374024441359288378765655969080430069473878307511189616583339220318519197929270844152605415004197359636138677737987958737507537110380086478402883122621204607293060044598061458590962274491136939537246938222547772811252324256657070507481405453445353180686626605959788452097293602426184587637052730674958834380711712821008277597169585210895115130354864490981228520179129508925211271908459234463441380014299395357052941626322270614152186016386081711166766702068134269422719214478007994054017496924565332160467857788509096932539596078290608522185887160139058628944329754662294384335444325480349252142673621793324441496681516251749565076695806071095750831489888813413847011161309470736927861111519409543552466418133790636866742941843008292839458556614794769205910547213148939417855914709882923716349744919512175050569231415503403742205278518646532620237221967579088072180328728085388016087152098144523647616955133301023565443822360802289861302942234841879435171867494755467947612152179220175634469171266339163143721341381117671131337062531802115039225055458309033200397923070630119000971831788274466989198854587022811428536423844232702063979148627015308877055798506141321816765857758544587872792196303380803138322658240780712397784576136857721653413237393500341980277754194246942125823878459962226728634844891933064680370866549964447424742637090988477366492792216274269927696018829370688059918118644930041851502799171842714430827912823360596380001277286535831815741507580428707231060281480838257862825218581134091057596753613385644912042132716834465019645994447333527350829109122509268585257434507902709567187703433099993226556410270751885936775726717684688996950903012688116282732643009146708365195792926351625919186155181363935591605195703343786397753356883439674199036305049788394939022690489825211116770600742968408872539943710248190420935564907440901859603211561338748)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1128483881385618805554069287883048730539691548084815377,143572607945603528713495913032230290966,696978715322243508581787191930305257686654,24307243050150918106402677541463893968865860568208692075447953,2535528504486444453575875577495,8043183178487154698203378529879442507651454237237683439309,24307243050152745652482597460534404517185304170966079993169695,261151591103100416586172198,309521022099644417903314728,148226772090841157209227410282023700268,17525824338742845138919611322615615,24307292113956026937774243790947547468719119106170616618829782,2139382853850480939254598354903,13114378734920777751248369888615579242422028423027843988329875555173784281605061363698,231601848657440854927295701297651602655742785909346491504530150637621461403647]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 12259051725313834607431937189464449958871015308181314122960300735496822692341615698608552528570992959733690939003012114306682144697151345829366967579054900328988187353677414184521073972810941347148796092271607567727217502238187207071667267476286049442673588905722756459455128538084966837513744364522611160937123209024344659566980382898730593049871862987363445907175363385108741351060616636442749392831472867649571823703552335673619608086763024507766970108140515902336691384913988078448316173512627565870296359823456437147412669076408091828604157686350029596901750030575909716272011557118611926129322677652959492713710063347242201378827352218919956161289248950848380788514275451647693318727851747722015737559196665997699473694920613940146253123347436888156040535739132508935812973945443681307634978800037296205119537945333478967639156678902547413931460250092791607963703604349143646148094968046590371475648849001930033808574914920237847075681958321642749186187910634152128494134132619970132670113223242991882857731232970865263205402259777408576187973286593342223863310109457369424291553943793746508593751303215391786330531156307853372786257906376674390486068288430747898410402143734278064990475890343461968148435705084190115947077772536961916840843844922709569709239222802404623712191531707878641678562420564589551333180074158737849638546294412027056243534960470659016654861899359703285773936197665472127484482053648440613126868349710101497257973158754002236886620547584738897843873062441398098972883866673274436680981197467607731337147977373498906430876898962452135257720877846802530184761499512921271193499363036752089776645488490975561794005702020935558939152012274006464062778394547914659755806036538503452631153523523266306796812815289773807863356648345263680083486155501222508896896140946141696809205124599884325832646148757233840974988540520569838137460815578430305953604124007220142192354666074629104977746210298933621365515228356823189976262906503961134173728172047742864262650439508564708983217525145834324874140854575672898451907651555596945974881999670596672733443414972682126091986096128254540461573612917568871273761386694566343092251553019059621944638061797064395101269834934697347290175951447066458824004966925735291432189086960767127685143582431132182746389822984496181181955744669164950446211513365933764779313973950203438105911266506070751495931906253518986035812292571180219777979318108991837668616101758760900244998779717424648102304695963659545086134473825277124544908568958085770991886752433055029717647360939553140709077277718103752058656820219953509750959645917986239870018334434591618811867914759499747330393633095586082686587746220857594255309060209490724571029762126359060054524047593224884004482923578036193139423413844099417872234264699155919621955684496971497843042526839352)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2967192755145375745410483098323229244246320854748425766961,309521022099644417903708212,2965949584870438572083140010705128198872901698308080564336855106078783,303476393019532904718551104,19285561661843401041413965921968271384303419815394852382853276,2060182498991701489093278451869,18883630985361284386167311911053314611768834580132281897339040,27720594786734227396492798040674456012252704326115048965770903449692686551,1749122745862997165359808819626945159099634440059848290521464701501393857354549476,170160981271161950318920987361067977067,15543159560587322847206877798621147191056761659252708270933160270255373717296472279404,3925366764892414055451831862556268916120111516,3496039392091609289092491397585,362029886241650690558479387469875541798072862466404643363753183735,33503214829785167579640,117381519736496772741585410886453430020534257274875085225957469539919388346907131532954111]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 31875544201694493398361196085716581824716442249454666371155112111977433657578669138519430788670450233965784222849616896292741428477395352292142983602181248975749840785960978130035701749845368629695726312269818712797223102658427418997749550739329881929119361970252485830618366784354517428208696257077749318374327317778638232509116831867382221667917171203136729804429131844432606824828422032628801419537614687432525977988359409674434745928643933996514683706770493127388912329732023698096632609973572426353068687055441784117237541899917280300498035697033725619167604890048866505836461881717340844663177333041519914355294645013206302550886131163407231499428288649367868313991496871727294134134392372742983823149514827105705521794465657232237514094881921850493892402677768402992267169960772066044049036035958936911675334148087373960354054077287082333980085043940646765158882830883513371145824193007332443639691847068560590048534431825037812918769733749789555925317680847943805160479411328517838012696842951843411206504537120845097864802707795515484032300797914403686980772472917060611749501086526308279621172105406134745005357827951323341319420749549452295719748964254968781148452876216926158527918670343634258442491733770700270727605552328521896123193962097249819142581463584082348836792002023419252209323981153348118329760373833447712694165678236326149231231016217183446569388186313000132199335032726540342445749346389987091298497161301958577081333610346240907066836903164345463363791562792085379581850390149072840315442349818557124849434500675845384765122648218568916455849448373434005759373291414293675506538356471287475245850908751038535387208839061898501881731878362431213882124055303632516987779737103626312148178050146242862701901898742955622590236143595698931326635271142997581787678106197434741015598999594254008973148597399336061211969894655200090645155143040581181713560054563667310203986119889070731486163668105036247318555565926473370308399904786539907362112944987266886980515374337201700300759887979886469336888548572048314836446973774879956316438793627800268238169221847363702975025128783420381808592446654367866184550724647574578927417043357796691031826695202792096487259799603326018208268282179528221966313795750054250681850066266936420056674739639475307003000504703449774688621609759092561834430731917621063195763575164298462324351381090878078392169161959249995575670119557786856871256335058199382177868844292228022027402977893348140210717150773137868423482692517266950479857516841843519875398732963486239714299774126502808670043570113884525129023317456840231327061784102690706711245646292446314280552522833912193098390270972561331804274941641238742145625575594415149897223044810162739030816428826552431110386090591578427730987287088839986626634968864568404646854534476618470497)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2305130735517734910420813874320154036983890001338359237339,170150920126377239898779555778614938413,22499437750359554046417970187580086041028382200203050135735230,1328619892881912108783016750123855933524930,44193101347855922766234463086808393915874930179329608250444749,43590548645063910244277788899041498698985555031564130642447310,4477437929576304520159267642843669705129830559322780179412487835878356917433774468268182103750388614403607532,127329684544559578424468336304445423473666228936240529154584034078643011504129756030094335]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 245233069718660959591702001162220661487571517628159273074060589365667784806583201310136050256687636691186782105899372075405783973097638972725181221605427392068732085048303396067663666722357135348088141709760562889709468796888662532569992393544432224101212761017422516764308111049056675982668210637138119966429826936118969063433114038576309839590190883859877761830750488205835182293197186328240497422845668883066539603865343938969586956308931999285842568648878768293325610178996195369737766583166075857721318589669863208677170802572952425509619672959571677153399601474596386679516478503809087282864306066010944261728134936221580980764153065984409870146827298284137559634052989735580697928095516040401834359011119060660809245185021041418998835970281858363920490758671691469375857492950252959870502343879207905037084299498876711809956077629099279539734240582734568145865324136398488026614939222424157090867119695753386167509456190097046705413723690040719338458390493776351323896183405644537593407304004602399567820346885421476585187708263360079360865192476525917629907358919927349756957777674439716631372210540411902795574042487792154146755722509199618666955147498789864105169681254938387832171103206016198577774385665660724654466425921234357575279956333139221292335192691168064697153617497682564789511061372755045099654371804490201803245340395117462974183552753246720910171008041734512812914716463436844331090956003401087002611109350388622818194961534515314138932917502095530528066206751147755712847373408379960215103649273283637739443256838876633534180455439243896790513592556365882615173955240886500850994971824445190561469407288516667503178211019983420159002779509234136754350828418992136466809242498251464583031518645936169958826722239851424628536165615376407602820585283990683344408510437105881868789784206686742977026139806248521733548743913508114583809047240924285690401676681366879298846201621178364028369177529119227498264444732517776847737213841877609452330441969922544868908171453022662606263142491269336320371030764210457090445157712024466244359766512939635827229080515402076571569028174577505790647848592057358199590164487146480637689377729990741959321595182324168895983827969113921679037781751150307597748381807768552707110176574468185292835779529894064519889118065226911040562195759451493231701239785675112816406356226423947693657711546339433424255165914253797474538678268280399883113512410861633997639170040320928136769271890788136801569226303866262728061835581504776854072842254182645980744245752972506364923866327571165503305428580129982378229297697027125375254500256477407905099143588476391224962966412649675957113805259047512547336614739130562599230190987063246486231973183029612579221439086278453295472369096810997593656723200296259917102843954033521731244972881149109254340186095812184)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [34536322565478410046510,284130480582260752565324972,281388029014915628723253760230664760441914200971955382,1181543464516871992484638226082042718506184,23964494578791500622639174045156213085648163339647897257039217195636378866,23964494557399941377463495497141591934331123815002419350702232143839513870,213351479155282400882130539420792573209,309521022117447692461952291,51426333306900695209659732433517311497044498480783402015411492,14136084230335136352158460115248591228211376672722292853945752164176645431,14005837207231804174316332556654744151339650362,23965020310916349987706947884327912631879790925257373171667682190977813967,2925419164530080064545565150869529076170984375815446130477718418804223]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 25451245498619609344320516659667810836053383416790855623653143074559094011894395989126238939432673267816545648299361304463456368988300073045382703828112348665042385741909512016246932253094882351422989284577694887013820879021521400042892340619109469617935213995427220729018192233512374094145485525183476807077502621750634990101115804395190025439413092926998457590063871628161399051420626449945875811369079597035596986443708449650475649762650459934462869581382070996523716042284029498274768647932299692610936823362450060121165092958746710816692421909890970435468576969437421693580139204419732709018977356047369051589976024302788226733503263051672675712368869570949018333399402784053380303281200008263259493661099319548516784374824235455684928481511131157658610618547009445754642777566283182308549353354309495652369588059059268883617019470106126581075622451322769568057244375962948173703761335185545506217751803278850102561061807799336419692014836609044271350499835609219968958106894527156206008125052043840678361258504730171928877419878095110264007924086284942105715177579108600868962522779208147666954200508534956822002617660398083067934034071058526948002236496972721721163774430876481265352906184389594180699595155681498499461417439310611604035841464988574141184749315683920041855130905176970129660942584344174657223986527823277868715570689839142711140683047062932160118378213853049876165618813214601468652978603197291174132169297996774304523739053855118238642339196289559962472104973610921340149401258901945380475153319733684389612195092996534732563056782118537961801842440305498843179227908819311219168743642994633516797592329142864518227391750269870036812869018068081368808382032161006633792694356567776217731044458032690005611442808773164800740936330121553547098550419394951473317280115108216956793163571548737807166862582383125412899869017806362986508761033081147790450480417158651815647660831506655961658569821068362745468708773666184753988549798764444005503487959256144219504401880670240617200913169193422945803641262151356811951924946969847843617215323607818748648185963161926775873283941230575280189280211936032080241394178534383777913192406411293601845565520037870301902092319830008702076923900318316629025300029208121261011635761490178196456121088053121010412772319043807342827971244476446489069879574405236034345501167341740976303558166323158061100537227715067818735831493485523270123416090284081367406777865399784139615536985867432240256041084174652532549721431730101673283145375813474656539387228583619526626164051316270307193070478548206565898537855976659861024708231160447166073682355262849086593386493755946867098519557859352201429594798393637760196081331816206038235531040347184247781871826642357694306301642576494180563943036857552967241883008491809936498441175076903997384974700950011850549)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28272842538330811016161998675815843405922515404505610955608031439769194021,696978713618273499355357021874203723976257,85080896432359708217188662077546974859,6277814192599699987127914411590542843603758337094482677390,696982703006042657753380574843540115312271,14317775380219136732754224898269296107404807841,1523396619519751336590044229977158956205610716454031243442089686617769,3496097423040248511840325226156,3496053900972332122110742384303,43590646724778525661153823498747174622566306561335977570357026,31878207810898504994609,16771488995222497312867021495400051543255076662,265995560090341356329389999,2535562346734827658153605877691,20771326739613053003722085771300798,170158708690548393374468855187337170913,20089079747776177464465692964047933940891336177958812603535354,261149819783372163344781307,1600822933191933986485253343405917258400231856538949419516289267525448040536231935]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 37366957252710187640124972139452924861392843930440634159243861571107002799273116205948419563610064423170482254682682248190027878596800244811450711325476907185328086620607893310126261873127583815302165608942724919780107273221063485110083728257338468795543790424934236154368284322819391796300125344593492247340301652267872730955102368783974577101744840637117912713497643627527055438982471097097984870647507517396249244349015557896062978176839176638427489971361594998772934501968415654269582358909431550389134843529595931979547342878485623000319669090385918778201259313462282138818105894154871344317533509548358794889866336170240216774253021332075958708917842221838760954793795918126607716981158578545642405656884222990091579227271940084509192147111938237432049385427175997902802596531584821769202662595502691074152731942267566841815495340569489127504276171663947559796915713974679641502973067119718116755564048433550622234719176348372533723369132995266119112067325702587441784913084713985283047431353791436110753258058372713052768748720184775170824627996872438792199950728645077913014924798130295848184539175901134872957099464082189639176480988208979987136332540121927697671652038253374983552915127221842821328825386657366694011204896715773071684400557132797618510570645409695304532263640666729703884437922570317863400708489140710469787528341064586450838888550300134582986648931016042675055183160536325715210590614348941410213286348626552910321612571207975097637915477872124143263485330320930057712164558873763293720881771239831608640541328365150978571201864073389225670077668767906095510789779237452832809553455745393320578292343967160792816559977789202480305472393759723548290605622123615087451745012821989669065865497591992853309953371843189846939431506828123791622429874979550548364968019170219323128764408625716844848421903698930864809086441253517383931730997746418355180487140598836283409179789750830909451755486431904877031625881090264831259280473666635143394700168899553068084332905599769509439378020287403476417895402952547283370570652387210747863924282089823473582402584671829388745437385688313056763103115556086562369109487367843503258266668872603968410380338164739024036425987630109002924478114846631265715794131225193628706016991673723696108229462652914372973626213167456307368899996112904261425027789963528418769838266512637098576291667328286844844590395665769598900070140199723462846982535398019171804684601165310071126796748817203202753492880694782123002760101108071399843360239551666852423611562961497648785179176427875376315291942497671793536909646143759019464710696018010062141171432307384976169026568725921395962063851035101392669270702995455278155830383749602133057122202986542640922779432789674418420071305304803277005912108883514721173464506145305677612102579955438552514197831367023427715634881488768723438738355725729361338968447066)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1339494962966751908276563427338598570971155,21371433004139414928435303583086809361163738653226593602423415552053900157697215058154,2452274253414437078101743993139029151550354977721912807740,199128550873616290654708431633654161346231771110835583986379674027,1631261089158595344495649175395198626950258435083032774625307283051007]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 89822541071929377498681343109759972167083848939007762548643102421222943344210559303694329439781613400859812669109240508173655576967108738518564124288669007729430725674905273987931573616475662930643817437338011214594445775140759053286178917041269126010706710295098064858013354278433981593112628670020920979376845678674018731103500280986149867676624638066991399101675300417711981772414310193296768139446347856191779037144319327090708502199526691318314909955798478628460228811399100318776618101894888934426664154878790868995699246276502782057556098292575934931069179386655144113724399295605593522454719484780984739855145345786580285759778562329047419758341576439159605500362961353135164523392311283263339939203772061808855273828862904613896908742483631775027665479706940946057608977411422969095276530139533931627157897632036969339410848425830238475224630972776986717692691820552984928323131848465849271712701828152135036219742869112209875852059365670419968189477954713341536056393105373487650174686834589957924033125773990786582446449952585835255746996638347251952675552674177571115357908518934925580259625934805179111723013320084436399301519959318241117322248954008834643121742817962488767834470116899876982874525659574971186664201045089777324923559371741080502691968285086148033761265053082898617670686559143619432778957891813513324612215125176329962979644110667300112698528839807333640057008614237943246834091940372760935658847809796934047350896944253118471284657318499545955156296758751843907515451736399485315498917734353584769165712818641391443233581102978737955308465877803695635504289404913798746037578035434965479023089698345794035133759290919179592801165885533764937773268204253143817902173727123537629514593565822419817733075404212890103108968429304842606998051906724603340416863522011865248336815564572172506785205505556286561347466739585226768651894189695004435641272651462049152785641123892719286404610347186489980384575891857819268835725646093647537706957483104745369933874128910957524115798608219439781108160595075187856555030807011124874858928276209745810864615046394513745598982988316606896603833619182966588407312563801545722717375308737240281499817414274386370052012632217854375384670936053353558672423931758234960996458839318644434732109460261475489736422850239071581215843455522837553910778231177665187137748749731936677722256523920589577607309663083295210762034759621920657121154036379482193629800873030447922319541224771126993518418793323976985372219139419574818380953396252248102468676647616895912698695821507847935439669702959277940682241277547571104503631768650190886317511044710477557848063161726569983816409856291193347481089678766502452320021080088789865947383314538058765048290044878567281009943093970815672183068217206533813815175760207321617892038097512506700534955224130356)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [2967192755145375734510148594261533037246251322775603139096,170160981231625243708859417549986222628,236630168396481928782963299904695980763,2354194538799020191166809783401409363798755673902162268936,76332622374771798880864644469009222772629640055309255030493966,207358685375926905295269199066465616645377643296761808101140747056,1247993484112187643648761877300,7847143508358608885126720865007700862782692890804692505400,281388029014904739022898292307375996002572854249018169,2305130733690099556741368361761839174285152201708039983932,2771033325914541960642938955405356884741260063400519684925,4340533249336021755951482053996431854725311794934221787966,4340551208268141278086540940875656272411057327033309877055,4634547903607462823304365231770234538270280890207220945731,4340362639480886295668422628643799886710729239992884941636,4634637701191376000743343031615108085337018215650312737608,4340308759761212162499561710022412681516185268893463499593,4634547903607462823304365718548065025910371064941251810122,386162716688900863547842437082519690036112117305856843,2972677039846904652,14168612792238378767184,5395012901552344360471805859858942148385096780108427055953,28927161102461859156818,401550519748562110497500999943846815760158384452239259534943736659,32469494366986883978068,31879504871771583697749,14759124775379198202713,14758908595999746708319,37966976568088406052300308819284563625414406305128641907020640,291289261668002377251474136740825990349603909163020837831798051681,36012007788691680154466,292930747850319059481035551344637872447578905313089564218312774499,37783183533699854127972,17710892081741086610277,2416695927988831702742238712678,454574852319145377717310311,178940503388830470720082792,2561484574323200956466932179166990575158933471349605821795432656950125,3451235228192005741592443930647359173056331598888945560989187820376945,265981981647278481251652471,297431761831604795537118073,309521317301383885305697146,253896560373899528607060859,215211523379097668630270846,2480604727492164263278373023891515820637379361797976613470519209120639,222465965307826231103476608,4313802114027744487412045991603575796422429413755590342289284829172609,4313802114027818071145808766421630657379942783362700008553867559195522,2535603467923406563660082729859,1257898213499540007081870250884,3763488853161210035821708497797,2535598632217677814875058525062,2535598628087192530390775518087,3644646609242095470455102657416,1267801729533547841065360970633,3525783811222792113375952393098,28884102429907475285752259675837324,25070326067007295435862680506356621,23123214749892437849155330336510862,28559227342262408222015726809797519,318447792873869867814945444755658934123589961357760653474789929911366881268624,35049202246809978369700637818114961,113090691810923703699798465635614214344665608587740639977435202599244789863314,26043852017422370636793523790074771,10385831803402543199727897004528532,10385792185695836846416494389253013,80427462354880965071798862055761138582,249905249039367588420074943899864191895,80427462394501091991190860925938226072,249922448552422044208484159472370602905,2047282288028295515052686263865405689582490,15879306736797751089067906475286580788673008539,11419310151569972006240404144317350303599645596,8385886066379031834405316965822379625117537181,421281308524912314245851878196385376845048415939011747551713055678,295005646213179890418635721,3763488851832684163550657041355,111947928524,873017064444877,3891376191272145870,33950195415799969010556170490289019609995354631687553423659984,32765308862096431928274,287996243194189766246374175521850981467553107600528616488437961685,309499768820074642527802327,303472260372298475667936217,285339111073832814094210011,2535567181847251802775951823837,1822363807399419794434277528543,222464193483615634893591521,1198462580962231474401328518115,22798696191397717548096695399404517,115805894374732738091255294194653915179091851672472091017998119017068003218407,9168718846787098684572162750731241,252565327623699668998584000356195161067,9817855000187427831535869195473901,10385792185696870026214208710005743,10385792160306032874743317551567857,61151384498883296907039192653349934067,2069039090078490595482028491952398464209908,696981374102783336584288512222968354362357,1203382021391119100291639982768276772770811,2535598632218290407786259174396,61151628056168058066370415832175629311]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 200539842111011008541336823873614863410944481362405169945908613193392613855068314962084320180015341696591543112603794335656730582704920922058740776998677804989070164608957410775437764459336249161663654892571847286372606104146780459656717841122085931315616130551208508061216233659195350215630810722290156633388907325941562387092122038824153048790285723260618118688555643966555959807004191972523619670946761569592207248772764310175206670853628170032072713572160103104000818742029091116764630291129894517327205187099931499252019601786662172273736065861691113796145066376954553778214899500880354938882091321643095135318894200516458182301419447256505599890224691126850279633093516065650128150005941527183967843356637482221514505857301013368067526556275601422865645757323208890838999312705876864325648990833412167073999244929810173390753824548469943749489909263406879891570952926344979858725771676896103447424389060536580824004769345401280958972353939691845074395286644105184634651822008596386889981559231391189717076075185803688712123142291258446834298052822106792383107679468309774260922515861612902250388212886319190242790531111464348082717500723940093678538444598855741157147617422036611918588742787440405861887996573114362379588923102679391924164917061846833262445013510249513973845748064597952257649504799242132884452433988075395121602856000100642443024617317647722332792741625671596963267150648736322243841405398369608819651604116353386869403558181610280680225741110708867222320549918662253778249390777249871147156009589001029904738224307103563040499248956262624660456282122525154230446069912488635792659195753436571169490009854194752020545467457612925814550141610623644083173656718525525625941290360732818380474253195425056128439558066155473018564938665529368506582273662513244189213959414344503186121624528624082934622504595783366064276754702423302218545511195033761199800044231317992825014181552122216858536264422825405408350212372764569023275938594357909945621100856030198255266512417705056523222391010891915055473273738118260144155934566429828995352718919926714341280539842309601279529834946304571472977420157967075683740468569338396597447641979312370405712278359872993210906766696371171328140350983426842965253064727322998813241702578600162512446279934550215803119419431441497467136959062274424511846700294898420576426907304473580400093348202016549719858599238131854067642289911727499874624058848490482146587051586389542125230840120721472603487593056105581498915567575352462301282499854475017271006133213019461507221914592058987842645918672512256272572470593841507620725456144324001850959104862027450134989596528952243410834871684961667051587046997674326343956436977863300189947337235385719541676755658539091713106468227485599883882269632408519226095909737933569880710747335973445403959833263967842803493475800968381691274016569390222872345523555466403124278884810512841521081429007758872895302097798349699178624380942277158232570452798846777711370881674614789777646487998544741376082512170120706476404076679745039457716776377605622424982870885219669321561397761065895821993701120214246664142525136561577145815347045377859421799379186661217104259962103620075260423398123457322554355285313197)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295005056259649692946289714,2436544082131896858645331498080,10973219020360998240373470658198802275475706978,28558900509164714133658722028541115,1339513579948089040129841248959328083924161,2416686261895964027211686237437,281388029014904728388749698534457760372382228149327113,309521317301386068491064586,3289320851876886726322297325383616480680663729670364618116076304225547,189991804440302358024688162500527100355617477929356049446423007570854957158382471953405201,265991426019929860462761235,2535528504484715058118114891028,130084529629554368532616076479283733368514079249688,162183341349698050092445177477407364379,295005647204031172940551474,2535528504485291532071268734393,2535528504485832034396907984351,1631261089158595344497476810727100000655249194692823011712171990210020,170161143659307871615044882826491811301,2547899275841717097516155323685767443558912105059202476069694738683374,20771604154251276929176833787713010,23854969806977946974874104681144760373357453293150312844347558746124342783]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 60497399431557332128351748530522793577415838405703437504592954471584455071513769707504101594615559904130822960604753160107313721208151358051556787541037775940082364743380684978372395883990154303611848846336555059358641361686852393037562301532273046518096313684644465951496430456129072562968893651808290274109974115176440322158737499598120842197354668224898469732500587342633166600829689575196991200128230168646310261103268904738875320772655602036037685422524390829288994930374737621194498634852740919979327901225123399336172515660957023475169438819477564135535911951905840461144145488693033803201967012960725920483683583350175606592499509544443725107281274208153625256456353049351197573202543962409930610552831244494840261075565570027856444773469474857943665308994087316592133190824438279040749311332723694177049912876430729554107108961480057847147609106012654340573810524364777703541252872577463151080125374314554195427739512991616181035548596838792379250630484225988384801482645838568632060239307343861535835239575535026372464476266827866315922821249076645252093569793526712886403927005909924625004083390154149635373343756540649091323526292056268803407835293453642803462194615532123489750207206093746019505270497636185432241601660229048270101914147365910660312607926558250433490287461094390251842179193419462882285634632296477817976473106428082774658006785912845263927258118432247101815636237056286235098166285281359227529518960824802456548913272453663095767396254376623812803109859108884779255473940401152020815913006727428440652448480880502070080140360384311957529754272322215659763889830194842636952149632390866150148463961249643435621896097673690479068891256614564413450100632557027289232994715846771913557671537983603561313032087048764095090234086585449535225059022373211320805459792388660939861010551250618513979001280492878270374786780567627212136493451158926972050181558222495360038301510913215794425699497419143529001650540021392279307737020602271193952448931913083568242636105088296034762437172705510042381647518268882635035837957299887893986822145050628853499117807193640456839892243927010082351229130913108395127152119342640341259275151967330317474574410444174222359140695233558463028001737327481552089996982184869014956299575588937668578055713767284631501546595664325425701599233356741903025615316479848692366928165587149340998104056091828839288800410360169457879812087453830768953982724266021465791891362091005863011894249949952947335692645163200478750166184457583066815920477099016343862465929642973205426599947491396120257062687920007920300664457570630390721752608642864481554878184277531515429900768066617389301472349235850062704536947126070680576692705323615938698761696109637078430836574590426517745578671952024001421235710641215865734464173472563092011313168503701497268696604212543606182761317860165746796271337307630433954953300184)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [236615970838519643366243419429390407173,1897333012185514001316630840936320469122701565652192311022480727203260588544382501,114901268664078004458146734918717808199086684321843569361833831149809845818959,282920816586862700989273680,2139407028233919880201621886595,294999743326995349807453829,2476167837747515523350016710304,22499486814164663100878656190106368693878780970698070252738222,3289357052173237388062159098015350362521200810390849687863324848576198,151133585647605209122002674,3451080531076321542960804278134753219687720232749000099852347620087542,33832327020620519832999479015528185,170156599924071607507735866280990693118,25111153454943983966182084326999708402128367232810387612260189,6277832110603618429619912701552257204857858284019618994055,2416744296533159259623604246423,33945450215193973839772,51424763929684949728181713589086246018429441256003620290320360,220749432556891847007721539068991637646510465793314459252993311189209273128959]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 71366228590862187697646539210991237720762931584057362311564975834833102787252325568144760055843821272847230022388434485473692679812174296961781470288443566190701837014224601602418203519210277321567015246287125803879357937192504764766930572154638508158197199657826124850446094865442296375764921451242820571248367031183176222240737677190212057873314970585376810934360915284299721862048773904908420902571292861622166111320427725536650025605077777781882554967600010443547854222417480485843874336951317355260270072490519946179681146297592704874090267737474034741104183412167399238790065283923887426903511151607137285649205548199234234601811604420074139063073645562476535809099180354530863904298025213219057816506331092509990465200017859902174357306319319781732660304339522792279951111471641397704901585575904567981219824474495588130022085665728473107183108298371484676019884418900292501054951558224502706763608083999014786477132816943992598087863480497771117558937421300432649351799469702491679149806449569773474758028563045856037780417519253927705030228530626495231103972674981276975671157560972905292803676154350741640663166542927740565959795290665845259252802469395425011701707603346948032777860628881845312819964934484656859828372788023781606308793146071509952368838565763248009747501856421122503418314740971265937389759249553933560722016161832021334343272710428944682146184783782619057084454873043600676868123178189026634783120097716690032861507188612480761582815114388437068310809323261332118657872654907531003128926870150163132065131668074103922248812165920176121590666459376848914198680425831772642749552915775592345085222656711986351181423154495324376607511087428181254245903090689922762242413666552640560330512833685524668339447497656083370722505590830885997533762958965985406172322883768428292400761661011080672633065760116738266811245875132697721595352497959977977769673550183364303464028153705299512723216706710774246397632279401063733325595534692984399556935765953719053849588368863348510842576536644067902390798625912849420181292384104003564105562427770507438919320232365122934135874595859963817284110753667988267317578935332487950340806536911577431618675731556685511910135758534088547379619699863723355816361143314934868895773045060919723236790184027230124732774875896760130483622937522059722061068600028395432952723241147702262875469969676407458993802355118919988228641320604720207505022370621951094298023732382029970894230376254179641106326402040920160517331558013284352817506606665891623845792688353706549449192329481083050734497347447321110155561993929543016535781250450246034820939548427018569587840775057169260441061521558325829177206623788968827985118170725725692828427835638994594829755146072360904217906328046313369839059839402056714570616137436526520650924655422796089949537611982368011305009243169334102958983562392890981243916893878720495132549893672)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2746513397260910838926634169042737718945454954249560676382,3451182553563637608266090093961234698192583158721570568738076646070305,3289422877980573613772539181741311918301307598114207402468839523276858,11419005193429330775487575423017519626891221115,421268050305199136818571644843647100519641263076704268473524705456,250569619281835963202543885219523254509,295010370146974807775402222,3451228637936110194240990207460431899348977606911790316372400156072177,49618552503081048469683261435511211451983309156326520458991881,51424322547023206552253207768466895941156227291316565231950216,19285561661843401041413965921643643890712167415660708525922807,197479430509530086342982469218793032782901658103928020094725282297,273241439523078646429669884,2654280067161604426718857288190,4248721444857843329249409915391]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 9662259253905444670904598104790619618788987474766117398466655076000751643241044817326842244468523087307440910399655671393685315894506755489616125857457531968781551138219143096419530661559159705760747876944725133012714413433700762959814712996469410344050651515347080256589610573954958663826578324783530163659347388385323646156113932548083448011151290821430805316299919317462212279296016806801282597722899963755371418278412006005686765077863101578778553947140513192059276133516717067297518469385935805383120965285611295322930263435116432452527865601121045499474404228484454942075341855685335462519306940556435365841973402174386334418059650960011026721850720429940422396277215038937031692742742847871146787154508845830743240453436623925720148266674518398388920436214487294668800714304419181509335671170001415034889002689727378303625271114201372588890068689572644570910525656106047641118911940554712018226878653941785502300859213433021425423853535240415726415569136447701198444368806615972720505579119687308888016673590167438368783323832959268692845395301428623493888210295534448354392293662628721423990424728503493398089929912843533691760948170834203669021077213890801477075445782198671357337810788593480413650343436905224957029879599478483823885688563037290346344934440694089451040996971063857611133292144457524043945865821805291679144778256155132881306717761764264049948023394263426641456363818200251105938933363917905350059633745014347542457889273105774369713254217316939262752441382746446744495330811721093421233610981850266416444153928907079497524521295049887467212730219124010833120376600812260947010037717543820803184580313329953322385721947548535867603023814089780175434777669581001376813904810500193123925562629926933619386895265450597025801235151815194816424725667643611900880843050709076451135752941511711563020805234910533236209577382769947525309365661104017288530381701394963664708714225067773819963090357480390633637055871747575579640178591934085743181476852472514036378271415426199049446694225001224318042868039255133662896492081908057639477021845458417355908359158211974496095811607200842514136784692406935256282052169551062209122434348360007288701655525080299335814956904913235523753082173668374495783474446962731481480838487641920102258771947868225735540288409524260473212266222858759242577137321766955835642271413578550171443445717250482427985571089301950477883634737581917958967942450115448841156108763066306919294081008074711272984622524097841675887275400058191824014925933279046731358191538211639713379747645570178487766183476551389187744704366979477153721234815704216273038150099736437444473713993163849559866611373759432493727710192995152412929724369728092556572049772389808092594391926538846583170493107578506370777555891262737380503283700865377909707354130884563252091139654723918940768)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2305130735517734910420813549692660445731490267194502306437,1941288267277288304177781955268,2305130735517734899525131668243705035538983794076517817209,205712376957264711296532011183212803299463699463536186630768581583,696975387951878086046796524675807601908690,896403258995648494833379813645596469831370737609466141569356641267996805900090969901553048575]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 968686944798472026649298460542258885873361279771577212767023682707493849538970046797718244299101508783629329478673383413926321220012383049930889140054610488871657976782247931432284953433607418841374169403823065978833128168511743147589669634134572224405494818872573798931571090523770638608704510216260744666095014584743500769689537189403570833167674177235309768708931813610577740685416076608630385997272886002689717337836913457654147397334462726486085490883778831726571373142383218596124140524886136143956965250285038603373804380204734171904390307597369335499875873297956085033952843412815176961186558011373489699398804076403901889494756710312914248295432879650811943935615658695028885964878269788690015439059959189835971905865598610344529739540346607116613378305821280993631055204545844685657925759070298639544407328833745009967331158590977145898000024571702814190242900372985923425192477305785878514056265108879943887958250037330783291693435227501786157598875815574365959166002011518298988250882687011362103721384563350620312869857578772675683312758511481910405366975606561627720224751936957635775539002054736187390133963813583029919282226163870415630309670889337425479069156532062856550855552787847223994909294327898831730829681313751551968283244694769560753593342408947130631104182154846533595868154335056582675619232229574939361318773232129862766289103223532336979626420883536895038367934517208976307792666584250138996982449519514020998394814961067203625050906038829764065717452387514714300537997612730294431676328797485495711756125321239608837337662702721675437646717883811339080612214484293798429533666233065492861380986867988037971307434901748221338285691402685408032094058272891076332598913677450146736845850295707690438441114223310031089091941218746911909063035284007078082350631906667925846881257246884896427230136981362784999682320476719281194593923980102191066923322505543806103425591659886380325401032055324160206941255475161209939273014824308694834377097942831991247728257071437802672748623707896181484420681142519451387416646570555625854559208344475546937131239024041765425557365088310642144893287521694807905691580452208185010251991808408933076692218041390870756162519227324674178962258137107932358047422503157410617085356714546510079335431574606227811811658284052907980846467941008205631900137016001972331794980386584110054936131015739058118867090449620700598743485599745673613131392478417559786255343176242478173187503082912932455811895057261545704969520920731495328118949086993158663564816079528957807831738100153338475507724400860769220514107868424362476096545589172556922004521549412406390147879915043447552557597194489492892597339772585580383537042972064801648594399866050108884360568674403126407740421590527324807733881408603583476241175765969386239108347624537007702916554630180942045985614614630653)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [525619979148348,12668108303944599452461950083371580066676497525,281388029238004748476296389383661900674447296545578154,309380168355714548712162822721971967028672636377291156814534171820,2372738611544852553321095276058435205333675559228162254933544029805743,10304702164987346168193954175966384,288967807390610255246843109,1712162325740973827867542846362381238942989701743991011149258837613840,21614711260907259153976757555735105825052651723572241690554788452711967888411182914857,2060145016977928413664420322602,212782898895321977332227374,3763491271455138766296455208252,10571250204810975675878742802990241647868665154,1608236341111767146703310694571278119768418642445564911050779094398280696544255314,1363683448642555341968728774232929258382312434831732039799444676973568166744710484,1725591281402550381959050038274561875086037667864553251690569997114748,309521906732505307332435326,1698674119460999822179107446318259891517493867336206746260083994418567,28640030157249989430477396732697995,19797493857451737310724619433336204,25842888444302404301767296443721278778107969999275312662753335731042803091,1725643939155494389210027391209485830309193022166467414744196261764554,12749971202420740326903285866283585231205168169712461131836631249120972059282192233947826890104285,28271170787948883221155540393909235116024936555413979985440199915832761831,1393371454330131324143277607045536247325786404992896207025446021740784096397909488,42090580715022307645441688746458136814714762278777960444931956205629536924720663719914022142071976031782149709311]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1294664939641977578725138775261290107859546728952227939583907005031801503229842857407358559348980444527952980565925389404554824513804512436848906208249574757003992794358508840366979392319412258176167382662853887753526063909789621468425945915041122304846003770747798646600179480104630293004016485850645652602598774560980648483014123998838097426439568318816745446378097153508978544986774726973566023810998506832113527422548704151150964371815552758727430837824833644358474167320335604438614544797513914650393774461357838916228588705513573047655803794485890527145090236243946704692232253119975397863502137780246801766038778678093210439054451408454142357785948309915508109590427341851660346253974515315859492033933177789523420139864385785772792761344206818747239357512541159573683942991329745214789924521440911156013478336158315566020552771070316854108418055612881977110901776406694141695793842197879404558944169027341384096228345915621422279503400286277619419461205070441866775756324727947465642488342781131531679297547406753110467530518477254578606023740110377435818508041439921543977881060736120604698147565079293503540210810971712156231746458385368954371294637633676132067215989850103698953483036190481958187120521598512234620529002925017266350939296012756860645567478734176013731371387459272101304759701944106171126658208175065008229112325060325744994958494251659254248864034111217356733334149838481741017640607411043569491416350029681132190287001105830389269036242982067784584378279785616315996776255574810507474798665906666000040555756532083316331264841869396217980772756087821163083528194817771777643160628422461712495931732250004587446319174684532323916437092813643110638344789122566030999521906845499473499860581662476218859669209096163183840989384018700979286793039323717242833475620917820779149733505975832559908881428317771594983727658280288759104913274611476633039109299341849654633102010550996273012339460897699014725612383252450776555238921233106193131611799898505402675777136068225454467963800838125530176489991798245825940410461682750911946150141149630802928261247015153315015633526377343696686320836274534863914483522208716801790962659481013813834580364115803500746600428972451379176268366923188554680993115230404806225281967761771720753055869149391383920226023977020275997431482711180383715916345826953093987935987281905735606514862409943199986457277091824322451103317410337876782930210463629035552850318059308632407021937374187712240960442744828183789768279327286418707259914333705167916155297436247892437304795591344336498684901298604584745194018446469934008372521999887415772516962658082769452886586736818312122481954492549716929961061787210768997074282940484345969252598762411165004070399101664422333658436203021392906981745574577610717261481692174553854582467624899249447674110600569794082357973849187283411923242660346142720300942158777896)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [149924512236096168924962417,210643466968084763422735578594581897425744595602043113291903032978,23123214749892438353622262155468443,210649694049186653808990993382679450195648887961273740412324044462,309521022099574049157308164,210643868898776214969242153770094713481214744975421277788296077134,210648890580164524313853222401633279614347626859776849015906393942,421274879988067624326180376985804942769415024588494631468259237836,761583485913959204673591914982179198044528280101291584362841885568465172395132952579285932690605091217407]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 41757001044387353810377150409538433078447119990964367122070547525035546070961983912549120686039208667108154650558128378976180462812448469395751323880895085525253486768598827081618560095695395138293657959416932920005493796886802018301994733121406943138546454510045201809657094714080223388494387731875285643499812436123371948814056340340913286544086451695760983638116306850864884936959741609997762149894985342651265384695638657946731527538862868370878421220727120419096116871320040773335792394765875902203098470730625830715575099487278989803007966386433225849354286472286113215348138368789525667740463441164551215184032821202332401368075807273526502842745721344654515094044868946996631617257201013317289965588570513747846563594567770465704369659996491313469318013816867228779987954249037995549123211351842753755077193121393467365783404334728226352972510388074271565360188042226852002824204094851044154941174655381791293227995346671349304959530262690484682990099196265246695458592913665018790080175509102917317960013982095030106349745217929505488914422166345688967544657759528059054769921534236021822981904209611935274357316410102499603867602197041754149758205422220762459280202151735393611100039160928252141356997694708592265548987765014283271306998189177718187116688047395343492439666483235934239377889963093969510526837093761482580955839839397117833996996510251806482163401270791863127478572138789680415416701442786475174222281717898531874783312163353516776881721794633991063591888927215577437608156840143981782718550829804880342205725929794762257668744029920855215265925684424107864515822614658646596220302855511284931548643958545099509798610142014020754598822356135129685905521608618211823232578714043682680110910589296656653698220698813322247975607616206021387533185597636430882510345637779680998624802027555008373754403065152169201767110897232917489154913378870297442317460775958048876504771059909226122406360462223445467650991557578196876241208938103775340867072188391731728203353520322647668605451772809364449016451204402297472742483868127096206738071767937841189326744167782348968173615035592573499597047761853300678999481686428775505574411476656183524949858521060052495628203091823361232486013449428644651668521702063988938468691429663969297378384370246102108856763783347963604677975802014454105123632219610342331422254294039141803358979103207944072836813453616254558859389027980074892798161620469738435728360044132469997098414612159890258152517669352397515399901359679218717156486631892213530187669174603500411904953420194059540622526914266699061191043703173607496062885515838244574249216100727028404199441445669355385435333304643226137762232127476638934676809579190171885392127642800649500187614235301609737642547865332323231370379491715920133137111814658918368433434109785892982436)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [268400128506448524370337961,3138832255722355286653594215279184703112521043291708481785,205707355226812596842911083363379526106778075917926355937595121965,26946156858497264666875476816810794747183460493262941767167729590352372016,231598094066981694020384567853554977663772011331461314584408649261711657951554,212289574323352953385270801345814953534181431473481987396521320795,2305130733690099594857645754892194287738397661765650506136,37658300749108603056002397243173101845855104259824014256455922574048780761,307599683072140130279906616776019758256112438136489405156070475670138778706409,559522975822507974100159328433941140901595751688101692879669977586,1698682347385717119660864816964109714904000593624537447368742028861946,23131798794879584575942209837075632863097480742627725125254987330051228274730285031935]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 8675744663241450944559355026186067707049838802756984329873992694970842174990639238405644921667481102591647687941907873290600466135775172815530250599137247261800536278023059723848687476815218941669399840910097596859656607080796263792638333105361986930234104287577278449601602738379581605833537214527044034204187256212869587825157128146361385763225041410675240587810060779868750215387262871477771786959332060672497716415761608668445186548482193289482730605274736134549267007533056447899748244097697681499407759805586818682852148331840897146941489519489244425854501634287953605178080111123239588596020631084134047813130904007906346590341715049879633782535810389364931255031376419980156242933000894811034041318642885556619582722848406827868165017235211145483726566070752828350795861344677156047138584056259912109646806721064101813269238624649565082994720049946231120845188542131577911736821841931042232400229407401523567846145098172265292959310797183627388727892460361019060971278472351720732430469915110715864128326710166541887025982491755110711160527743288461898322988171652203944786853529408698907489345992316859682006287314769315132209957291603875788558463465429471617388520181868602142183848731923550353328607365759463790963911629136589820130298520306859746844365739421838717262072957666845611854543983394269007108191537166297359714297786607279577043431397870876550727871187543851248494869782778660616228985868882820553708846450698358414415234758600301471471344855308626065381713113966606784196526062962129243763356211769652405453014565013265958841417867125873047751394338991023696623877596996388434827618168783993018093020821620947571037111970713341875933756360852737686636208753419378529318628876089255956307481882467823592451086072085759450988275463116161910589187615656858592863372624741505428182843581425122389092788256061025261148620669711865445590644227833657031754981604240189775733748586107270482417975499813806902090438944508687697079501597579001457052169434685391926671444921172703986352120888088285089707554044581894603414344948335844780369582540551834658272004718041858513041400397575805358473031727931988119098123923653534169429119398483833072896597442866376188241496073221062910894122238567563081450473936350398164578227765440228371022742765452624506681676429213305959959241431493665637843950385465040124388393072201327608968049101345206533851557883782063163839674384529960122446220059987661678175219270694469991036682156944768362008336518578752335021216749824890740726036977073780150615355658255509534598775798926928291814530867237432567870212504153768740975126291077326530097834592675843527363523891761296922984989849078399571872033830389367855673158706008042024477394052788455007130501164635260762233117490407996390154822520133294389998977728685883555771728123625990520372843111384824157877733739916)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [281388029014904735699503675351495061343321059691225937,362206146868331998841246245829349792185974500330988375,20771465466279922465205423906448217,3065272469760792632345416983433355440745520424424319378406,2354194538799020202067143962835611979546425471731127968749,3089792398414646854079150535867760387683420250379257013236,2305130733690188830505547101794852923095450568661422728187,28272694179632691617000237631811662334729102636665393965048926897466139647]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 39476395589921908522689826734703230166129367357122748746050244911175221417782720352188142361841446485023724504632857289228349477021752257724212938775083154449037137016879877283638534671052833726835902615667188624774846178737940412069104000983192575478460042236363088654703671639623557256044626729509180425151907803859228517485044146380193843559759942060389476920640846460804485077872960066376956224077118466317326965635542378353971484806918916247289357948174379550144283625410405272502391539234308719506085986146469592009878020370236596551200402616015807203983588929397828656279798475529711343614860043565019212844423560494546634346336351968508798946332792033107551125803109329389541981972101181061399370306683026473376548757394408984829340926047834934528947978203877208581710255274086346939253088459042145391858452554651145543430580736588402210092918254837312726322846037216408772489753553295457769470634922092260165136483279850714680729223667746284405254864766163722418091434886891392182255908990766956779412590547107931333086099699051103349753518977926314013368191422285130056862660169564486138228395456470437413324366477817093824929724803697275507465674830134818714244243659702390069066657959181853615475666009625963348274616369404607845961215920593751342398331922193821171144059513130463634158993197993600598328698550847328499546438422544171094036738520011505608821670417996819673416441520619614771777598145217282463801938180719990960789956925983090479095750729593488979500025821754891600482778835850023858139365167685803960378118558742569488899112922533724525448061963803522902720778816498581503665063473363666504599960784373687135031649930476701738369034474296715370004371597706451763861358927967171760071863249785139134548781662103910819783176372957889506289468266082249173722575181005251449106783293401741597964626689470460750907425600113452855416864465605590368774144988195182810773802874608915786513267803990620437977075667990467599898268223823923933997214220121926482506914353804224628545614169338041004389327820105295291095753652960811300272000856766173086100142311073184771692427490747485457169406121307737696653539982782014340979078308409432250091700170024504113871239840954203814889861485323029676357417566601280379850112087625683787342883229048085329024730411037348720742547083635402419153929965525817097457491584381014671312175051046059628320973660222499916838257140160440894721383148194386261864647118400446262868734954440021897187339467113538777319370104609238111497493098000436758052969553305728215370174706712632983576199501609996053861440496253888335114166970013907507504101193537978537966873154719662470107134510564364171172367239601867146979941021611604873787828537666480409986314070161747363518395664162412701716591504595228273695712793333826574589185725642125900267198613549)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [34349124635608487027514803593129651077168721191984,3089798387648668955453746319788013091832597191382270108779,227305209928726561501766985,287377263036989770760149409525831540471960371355346402,28271238192753672026587832307579650780884849241484356186992865109990335986,2139382853850444941245515851251,93544490871270070876645917866388238436834776933877,51426529610013805808134936344781371231417233749389643654981110,265985523440163838558529022,17526081815759922238033904439813631]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 7938719766958074382780641669942975978474643309447826845911656627576023108825103003136351375093063477606915870095365131198969713431231782885152624430525150645556828388914418176555766158788700957240822948239936234764799318485202740971682288620955546555407294428054920291157212727021421564227339293359622400304674031303389592425334596987752361174271335295241906679576993849372359142808073780022386979757093449444606140159787161147103128448619398247867054897886983781911379263737195907860772061016055553211314456119708972519822843234291331213334435810140419561777709077144412944160872086569474711177479887505605029771711489406561176786858136779640496027840041320958924974964400322277397144958626427827985907949766779458407667768220396497940450284339941685153737165213419304241547659932246180197030181981879239022774770258470757178895152905654543007073996767860563628629089382128066342764222769015517615734242425454670334438808058127764429344084153031569111213082696640573411451554112610874725979153705487022781901313417041418084768203287238379356446159245501179579565982735619691466860516886060694776809473543733531237680809994137150625868458436504981171782884287530448152857253812560405531683918748686291135138419943359199204925257562429819378839935580788271193809798532599190294145877661429541812654984674136939401573202921264656617717564703839613966239613805832172105484109022705460106889291599960510816216824863458350476075775417599496956920460186568468360524577136337419503170978500302236881511495707381493703573761066126824512918995775481649603696258171375564513039957990843231478675146783462654882965359394629673547446805284948530291417338174985549343086604603434666961348942909172000560444113147072554829537288104409434355840845932392306427031182259365714327650997786753764103878181394388560025471894486450910915585811595602964929904580770817954697243320987684199444631781793081247377518123895023055572440817065367090195504594869395322243567420368535069154163494598265753002388380382890469565508398056203313056918443420999893337689322411709029834715409093392196687268778542708756765158838058112315584284233567367525054794413881315249680319254855980374124997368429412419405893121261999081541288341967378334327666700076524333954643719794624083658045971142809829829217371463595694367048113808814754775124251386315092610248134085020859188933053992633410705913300066894411772228041026330861726539487673018134551985999950451114953214371274497795971406743343769684539256460355704026486977351036949378725397514017919903067816983984850032287842270413201571152715890986127499542930671589870520814580417149624554459732393877964885886268161366528423902791553323957239993453422246528416676024880357716830569040002401108265013698839407957952192143174313597524207426215871887024308267370155000579305597505175781170956897578919709205)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [295005056475738919154771722,374178768281346756878102659110517021575365516947777481,3089792398414869943200234834951538531514944887235912296415,25714098581360376908941844077243409624574654356939125062526961,1043086762106495158141417151160462565245594076927136581631576449236569317358479003499687471103]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 42912600639186107416401751085361610541762003049264207578620149501426582558861681860238187836789248903007370402840478260661636681239855263897336760660404763411192074294084086319946456381787957943872712525096323009274094926311236176946201901163312995713354914908424816701472359021245920446827800290824188990011061704422907029468752663048025091056601017953449286868106037536206194615512450979102042587924219956938791891345144898415196089574404390739343558002301966733430833110340311387666320908905621658457297157657277220160812156482422217639821512316917084927969016830716341918453636211658078497415974465313688576231180806782439736151387577740931995080224416482960909264914091055115648696265769728159300688189482747036552008922591112347451518684514500895887233291318259108943286021506458119019410273709851913528164300789295148301727419717153392400429656299444866787493750478596320753615213969329959664650188708765624876269208071554440667844603626789050763241354457415507682992862398031352769517097978014884785492740761964020954438118877722182486034886996939920522273631938497705248228063723204283572574586215700662379747076901177262134075909142016632118464722665927098357305886109043964553007838957314811505323256485840166361825766941931315449644108204224729737078625199792649604843126450984267806433231244585061752842994868785994981607528632018236154138923452164686328777124916249712842705591096297019846226765760736656545624526829954415909744594777638801179339455034252856449878108491776901186854631496497137346793902369940447864629868422084725881303764870625367806993849660051168869851642776405874914780019134010296445702346115401220869306566504445657707931367063858229020690156953360195405729884777434499679368840292176900819160056590461878084993707132041845853426799837259992125825742465693589991901536332037071005251909472847471743619539871256830729319103945270985945891682264464300188872102258394629487105055444654847346169207444347043152373077088025730091233180031932840244020733164054170385940214956400562770746998739952673723030564427272532278212064830779631966928292740864932432822589497619054736679095149519225983125207779264788849525871776883803076796985270217206564023244631267660720283974816341968921446610463633546228025256174088835062729585100929973433897357195817600197374447513515560594433103354121827128554201916690633720847092767416977138753436648419600739261243333013289647818339546969926755936895331758480248454216985677763544766904378130793852758050739844084362376837121184744153818135079586821407377239102872794671740593949006817826694126130570192887402795695004197787064997996356136296502962351545606447932848452901089380989757448324018309105607016481894408596606122354226256517917929740000818438052852621943201738514886125134871353958688885420210866460229074205294404)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [36012007784290412423182,34349124635609817959341935148568543446785945921934,4511954249572213816010292360983500014230787083573439654290,1685195792234779776460605477381678321263667593954849369099039563475351,2297877871588480788506247719322,261158969836807070031833501,162180744805114668380779995450946644410,2436534405707068896059181263292,12667324224241945682103595378206967505166166461,2416724952244666249195367852482,2198845085706867772596064840135,253896265442083553451731416,36962542210712652776348538495064757244312842282012463985748467,36962542210711921936299658360880227202745554581996746104269311]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 66530121637376730173196898346739988086506944912950913027627148654169039137049616334060931144375279704301985610322398456075623766497978691384642757427062091036756091915932754254565742651867481717509335800441150451844693831483359112685268119004066653110447220339125504191249224663917280389166302186395220768407785296971478396461925394516291798458774744018166771070812073119880276240583132293679612408315046818990288683654507050541357693296945229232365924616101987089681705963420827745544733563811837213582247847539115674423956088375111849718219421396016092714049752270429928506223989944150065086652160750509294523296216859153024255518433726300621142774700413059804998134199423062055303514347544528708923816053499077025437487894244301761199725156702848017739971195245305879173228070540635691249939148323625043035749252052090842182416543735346450951783926899782225009734550087932957166093884624063497982964332422540571208616785077096887709411892396000575566555125582625751168266780538637068624823214044988630679225570541454216421777495855984542098373206953270032954152877166028542998284637232767926478014180789845323908200928851240272909639055640424830633319527054989901014450556004549461159530956333673798331602618100822862871827401458293850471068292530910413241505209218163939154528156055310590590527281490874643410288063715042770222795914506307026813832328145377101061094130437384564054540413310031170673133369145002574528122039934949002686332059559148828862905498953333541972148795478514416396811651866727611839147113367282628075563803843515281199960056567287415914265779035950255858747584362969495668867999570625035237899952642543769378660051283570882225069538776928902849108889636848037729613029888030039224330515464789687545179578509387503725958298625791338085159912829319368343651582076205101029355876222248550283831910735494016606196435391517533542937093851894837964883825358338260396406174302927714333185621326464252062437220661564566850611971885475813009412376972898112222751548968676646539334676352974128185903889756077290079497569815135454437852618244047026071014132724617960887877381976661205396003210386365789487327927163009898510821526933602587883766757782757316844747156838150688068543705860584617064417665004841702115829229788346504682503543297795006735633926157137327376426112810007742153079304198463178563317300453468869238604167895684943995258219703707662200015610537695310442241205609225044741426541245748082481665081476139670773476378796874823547245735754586000074438828392398162068661681276494518958189893210442012052768279144698768535133936558139904010165037347788459558094484196841324449193588788735652842223802092590676412134648049878824861080064894668569460741515102827857661121247123183857916820210412052647256097778533981669234627121055160051150491213458458791930664067777212601893848324065877298476681034178501)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [27156273680172707113492,649549791888354871336622326153352998245326625169369621,2139382852078620761446905834007,14136488680551811274216587872878189003691260900450413602668793226751797818,696962762476675882247957647502127163009715,4511948260338191703745997114130286514816342419085809838839,550784799616216446655983263449260203413772929763273529,178940502578043981342206887,2416712839667407464418580917161,5983152961959132595045297158388346564336205411097212251052,1802643815333760995982570384302,210648890580164524314343871468425982251656062136524259326800587744,18823541949264540235793133170355178,1725642299074598211569985274480429458471889206900465823069812423814141,9220262503936922223567301971883466850478040583804353801215]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1124928478950038194279073885434345546332333875999905009570652628269211883872950422565021081716022465855008104558151983234498054215695196475722603846914747533127818149675075771548446833957082399356017867400239227566488982221238507583240876313441193829178622273147517866943617337029064525720272928118894430832266109735295554195126845729711924512901587671754997682845629070141449426029572920618795010624310275597839834019233645356714538627791213558433594960443993579156467322859335799802747888872839833251648911240758680788730714187804513820761412124673457567902524577723599245885305550840427404279625684416009283311007106007480912505617404858344993344809787294094623465484501027953883212836483821495178084949982028955402432197027609484274116187030830288957367031070355537295634721279578729873856191834159798543072523584405282974603694147970333931358846877131279851703694396676310284788372326119708969389875709561201859965463499542133618225165164311571589623699338606344979126573025086328769393915956762265997092891077972829897456893811079511026074896218846012520834651967409395383197672049222855988656697588400409720674201667915572767643649132731893109035099432315525076751048765274807265747149029727186008410458418504519461705583898126171744789996233670857370814476351867415503767440062724737505134306541908687227348667261034296746206923326375863964551371924861641588111226744222968836833544606966294254389950221165190933934555281203857462229542862102271468116661095532340050735536732989604069309995558509371618027658440441665556225102511030945602659666048773955240330887688044083404090473848453536103562712262743255083232947711852625521008075957373172202062243399371456509733747649892003873437058033834692971022717506625831258005534563707444574038440866919623807662810097260769801835595881681753899301717585441295601625961772307404543658809805507088907091422816064566420956505960874883334274478467650096488364220910579927848022806440584019165735676795380572745034751690248119974062386885051540852301564921017366778455462014469867397179362872789484982358374382555136456069816583318286605318403515348201637129022050160496239047935843707176199794836807915549870023140535394365651044989077435337077929358622655087237640269891756621108552830222724325036642780286021117518080346810723145108985846785962398716029569776816216782135095804880614715943666438902169005352640615592465955774273202375261804315492081315547500306415238525983482852401693923827252031509940918619321035235953386190860858933425377211008814082911036621523143751244706417455127791331496161558435791113078752639495203409285657880343126840579993389442436072007069562806510923862453508379979095658573537694989942716949034775751736511811712029895340278580685382471713429378776456394494219023076332444071794142143893855693924073560933254841462621622173029703949648456002622828298343252826498914)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [49013989064369214218611080969361145326261125361415809224830023,44214617537638183452300567117840550788557728542133,170161143768246595071960188640453225915,2139382849865011472601759641023,287377263036989776741675390557952968539092142616899045,766336932425644076751192572701981812299770163114962425,287377263036989769430110117356769600751195421023563262,33751197367694818819208212208217599]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 294551522128719341666194767934236560019385252105353067597277562745731221266431806542561815378030390680110362985426335122180078501330260654928238067628481463191919561558408188371282800688036559469758561103148241340883420052456676831720619473056096498623780262621494080767328797339473082146144491298402441601596118151406183890576828077541868397208154748867685275978618015889722057062893346849183494399955095758888087896372217141452611172378418248004135646874349647412035636837854982139220908473309300338160871096886375574016110361727230739129436293578894066338082379229387744841553698565794291641748905834136978135589046274418919158231634021251186414909534882057338539079169812480537897167561174402960549668239821873325131751338171631243795513136472646401700772657502911113847398234446376121914445622513844384169947401364748198813683486325846082522670367673462288329305569441688947798528366238780373450741660004248945234814394534848052241431097587920740677924729721040707600878984644977668974191153588721531479809305275420722792614624634078821701364460238911463646579802617647949512503820290481820395556581292394967572182810441134578764033996278703045147096457303697866063863904417157744289997549102675421497662292930829857309033540387371189580507790462116523507201249461315057692771171977447959159757772316727517722098653175778941065768954594373878216476321654219268181792572373575247514366728769632771449096534836945821876539786343048324146488725168778632291303672120040378960268986646718413189175572493898405714282939245217423500602319513789455970376100050429042544148350821850913639681189573473034854092255218582908134423111615156043364384780199785746907380733895118734814742671736428520637963575904850538472703258774775937798982813777948770109294435991476854716999274775828761331387785092273913774843215363147009686507666424014003498751303633898277184295549033458200975429640046727778141551677371929088479695985491065346584432146453161239843694586137805186169291030212827408936765373171686244072269011031346878105084764225121556596486891529565406391002942090102683246075731435803701493678405497947377579622366303228558635580098468432110571370254273685259847180735333946674974263450782053587434986490809031681523010242960762629441261321413813923547265930223097915887044657708114027755798368960748903068557438999387704366015824415185857876198086980285235298080740666828062828325795568165227212481236273793941418712551531043642687087726353437250576938530929033265120444096052821851296639422858012176795251168239514145402516421729196282652462885664704070096415836881802300741653735842093360379572632938614696861538659483644933259608367192522229629694041980233017970811140325083670687646501860495733951813577362421392472397995351353328225834887942683196705855574894107089074761289353)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [4193008378370176639100928172989443965769117668]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 485 s47 28160 (Replay.Compact.unpack 485 28160 38261042584700768589904033512289674245604633867665897604554544932813681636222680096825658351729058537302226712747134797933680006207398582923432049249930929951826307841915797084452773279046160868906186506656546709653244285405233807445238478191166014547742423359703526038647844493227820457390787753917766450770701125087689805378554007600317752116614300677194788307502864973852771250153992740794351047556659700605684871057410566049760635427272979874745294581312855625238529681551658604774907626721204122760087195669635120354348915224329104660887817879298247283117458548543926604241990822710720942795902055737364879094825664938400868468572482272446068487066149121013791508595763158943150941202647009594865166184005440983951238654005278709420494667594461439591011154071576724381483275157345993046218936746310373247786207347934070563069933863965534836457086484709884232267771712743650245107554159455062003682308725218007733771761908085073219489080790494378515400551091015387713283650641016518429006650219154993640969837840208895679864828577414518346927662122614158187686180999015723065152919764365485342659305517583509429931403774370633397342841252348391131458356050757277316508256618014206608331351147192183620199183017007257569592078979167738220595745634676980881862827567185154590155548366939662355164725728250516066891255257676254117327954163384174646799580172133863921552499610162818753979850760003934340058085131256170300074290641075332752379192329376948675798105514658736756444776399595341304670524389735726934644083041225213597110188032678416148910111596885609371562301765764125123622289893901749318404201175674534335470554090194533779618451640372401301667000300635457252605608868015951285739493655031819876272590588282116811668649352545412933951507821943522136192351803429963243578380523970592321851152132932760542478259254288582306146789546427674372140448457743796734027495964219118416255914590886444495584720877487410126164541693659140119259758163047939276974874402687158805527766557895416205431208029086719154762075309929844646778657969413252097634187017164925877351100214203972147750628486117400791651143846224529823796536803634578393840031449775634587678965581700187911459902318579885900564033454376072876745206753833537235450964870910018584149719422673638315309563340685074752326017488165444852327660356642017569339514697010691692454494800261039768433603258146883183772344011779046316922804670726497952831179024780976354850930075842752318658816349803842548490628696681605435226572329261623996042100576123045254800609152516226279095278695926343080219358245033362109161056418142851435089591111756341923035390242595463443290688345271881846006462147010121352939621209)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19885016348542916199283179536 := by
  have h := step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))) 28644
  rw [show get s48 28644 = 19885016348542916199283179536 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have bit11 : assign z 14 = true := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19885016348542916199283179536 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=29 ∨ i=30 ∨ i=41 ∨ i=62 ∨ i=79 ∨ i=86 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19885016348542916199283179536 : Nat) < 2^k := lt_of_lt_of_le (show (19885016348542916199283179536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19885016348542916199283179536 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=29 ∨ i.val=30 ∨ i.val=41 ∨ i.val=62 ∨ i.val=79 ∨ i.val=86 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
