import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
def a0 : List Nat := [39464374272,234555518615963271040208897,28589718409218,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,433245435105288,362878838411273,433247582588938,433251877556235,50583172648972,59379265671181,59379802542094,332092513292303,340888606314512,393665164447761,464033908625426,340889143185427,393665701318676,393666775060501,2911758290802637288882579902486,62014132247,49129426968,62014328857,278079800105610851337310234,371679226531867,512417789546524,389272486318109,512417788629022,389274098044959,420060960624672,389274097127457,525614076891170,420060423622691,384874976874532,420060422705189,525617834987558,525613538971687,402469310664744,420062570450985,21208928298,24430153771,3268289863133344099724308058156,55572860973,63089053742,58794151983,63089119280,63089512497,282920816622902522117689394,459650896138291,486040249208884,521224621297717,486039175204918,521223547293751,521227842523192,486039173369913,521223545458746,244112790097979,459651433074748,490438295785533,525622667874366,459651431239743,490437758652480,525622130741313,455251237244994,525626425970755,490437756817476,525622128906309,208931637792838,490441517404231,486042933760072,552014168559689,486042931925066,490440978436171,244119232548940,512434434576461,525629111111758,512434433658959,525628573192272,244120307208273,525630184984658,521231599505491,525629647851604,525629646016597,33021464662,31947067479,31946543192,31945494617,33020809306,33020285019,33019236444,26577834077,26576785502,22281818207,3664450022650534889795930886240,66311589985,67385331810,65774129251,65773604964,65772556389,67385397350,66311000167,66310475880,66309427305,67384217706,67383169131,60941766764,56645750893,302267762492004626020765806,556419732115567,547622564302960,556418657325169,538822176313458,279308438048883,266113760596084,279307900129397,560817778692214,547623101763703,547623101239416,547623100190841,560817241297018,560817240772731,560817239724156,543220759761021,543216463745150,279309511921791,274910926442624,279308972953729,270508584964226,560818852565123,556420268658820,556420268134533,556420267085958,560818315169927,560818314645640,560818313597065,552017925607562,30506011840789780536712618436202635,30506893365331175986269552153202831,468433028944021,30506011840789485172599460515844246,3763492480381300689685440237719,27585315141255268490995351576252568,36011917996005155180700,28883389355891336869634975299932317,345287726633123,111413072036,102286266533,113023029414,102285611175,86176993449,468434102685871,111950074032,102285480113,111412809906,28883389355891336815585175990833345,32470161148251430588611,308312981921943310526550212,350530438470778350638056520329509772699674116649283601553146089705,1938453072505124126963317885607733932200175,297431763849446150641553678,236971304111765484544889103,3723878398533872666546276143376,3723878398533872686337485443345,101210689810,33207976841616005435669,30506011840789485334737851785154838,83163850166398374274693694128317235811814346280381393734603039,2828570663971066145,43392550526511827632377476233428957780815012511630201286168883,112486027572,101211738421,3733781915305948501027127824694,28558900489821163078034899139006787,3486193907448872443835126157637,3477198968457204038,20284875877634163164006128634532172,110875087181,94768959822,85080165988320244103218655056420966738,30506893365331175986258556233093464,27747505070471363116819264557584730,3763492480381300689674971222363,2816385695874967195155961347039663060057399672686077533884645681580906556735394156,409051883999597,30831174205481346995383677681537392,138852468925220766119874323716672135773411310178676,42789654520780726101142496311069733045878555067697422637044198,32470107067667943395816,30506972598331164416485742591906287,3909597323735077360,30506893262560675186628512347591154,3909592900726428148,111412285941,5709671412661668118386673425865560719585219063,696982703574168056091517481936670884893179,159525534553754731898718516881628860926,11151728447728343269381986394721140575955849727]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2604648481961828143718909098219431244989439672043780517419906375517145666719116214065327369392131192854221361563067152537334869835533598345777303011248585332673490943481782764843015143049174783729210944640837106459730025799461934304324785977433175508151134447679359681611156170192144162292659323540137020135425547911017144658635780908788658356605410508367688646488023563200240667218771199600469365908056420673494963742619009857328758008551422550988319297634188494280043709459171031711047215823495248315642137487855994899597295519328691354532101421085678285596829862928583570392699678766407197724712903026098692220696298134586455540592563568423942581376160533285675516759952457023764246003220449317724680812033126677405866995048545174959709502333575351928789190115959030322526416019430678986158845265508557195961021664315891468219835131782744140161963788909613693760005663798685909563567477555687822118135573348213366506365067895278769672869901551891764307174824843672849124434522922503549782174083434261317071169217189715777521600430084963002158818843543783989369499176211275987301555661508406938336706403713385851092309992759684837239774065442073140087265490821416850117112626703901149737690996377033787463602613995787964901269994739757728299071334836339624956612118305482206845015700500226925817536412897520267078959519354405513231757609004393367915124146839061706898107806480152053238361112389616062834335757085044664564616348937122235274976762316563387546421381304347818474782011636258633611429435765156177193234424594484103976230074104347431427042271104251500508547543538347774192811934101978475052666860414025642070431397893804526575918276844230455110783434359147363260382009477660572651810995454703096657234829217947400957147724264092416372848641969960932552788638331105116886741430667679456425168659067747927491234794108485434117696897065768318514720679031926532609973613956179716890536527050271376462998373030592560182947359755693483987341611594586370430842589720735245281410816343658489322303105273206824127011027222178304349372644424019782097073474394298523458396657586673189634062724285166701374267072186285560441474075983804997579879997694718690245929780486570048246234995033246173213157794963618870974165451923581072585136587162992202371172984420213111628505430550607142701453631915896931551578528294475582410658068976692971263850888350494546566578265512830927016893827532900877080496577113709640135697649099355426097049719474686177413238444153021611925649823909553381061861578709938170793950488434974499580105900501263370200627285908939696507636650046466524088731158513778478928930381178866211239205600429050215029803502004019176182742254372557911178704979414617667805114239839561279388978229597983653808984090333460820204376269962776275055859507396701908269339961034674538393507278499984258575115660281944083476509792033536454810816104319968898444039003029417244759157745443369151099907127379925316253129762687259801312157365248526735691813020163896701084143080355920439252722182109004778218746868268530403477845449817555533949247483699729574909823813984713844020265143605657981729594733268562942433838442083071405190064837051680520733300334357950695847153783986521078718382010956741954770341269166757234649943313842983625300778945635323590414693611701604744678568761138807149965106974967486879759592095584287691666167344240332500900659850652898548064419082819787280313895288410844591766750970321018933696080748512049774021630327743980163342494418068030643599679132083231777616776695425419911588640552030197872857090)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [1911606726309908463647973577217,350531845203644073621555113019760882008916109792301876791654912724,2179001770811017834515887461082,2228558062140731386156382589659,309521907741522755330183920,3763492480381354750475570647795,10385811967347694962967165753135975,257530126738967899341624229,42789630000853534952863689684565227425766439419000885551174629,2468265072335000551,1578655088545240258572927891244469055719166121509446017245214227552514796383802367]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 5708557927117208992001367035588698327160366420857024894909666217743588707600493708139356572000019974417260076338481864979716903365436432726393459265786270668852920613708830898070012861837694983787211928861450294165133570931661543585858463331668322035762617640132480484197884109439504956648405509271908579563609729817129163463830462583490768021059541315307550827729581347702073125345559856726675425430799111811688076977376134018378395080127133454999208759698596158956060130006461381408052335314081638283442523428686269638851348237169772154472987983905952257607133498465226087120822569154354283847918716723698043949227361329805990564174912187473423280334158705581095954556250062257669395302599800445282139453268984439626871953852729514140217442276498111640684980930213480865672823213574170205508649095040535250766127782755593133720606663044048922777113930297977452600492373035501215566764944538897557121178454778765029214877825464074901323161550674029908004902173900289760318116953752923733062586521026697346929059700412913716232461044863741300427663504753252491127711924740972014821106915313224152073258830721080216842111100563071099706246887815877623019007332673746387048673216524189192512602192929151124216580391522172497423218956386575217576172763528130315609861323489913135085216055627396873413421880033276636007037635499372573800500947942651425056597498233776801253867394414108682207724622467278730008193777274516816569023554243996483193814721405422450244058587569148148401201787921628566194214225213580846382074837030577902265032376195417705968765171007806347699994961848437450705379842163558998639051692769844740293039065899009155845653023116942772961822423558758048301881084731365529912760656619952985878281080278608884174908248001405851871077427353317352369092067817038075718048040531257967786647600655185184511228748876460662518322394695945231545547366777061466788517216082337918239142288875003682949858534270371586445236644661894999676605180436443654356460550992006519793760582995213250917489631583257625475928077412036630798832866830497647075440222994122877444164930019806865535503535845860238525036949175924676637705268253543169598890344675738184493694485733677720666941793924779656777660170576048282851449791972933971882888732989993449272250151843499742702848877794780768561233310538479070033798275183417513874777707289800226181821230952530696606214740514135515206535686634910597743639479638059334009450563204107245766507364237974573658724133901489754718645051672667777946146253684132636955849938483652463381030401977980783827530423120838126030284875366394670526718515221101461694068423179192712643796372473186164752302495566124902142729585773469351335012989559976625649977766030265730228537395178581388675616960923938680390911828717966247592053969810)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3855294611787322372,28558900489820572764194748492452870,301055737060873274921718792,114097165325,2828570663970149390,379621450422038109478523926,3369037809532736535,2179001770663443881926211048550,2179001770368223919152820294760,5223331528956265498554423346002769077030970831816299549881,25962752096817538851023880478266555,305893801522573226439742660,33207976830610420044999,30506893365324092436534248543589582,39195907282,319167042423459685991584979,24795162540335207421140,29517817253581004346581,324003336069786156507731158,30107896891158669956311,30108185121534821668056,3711348761659151578,3711348765417247964,26861305980577678693597,31584104822205959607518,31584104822205691008223,27451601799733551109344,32173968282603196323041,32174472690159777060066,32174472690159508329699,33650104151658132018404,43388579648772437710054,4143711926126646504,43978947499132458472682,3351060798986622188,4215751927441757422,4215778316257694960,129756600833265,116561923380466,411266478347507,402469310534900,411265403557109,33650680691584670012662,33650536567599693698295,33650680691583862576376,4143764709665117434,4143782303461774588,48701314078768254817534,4215848693592888576,191337842971905,186939257492738,472847183615235,481643276637444,468448598136069,481643813508358,472846644647175,481642737669384,4215875087778288906,20771713134087215073809799312282893,2047375332365407694500056957029581749097743,3109936306392582184694204405009,4486062474086585618,30992789678531565876379095108883731,2476177509891185314930331718938,2535609505025602480425011156252,2386981745581888718978416481569,101211411746,111411238179,102284432676,5709469946223156043013043959928746906203985192,1053715655224404656260171102906525287379524951521137965,37635699906033354151215,92082574641,32027385062549857801523,3050424501049752422387882792244,301058098604371898172446005,301058541002038669656855863,3763492480381300654490598872383,2069121502376488532259658396730630276781376,30506893365320402961618717065876804,3169357424292756897252252849477,8631972789051608322764595488724853165201670619470664570184,2525699947904613748608421696842,85080896432399607344496919866110645582,341071498133640073156497521960715088869601622432002396093884493337729055855972,30506893365320402961618717065876837,745383749050159555478813810957275983949677660618397049,128623251168472122859643859377371497537420535829894,19554352559233979247999911381570952,36011990053599193240971,547623098324364,3773395996563116707417011787155,225278746261236868548640221757859045336131870143879943565781472995330886473178,27499806477950584474292085664195305571396220304038354211784524372179195373,123848118169794679315977894513653506222459298366023262427978244398269273247877813850904063]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 4995786715860906519411338669670946320959384460031173329900598685103651276290663092507520151635140498569559115077957074269494093418559386119280632016290293835413686021694853035613173202282197670087225692793504265840946152795396128260841516229977061221858067471814302268639530067266675901848200331759695058558916593779275255364988102153761060401192494402725940029674096631858265891604351698328320521306296990301375772141718616747193180253608606551493317381282324682507856129406240632517261598516074469796232610275284848261681501403739065291384871961079566944746171887024226379514146600588154450426980384505617831311078860500998707522983158979703893035912011097110535892137887104472233517616667736743847084522008002903537254352315258267022411182770144282652316286477709331063357887329108146430731638812726880911475035321415122413486620417795751063215095092432382106235133338467580704606786414075902664753978960444237265484881211183264104206023421612686070080529183439978123897273123236893888089770810471132710700403983168496062229176273091641864110800895037398884805500910208861417750267776645405422703198145800764054821537555536754615444791498197540106663872239253568318617515611531651775492692950400989674013609020315336591980026208655402703648738624838205431713459879628680813742567972531038432279543871922078397042189183742216356750915218699648872353995357792415783176142171811654145638026409514967766761272124812415515860241365303320261300189229338088445438052554391009035642131795753750101415795251522804730425315679881424127650750618112469434189362241418961778471136029710126227425227792746965009918061936255956393383609625855976183717378051820146297405477299649572175999590566972443412386283612755056220097109058297365968331647490844836776143619589229097052788567629418858772276756561062099472581373553219868385850000092644256029733085566219450355511167496615521194386910523510340387343187112958482978281184666152211967448439105264563222995219771454776036256091412491359289162151312116891437963575492093304630389513840495457640076532078203899172276380753169774993329667911843937315262319036128766676858115910032386270287747681536368929077510564559484648870271823842655222734031911040514109346940249796057914931583848387351634883955951243727373633516561529404478161047324335932491222668752312769134431037910852370204157380548739459088932340253355523460406888966279438903236983769247095218345793973930982348276254171387193958420948812286766224163824709152134151640053859486979259499810358665334348758038205391502168025760275656034204312718526123254891266220772040129181224397507955074661405816508208551459999577112314757762315608185969475736736102909920395212243227537846415497351237969840516058956031681909362735703350982019156282359390857330569003170172862461034514531670314012295210423191391534249888688900124978649054493426745318203331121954044722176362225211942059144995176126860501142588552532878365160312522852521647094405795141336058579150945719334767297991503556167510820498754202699616602017809596259690874149839399232939472536537223604863979264789800671827912868113384661292569388876132897208621385248834650223985372739347363415989756)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3981650504696469040,275160580959274943604685319674409391666,2476113429001218344078231377504,251482546378110312668206689,1916587273921850910391467805476986654004839,272039746142385536235869806,113023686255,3496097431305398786334775842416,3248991193538844905572950757408979709479244434996733823436005821093489,468448596137586,2416716486811801317281138251381,36749967902938632197824,278080538119499985328543425,2386998669362771676685198956226,2846466286233032388,3289510102780224350821108649605512067686494521763186440450902249051965,44195038634758821311869541740686687056362052023378207902046031,1050898964644139659874939377718158842173265,580902482345838609262438974906587894592927962406184478929463318368,36750256177291491481443,46773717312046046712997605638513705534516770936681,27499846909638843808993633851955644315167160609286441810578170189116250035,309522645467146318597035959,102821304248,3793203032468739777818262509497,696982703330798930958641585321491863443387,98526664637,9087618921352024811394728581339071,208706645572185471189752418629435692998,22717170354137377332263135847421895,9318680468489364821984563647182534089635374158963810146255,562770576952741699465128384028367423519485891932100570,308312834257907733994903518,696982703574227489305465317472948042209250,2109658994280714175353414522855,12683930585593930443769481927244720472382553082186022015458097732204402636428206560237798042834929,37769793814263585336534671354360441219210483110567446394132350355381000191]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 531130262234281190275205788501043187300702158878496779352569859207657138253195547059479227509822741084960275620828087288674051149340648441243212780222701311298550675926236123670103799117953560273481874682625143083171092351527059963753129384183280968014379446897931116254447400477367736167119220192632810525978844890117896690851340269012027357682844625803090423405044486140814330651723355780562349739734192275798265307858325271025949844072374259332689467523752060388672582048215202161722839159912052693298989818358232950473859396762397788479968966562150825222613662428137792390279848947943106265634511677354846026816251739113148041890521906350589827617652789531386748587668490677861961552340282700024661022120684260525144530994960084806093028783480912587370894417193503467752911420362275090040603945503156134634061310811708079082389430667753228916610379255345182039829210640275241001830435635664611245514395583677886208199619123382038690609054202288100343884728027494301250422077736395367286567359749304517475187461335135674132813384975908263817247555333198177708491919313124574416826655738538527581225506685174524066597071293748874127791816362343884288279846496636033319780867066515062337235214517739573066155330958461500275756491816067050829255754863465701045324154720555723123281752860600631350497984996365898172600036937530801203692654075102574165652285842518322519049276031769072036905149324846232619830249065859897176964683017685022191625231816623478861082689214251414497635089083473706412013145774394628557463035476749679913583661757822403917343617398934559194187091199562855333826412444464482504357437034312984166495949488294232021073937644211574653631048998254137552073966963354250520745877996082877511810532641355966121127003262899356634658773234334867610910115554341737779365618508505786275500579018420853840247637828946932785698240259867247415311413692712162164248671057201776105520506153686694753989878201972125241214260398357060264701450213664197611632157159187708619891361890113518299560325496163015130033283154728266327101784198669029382178980751936453716237889020726034798433142026848176748803141567731908799348237361333245755700465390511519259455608913250080206165756086983682908046141068230934317084377263473949275476943799300275201050467414001639852855752678757164240541321595768227706193277716140431109178925646445961205874960816044810835333435105447156659707189864192919820437045265155860949010101856317957736738420770624417041259472591081270464190446271300212889143346921013022126684956776715112420273090261258713322984877965472197424021815779700415827395301543842790688169804875223421534183397703770464695303009755979572577001070156886554622942610555010746116937119285576468331307559700108248517957465814435303657140752695032679227656007815246789159157285788493097138140221703060940613569671322551296643624877230698164670963709)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [401545901518259484012776638372065932647289411669765006158289344739,2109658994280588074563848149220,2109639647925627311953611725029,3050424501049698372590720620774,3723878398533872666537954482407,20284846161028591721209543445682432,2259616495039457495967058600247224975497514,257530126901150262483523892,3405101791461775669,102314927883056505791840081372924224602166291339578,309522645683396082896181563,226183592814298016552310657167669020382137057371583499283619775705130390002017,297427631472515647007332707,226183592814278267082438084957415605877076878588897453936920326209072127383996,124345745155731871404613808394344289938383516880679718333241453154976717634609330857974241,560003451548444417880088124140410749408079434196369173407174639058750731319184516145630087012865638930936,1707243547136806190527513765092006405381003472111965671228412724567861319548888316811536013823]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1488327764319950998261176417690025884591029149186689565197769673307713500493899462464810392117801485562461759645461206254085575177304754090933045583289196309451078262070065127445541459824567521930593587972377234420715286616053382744988241624953485823256335217985393501056101786883664784355124179915318104119850942220971385451998544172332711978750556665575174916980436663291721490973433402757771231952690048573548365157068104802012122585263318221797403517633127594099382502882503271260746311984780131200634775795057302198200902121296157390918559645306280493574157242947117142556203390667195180352473336395531899602839162314834517408722566465409716532343210476757129526675356621012823909480461894295313274382628698918042655813919074966943188347703804430684644138996762529174516430698111228571993253505089963079371982321705155532769376244062040784003655771534649164295623189065836924224803151268542782195236087817672835590270440022437963889720233963843724073873593127964224478429569670546177107449868947859005578336689081435866620186711581582003373012297753608056624144266464504899631651213632632694308124656154978929875018515190556299525328745644507011376187788497614321239112833715639412257218313796056012778680785312522507427498250372028243120821382494288454661403820259836016784077494971349842395890772224460583818488197511081370005988836063632902554367937923612392444343421894192234397412255493217831274624028585370762051194587307949787395281675297081972863205854232425040659126346650079989289521660311044473535231149565613075711978372174000264795314644134790029614220437526771578448096531891641346487280898756517511305943109367613883636074686478143190686515694212398755740450138308438341075360132757597938560365787086365097375543147228767985007592294437754725773857686479860626333740527084990641286855911014250016238479996994243488331915866411474314983924485823427400908800546463264720991657823107359771371081641823355426744936087701757217301362358502681469325449215814575242639132641985392615333689721007639012081335450903639520252326585086507959867819604588633177650686208377655638640663932939866613519394337353902112256489491616282983880648834147052882957789572314096007589514683491132239128626489688807700109172071669900201006406987420400514852437925992029514760203755086945825786164168110226056351335798949338815344930197675829685462648555012887247819613126835395230026432443168605739870602453656101052652448376016917753311630283315351312881690771294424664516179838139044532594624765450370802706210967366345780021123889065198254875863130681337314923443829543785538038374682724157611997422565019888972355638268745234588157268471093354342450098766076244599002476191812653155143238873524020303240987777439467185516288991854336146614125299902945187372)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846943,4630230433353636384,42789531885209726964157828072409431501860455171519501228743468,297428516934245611226209069,14875137350332630587430590508155014661035176178159553985705208019825491811221480315715,295010370129103360006691653,3733781915305984529824146791238,24297018684414656276399970148161369819575196890080323615717543772034603872,20771713134087215127826616226356065,166173703189637101787670385428721015653,309521907705489559727774566,26616099857888038800319658835671159641804538769213132413512248409889086353,218039090035812229624449549501537891038734675226275471320000688229407684729840,110339333105,101210495986,110874172403,20690533973234595540424794495196148,4110115682525797128192438311925,3119763651097492908273138932726,2109672292907686023008383409144,10127859016827231438155742441399201049432924481762139905023]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1916080429021460792292605873537426516263923034936039260232183965756238852537274588352786729355251583976564518961109132760200210757914562966901663582430853016584168803118875526367945106677542144885903089911573318813642021507740365160561993753452363404937348332773789428458521140962160125814277516423096058194258650944264653513679170674866927056631216102778732958049396802638157702995894261288030649044970212138724160735697446051163164191134967211830710009273120270884651888285815740046579123122190264597462273472972668377934859827346029602117176992638320968663947678668881942186074895713967359947646788261753293211660851628018733754891301270719719751706400364688063434607948987193412792115050694017049025596003360692424811002379010400403593760157610042071139354438407789770781635147947807360074517672146415293621248312131768450350136934809770303467269609725406053308223900959926719979194251490410248804409684277479576369998655937830179277680184313295303460475342750334366648568696202783028258198066277547105062449255978316044657786377835403611222173686965103671222890905984078778076506790150353179797164903115775165369674892319020597013404391971092243930456406189757058352101961128951348240639687647369573128857203350773907024101701452367946818639892300606193225200597529750174710074873355804531263495270083075840010343151671840351298560750850997971899667634709060292601037585736639475847623093601827956092647972991950736246339816928068057008992861274173057867201361547095178907827464212760415150067563863228905014817591066620027978166682147075552057392084728875706506033478999038730282020692073462187033489174670738830706303871531033863942568557103344773347987615040162969724860311829915697362868164643537924504016136875049420594767708108907216730184590049185850245035650724795489100413677450313931812825408804364316977399609878906275631658695916817368545542656130942461309975026182873950086229203274269900832844140548585651830422816935915649004892476747667193300321386721563658072774708874997592832989885245395151496753873142120368471996831801333939107507090954731337912608468103098092759469146831168052504399186685707646318723023288977620934443714879917055647959203389756265077579161066488584305070424004117568155431437413923497111876584151932994558533805882836636757082271759662501164507697490658431929723707926036345565066653009422273196664554290702560606609295484353604993329521187586271581283256817924413399138615715298431773524613289582219364077675747523672367858481093099496431047585570297731214707078336576739501470989630204665660001380939391516736189693898184146573326642992121508484638685696018858670311911304232327147246822988939214404440860863037084823129291416209656060877511690145750380893208474588694961253412268459870422607965883023465566118216680)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [26616099857887235061578314148136949589689291409457454995117271509157452838,2386957563523451315283724344359,2535609509748563508814213520424,696979375635865440794415236090391373356073,102284237866,218039090035812229624498601334756729307354992955618272557856865048487845600374,2337513710559841927693408279675,1815812664835526194754710681815259218976073365223097089695461647412425223467080842,114634300555,1786176225573373785084294276645391874054737592815753598075234898156272153841278151,309522350427347328759078088,20771663611649202150032199376641225,20284846161032871924516318848425202,112487013727,115168025952,101209382241,114632465813,309517775202462680950513047,44196019479799846752905081502577614232149620582077234039004585,121361502039627838205861202757623542537898435271040471370651581330041703858104877892148735]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 13493379123711698350090093946529597326318003990483699047553004423670889041917549356609567732529700270608601347736450587378252738235819717456023866129019826580910093364440836247440616863202990364969191449451865920037201410599283652345331310332379622569860966315675228632055113828156475587446445619495770959239141329090442492298634905726896068061509562763839093302208735774149659573838751003831000015408591870134783710787265086164813791169623005646510987597074960384909651279956401623119965194705370796897950513853993844560852967784439994417499290531014510945673805643407399684868368912917190641576508125311605335417679089676359703901898827976642346428206772671676207716100146151613049943806333667660228628682395252808539291925733527249393752989162533887526203795887676121787630640343404072807705628040100252593833924376614075530222852532109898485687979031633572470921115998163224197180718483903038162709342360196240806389814598231001764478579441446148204345063520859017177978749465550594786031236007118582030975641479075542246171215652119355769615421276253196831115320985500780148742509584641490012075506060431679127118484724391791988369251311573760227395180813172573895556229463759379506745735914112561690588043628643972782527285096997141095826939620623749050529943340079021854053560241786072519078462442745075745849903546445547717002113478765120678131738198701795096048277615780107796478895713546432467279573361107861371419570920299040917635982436620225774106641535404759915737794412516215659130746078305597481958727041212806352100770892844526921403857456558972382375492667438037145016245610386400669626808833994347831203368357913956512832702908498844987637170030287226264580145771674501019947495166891852785150503345335963428145979860627759176616633973730776847045615683027556823879138637396921481889316442565776539797215165050042050512954246960948741242699660412208169639464528554110228654253063466392504098725451815879329983127302406034031055288562994086084430358238221259510208917009252989049547329557591787626124194205583987469114757740977784340405064360077738701501827030115838954997000526189221085858631871966708861876369821212166782772782512968613126816577853466872640129683351114280023523536734406132998637163654814206750926985964687717823501060298078726372121319497812180412465694092591982015126220864911406576577400888025365015853214328510713509702187818118396629563974876400133229835200521642089472141180050363561966684635808001309367514909344327069957930198018706347049745351109265145032007002986746551792889272355939520012275737767192576705371589644834711152610997681686974218755547967997688949549436202463982865511595683590208774843177714399964295005805284507609895766858066402962954587015763609684446409741158729029587468318036801975555289308694002141284452954198829910608573955179901)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609512109710710468713061975,37783526058004213341860,114095857318,696978715159865378626698897816232640388778,3249035627183500373727821238912470441771978835871354878342115377979220,26616005450352057939861404788010356468759046116915869317170114176156606400,112486948801,3733781919438559667069225148355,4745347223409304014177995878726157926486230886293136511014823132700627,308312834257918736895778772,2525698738683646180421382447062,128620753131108250464220185276969672703223049527259,16770857370669050256152377949178691675337007074,994193424465649425179643682727652722787968150490907600676679913901057709070214642711970717693,1393924860663981383768726977838039020478463]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 53244610069088774724431532263244700576547507808536145594948091695747054106159641677759367284736868746291115601618772533499486549864567801716578265316032027093864108955557632240839224753398763103109661690819566226012188828938904661402860812064424617919128720212786540641039865431774059661544123063004640457178114576603891028321886580843417725049679098092939780000334173040724082183199561788181778798752868971720165602210940729789305519386521483293845749895985666905034490750002097847759073254865796138498499106202503461542489060026326473332127400794449494748016924920911797806225518450922090956058692782609179909966690115475733854708051403824475815007392656071544535797322364940745173420772141299094022240049072809610256196590159476182925151108369874108642264601875564048178700892307768275222724022616670294788175809305482764464309003841074632927397313912704020811851542564461487591876218080675759497999441902211754898634985402717286704984980333518598935862043141807873913748669751730721008474978330316583517636563972114648247241947437535594673697888273226550764103130427655533507172392518741684900400892365056415194760177173593870540629914130029408419494525754479912780139248838142436889288373988857946682062422033783921351424937748737777864861955262979592172445677157872216243543384085775826290937193630151557890623877097762835890182796522424886601695296969521973582562161923676168753550346835190298740003009500964739814498638578237278175716730341631610678879524967998627507463363797718203840089299611426560374348755318824420027533931461414219734628956677936279746490503235456271740507682438161188600750912925932080608807608750233145064929845743669984626390093597966532727623077208924799466174546313007082580683175382241828573758737904268037684888988980233813562350380541685241515630291665156984674432494320570669175465312560539354362213909454244616659775821258909143872305234309308381908943500744975952038168236036280775561157838095321774970975500491986048212357318983364386912791592109119791239409349162385722601497560225376285755810954715458176989880243808261763855777713778784393137104129694111721396521128353691559572246067416650968683867004559168100770673394055419996194364418995328380375298810440045487554018260406688533289544266892674428325796059021631185602552085498928886346177043120615406420819252318579972844471207586284344143707139145974518541811912416091615222557398545979544829925987956841719320464738446358853728059510812859393343627873098579004612429654550852442463346437625119522681810265694159919706434993238391701525509773044604498997323758420734585964092266622127081200503370497122456230160968012434101485014530231892069266742029556777596934259597949933250686954931338512390572314775984894255472062569428605786306020436489954568561105552)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20771415992205140432098727211344091,28272963831761335898257538428789917026008820673268264793224170400488268000,26612432974071876165585884099518695,25962752021863400147132920974057714,2535592584787088904005767176435,261155133526665655663468788,113021460725,102284042486,309522350427347328489660663,3783299521305122741461758976248,2416724951801295813707712209147,111949291772,48414231878903308450324168865994885494786109946800510092091645,18466176837629571614000147156401085865495765252,20528215243840060803342805264376133,362053791848230575940024327658212344141124432170495561403661197734,3356875413852102885011983759473525407701935869609964131832587232911823,3477194569871139280,2965944664629172248899541088666596042382770757740812730153667307938289,167502200840368185860295686196086317556,2900663432448319990,167502200840368185860079440815331877368,1225162753520976832445885039945976163607039]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 14239049610122571595340698478129785187000610441108161891230634622526417771939686506206847011328173884013863866114781543166821731584285555400689536241540991651265373084935827587283976025577080901211830046532898104062848472309035010144765509094282426646798886117598097934165782054025653933106069815197576171403163403546091714597445491729405799583632766743796573632195719282031344909017675742393791486587014299313713096773489840942263480855853071744685569622027786731797301842996101918949328233623734402933880936974411063022297975450667952954122451781720600368069085924728929296011955519157393608882569352916918894079169224768311118853433656605379856913671769436982306949890087746443286159839699942762479301462711553523224182756927523522362591686738468605877165586997001339316562305084095748134746746115833260606726150203063387740972878441995254049263471842791913084393295192561576015508182946599165529652370267967549976405515507118343718772483539762047036360784504024431925417515678261127620931698093763450565556307748232368542670641026853184659497711206045281686947372479141634428702388456462054699377924538685956862008009032680847658988732984921920542882021316920052185137031493112376186968300345170575624692192608037111805517561641608548630576255299141103152420319710987051458318973382718722196128800122393834214921569819407483303927790820611120957784297093751550598374550176807057204313185381864682099676604191748369144363230010704431424953996249144021450372808769684066618407173804353423902503191844974989769016413349033873128108502988582049110927724949785582833879811400752303572404979674317424134391758232507925388705083024469741367531347420761369333239439373220531571006408747934758825029802583991765656604161647040126092173125090597166476019601048418613728159063988502029621426023403416393138609168046533350423797828053084607767201570283883565019493577346016364771441960605375573226464017859869414650333166520107863411090078083483423578535096571486562427496514354147446020903568943264990297695586165762593446769166576733900106471689207778306542905474166125148147596869437365598071030344962707958904495099273551274565090367002547765639041212756780851151012420001150330163993349639109971026939471761149351930482098556154738711683663114074650019671306302017421628844062046138091646601762392170252731554473718175238217852444134166737798334360338277523640096862906060371170573388668775103172062505873015713660442637965818850100062475935273159401514547897017310091902784624569325038171885057075011961011637545265312281068629081559717970586300179126598897665726741960043157440969065218285915530266169285721061433322678276869183179822052577915481541948840521481309723792361419358211098260094586479912167675528009504264814920860165138532750066192566958161804943858480819090231879751249167869)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [4558058480440058430,233964330687431858985564340726730334844,5223295601226399622560834217362093804744759093875928638098,268413411801764561581515412,268413411711560619584594581,302259202013680962824381078,1911588588438081488895001272984,2828579462211576473,637609326321418639667873667411199090108217250481087130,2139403405146746744934171714204,30993433484732839216586597277999778,31732021037371931009700,2179001774795568617424694125221,2534542733027877786956782619831962396140137189873138451723536461898412,30506001942105612290022095569298093,30830500685095895032009041818559151,1897362869031305682240679273038018392568050611267976473657910863261899193040937655,110876402360,82955903673,92084544187,113022509756,91545838269,309522645737434884141359806,110338548415,3909566521305735872,3441099793833665217,3909566521306522306,94768898755,4558164037853520581,20528274693979708235415442967012040,86177915593,115169993418,91546624715,111948767948,101211349709,309521021829358088429118158,2900667845796963023,279293744178296237845062360,111947719385,116243079898,3441099793833468636,543216461882077,268413411711560621195207391,305890702523649436389352160,413470488450011326327759587,3783299521305050677269577540324,538817878434533,2139414284149948771611616125673,309522645665377284733543146,102283256556,4053725690921362157,101210301166,4053699314453062383,2139419128709628192471013139186,3733769825604958437173826888435,658863766751302283940482779332308317643510,2828601454055203576,213351479115662273667680698567716643584,3060342529211794655077980971777,3367337155829644656380692013826,3477168178373075715,3477168178370847492,4630195248981484293,1916638458125018507984374061391177277514505,272039746142106232361493266,115170386707,3981650504697389844,3723869935314923325417062146837,84567302934,3060335275214119078536250467095,116241900312,4053699299419366169,110873256730,3733781915305984538622387299099,309521760131528172884665116,30505942512520507894589773817062175,547622561391392,305894982708713084797330212,30505942512520507606339600282034981,4053730104537195308,261159709220025824889742129,295009779743183624014013234,102285091635,116241769270,3377206820907361338047855207224,30993433484724132335303426693505849,308309292032646041167405883,393664624665404,20771713123204816301605542233121597,696975387951878081210207442167602361279295,5709649634590590866137211279969364507026793283,4110115690790947402684741460805,268405146561409287078224710,111409931079,91545707336,309522350427347328490185545,2535602258555117275268959970122,30830530399283615339979525578433355,30830500677841897176270915827016524,30505982130228542017157719531496271,3783299521305176830838654837584,301054408372735064688075602,309522350427347330101257043,116242686804,301054408678979835053253462,113020543831,20528274693979708235415436524561244,301058836167914263832044381,308313424553731295431009119,2228553230422868340097043964779,2505891698054791874441326797676,115168158573,30830530399284500837703067544494959,2466273990020489103136084239217,3733733552221550857218802983794,696978715159736631650144885105955707691891,295010370147111160102134649,2188929472002876404135522214779,24989077518643758166336331831714684,28558900526089675608296515823444861,28558890615315806407566541582214014,4323598591941190527,18256347678913287934654244387070850,1125508632103991030462686182256869025419969172814439303,37783417958417406108553,301056917436033109177443210,1203380024952541197647945583918601238225808,261156462124604322755126162,25962752096817538851017276697518997,2466248598445738116050577990551,4630248034129552280,3367337155091774904431989629849,2846554257901986716,18256377389476297719883186290271135,3723878398533872664338930377632,3723982367187467326339911820193,22717170371062338806881139238249378,4017683700299801507,2139420337929748923379275768742,1911594632919551361721002009513,2139420337929586730020476232620,20528264790463526527589667382436783,261158970269176840963728304,2476164204180790063686679864241,2060181287704392399250813887412,25962752096817538833002884093715381,558584391508918,2535573240645719407059767665591,2505891693922288796991726494649,229723652836803212342010810,696981374102783336584288512231770889921468,1053661210185349227376045365359784155813661285697823679,4630261234711536576,15659604969511309263837104999998403,696978715159825763332973432498943389475780,3387150241382492785279350121413,4486062470865822662,551988664083400,19960119603223666601579153784284105,4630248025539617738,301054408372735060392059851,2047364698541441415170712255066095569478605,205376111140952779020607747143664018387,35274390528624593085396,85080409565408419409273415886410097621,3723878398533872664343494796246,3723869935315049426208776004574,28558900489821458297999871284519903,85080409565408419114035370538346456032,82219102181609616216117009391727182674141669794804,3773395996563116707419159274485,19960169131705718057456368527975417,261158970233148043407827962,464033369695227,32470161110855148250108,3367343204000643734258934490110,3367337155829680722565669725183]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 47491171164659973116796074873404385850586454469262639532552582019936025598753538287220568856253692250992992921354724574290595399129458654841846000202441242988967424898736104122026063274663302838149415503013300233059142450269925603100144632124963637950994555580947726829696937893326339394082705262494746281701885925990080541332954398420901859890942443257633242502276934814315103784846119832164475110230711798437363575177905714599286394343188185008567825039410486581468364953327500089782522839471148103725258203934699495612196067673480660499555202209359362738818870379512267969743393987932739584100288854020167704870010724258198355905905923585583304499152003548377384545558898347175004460342551788617232758768042046090505727638059368320687429222810804110008279165479659241150633561402342513953601457692298952716501272006893070645693499572947717491285553062526647875479951394572687562521319777951133006237752452940486713210901500828241043541843524762782591206247701214685996239059402360859402924694458769746498878562155015161241682220924468078495810548573760416769044871788672567315342260453470839447286989749386634960577301770511692333533036767698301529610003685806389974207198845223344277376012432904658449483421322276522960336103614628736004836934767009410112158086911994662634160902330581495290420886223653972200074948645770404656647695468371586770051120296963073117971728164710822928155856227227923809150876413823821496457205875081459168884453417014865745592881012988929320401685513729409904836611106540288174798021010904446673012140893209717615949049171797081281516873099420527021917160523665578497856176572163303335091876538755391224618548365958649347502403866373556443277117437750285638697990700906650422976586508040156340116543569738614186075434905146988570111230604049268646547591878207649518047925988212826257230124580389736655510665792326734444732295432148676949887652676302340092298721078412622356459352359509966713342425410556916890785565129030413928202768133546491608662814708243717569916752760084035452602853969432951841361596036836109803888989143367584513789237646358789998453875662821683848946310744225062891330273674530101842691194943553421504985108917141182932536996578247329901531659868131770203241968865106307959838721115131381378101578774126359667770667317388617025130235427506225039147216574431471069226283404517100613648374209209926837069038900293408083583147585793302156859036290781454725012623620833733084817075338652521768595253870815970720907796005532999001232798698375659484434160451681197060916766463097441936784362625661746261110517681501599820024231801486420151160021449572075286848116549566825809979230607310308994809717989159620687770944492582995894658318882244735669752150537545897886402996155921287327603600742813270452787677282235233132499293227665933581810036481743366455939277727925914992930917011011967428869132602187629675286889723363005634932405761529309808329015043092667326740438681307256694453881722402100203453345307020578203700752599113796846856250761153065410836228009926747552234427811559543714225127195501866318262703764282489322242382473653503871391019276284184308522051004786759994245821266450641665541585334016635626431656277420202777174963173073564775482923213839237171107726990217656342075647185993859338782346144020097351978224434052483866972077786948682622617616066455042466188594889742054485539353794065957846343694329067426603436981342146554754428106686580805860592753005710414128)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [301058541290275644221694977,3525793482629348993020049105922,3783299521305050677263940035587,461828554846755164491031556,3060342538067312797524101571589,253902021312825652406756359,3763492480381300654490599138312,464033369760777,261150115777978264850506763,227301668694507496554767372,3763492480381300654490330506253,168831915574386437210405419417130968080,25962752021863695313052498836104209,305890112173789270858408981,253902021276796855387792406,3367337155829698736959615804439,25962742186043669650287302456288280,2505885651211994240328923128862,212689218214041012613627259220384064544,4630248007016653857,301058098586432271554454562,1355834505488527476441525590529696187163686,30992789678532008598214867998975016,80427705743796209186721612236208448553,3179184782133857213492353770538,4630230441943573547,15745023091536398202709564798879574753651926067,2525669720921750189614031709236,3981527350535791669,146892432085930503468685570847589278784,268414002115584923433706561,696962762638974782829834699979537490388036,3783299521305050677263940297797,4630261228268692550,102823142471,168167706273830821572112055185643938893,696981374102783336587683127520880899269711,277818063068330149456789276096889234514,305894244658814945802495060,2535592586410618537690994746453,3733767402735228284338795324503,4238846938763663436497638007896,241813648884704646470444122,2846404714655753307,2069121502376488532259658396730630276260956,189425375231147869802389764286326645858,2900654636356609124,23762162853617411597414,10223433859156518355135774653359208,2535607095586705494855033201790,2525689062996543847984021939384,309521317409670403855230137,27586206572935639493398867787687103,3369037809536083136,2179001774795568617424693634241,80427705783404245519751944290551080132,295011108088938316237153478,309518217924320462598317256,208701534226686264848368706165713478860,3909592909584803021,696978715159895089185427939478009283617999,24989077512599129068293972283925712,10201053662684436758056521301881780821327232719390652540139,3783433712218764044866279122156,37783490024808610931950,33208156686498232378610,4053593749522490611,1742395269847870307938294691155754140345592,2535607091159018465829089355004,4486128434318419198,550797954112266873974414904289248393852791938934547713,30830500685096632955806379701871875,295011108088938300935808265,25475914766627096899847910121710858,25477232093217512236695174521988368,85080734113695608073625505294596220181,1137490388838973866107058302700786323071322379819296031,30992789678531565876357098164430112,2387020436816935488611519833378,4323721752278639907,217135016478368251843263440127790260523809016246091887571700952663754354894136,291385068013400438760285497,16770857370669050256147540917086097514274006330,3119722547176363657377157424445,10304702164991478401066422056658240,11374420037250576941037591464803903777348167003,763324407358723901857627744488205190002624765473760639,571759907122622465482727529496521689511229369373599146,2535609509748473419240485954988,3367337155829698741366789121453,37635573774458804381103,23041728506161468240077075444704689,169492229374503421885751605616643450302,309522645665377284733543871,251480184870609704674928064,37635663831053085713857,20771713134087215055784415351219652,27747901236672262112155390320616901,227318677565578017557153854616320648647,2476109802223597352983478248905,51428270746469863965841418960250176561554328071382629201094109,51227354448087027521153053552368774450617134052628242712929791]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 23653746229980565876614144574949455431284754406660648964918046493620173401467205183970913575799609825395123541716780447273370706439059141011283196641002992471736415490384989984362195535727931995248687585094888147894368202553772205715976957731086909718467064193594079439225213499262027032184356122474642243660549293864371567052139025183883367873240865408407057011330322824806181448972431485593749702948858882472707162227397578609492443358185512480370965606395494189119287112792323348672354137474104186923982681601043533106886682486787732903685234883774225357108331440076920557274035871695518551471137347415566706240824333749459210202585237409961020330882649315522891974478930697540134640301636472267573221941442620893932028403863643861536972209389387884243519406976431305842095547503994389586719250078999368188468486709733317825610990734420538114843481306816103056153791442553878346875631274984865240768366222701920393036710105348519426381165712051671316209153937497215116396476313866336942929484878546006362558635358511694754667415024777946421163125394609685524538352901917037244955159548287280879689718345526653492141054243080986228864041542192014067229108268667027317076567127120780547680679615591890328276798260685588138354429478670923729957909418276239716174852889065848353653195304595589296698661950719123530346892427185770391243560573326485745725241128262797130250975079428019498925443926060819937556713551539079502792663029564060982896603873272498712571471276252596860277008083649787587851029820096671089602037472114285194531532306035099850754984491574365266558869612824820385987259268027620430447594265972945938996806881874344627835841587299914130973233925145824221804162861450897369976680175623350413599194452913247771818035439344530651498464227343245589573946359420475034157622326803106038423937040288061523174015035728820267077799443668229939437127136482191342539647430840793430713449854066631288064994468046153360538583642419715093209897958133855661591758106958128385145237320605403538779683916764946685004803968810358371858204270735494559355422087482103621204874526340872172058237292242844916881537280209362019002925562676158547480727492986556136431906028949070331828547387193729057992192223787820911435400311555581485835141851665338239227816579797934665749616481878751210504946236661403767569816992184276984092263855974841035727394740012498763823622712221988041963418130461604442066366706407879222649688293437391072681713562571883298049306756489517940205409176550701651051299350387815170299414869360790488411149424729921777754659528591889355576844396091389095083423233846649884573020771357576978371833174503251471478941376339534075916982619827013094503476647477095604275144575308424674667719210884409613391733651350533520325964230731118516136977847784374888169061313401564567366627777539044660090769049344099411857724542108886641016626921960639377802018221499312674592514150186802574192990273510353889908944951208429118169132490961769596849115916361055616142850469745681857614227558730172753775673741639954540246947332204266116350349441350904516830391360266370416846)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [763347065630030307131322390836649216286736201791481403,2900667843649480252,4558172851124184637,11374757678450801153642927313953569185716807343,309522645665377276140496560,301058541002001273374516913,35274444571820121532082,37340191303813672117942,82955773623,631622563905409290578813469398817653270201,3367453216250228667713392879290,23041728506161468258095874416715451,50825546362252632117148218709092444605999419772669796146620183,3367345621852282965716307158855,30505942510102213317329964324628299,696975387951878086046353748768245974443882,231612341010565391474010670734257368051290081159543253747225572183011571967999]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 50764427387578801208768180788069531470144070347384271104227848180054711261335280834537209953483197150495269096090430226848311784797519558364028628439138165977669685858374815624767590524788593393207483817466904333639946548136045839323547633930787701533731972626410970085984644951358915315485481449362944345733799740856031701135169209861145825188022996209684799050379151499121435151714173286218439185046443723658120831565398387688172158327726292056167333059727934881225030632123728709808428586464308655147388880999349028914429471823072837687151529075222777486047152568939010035885989107293020104080307258710788389607048582695321189646074107729338957626605138153656924926103352451717389847795950808810277051037488068365126180336743596574017257062044393514437045893585751530441670912279302031035498863656948946631467414152821194787317232070326116271726618935145801018780482227346652580664701852469739781147245943817589842268431917003162430276206843572255146461424191149669943230888261039067235039894076330099732817587984404026465693959020087544562531182307954663394565923474593145743088636247612611973343962264866549385704168464283367699511322194310589983905939805424594106421239562778885318925902830624241115498988480105726198076101874585557170750053885883247971115106739644135660813892221201388807862565089350184276135092282222774227878581372734752976775092677232910543201622877407470269200194556135888989335980431908720058400601488249305249145308244236448947551019253276139229030047385962482841544759594294551178928561406215263115414627570542760064170794014042116127411206819401659282299949679145275241706195230725752546897236688839473302037423211180912934839645538153593630729984613270273761678648669186823277759870049999923973187641071817903425644256840391571862234651930447501433756872497521995134473156783202599001363570816008456046997506024316041888353852685749968023044734634819451962470006374438243194722286172985634470250140751858818569242822746705198405717372983717618073981519979842027912827425675469824481532746939085682331888292417974216849411266731558115178934642409133384616586413891973372717717578308136026197239075157545469913575610631051042969830149889635449000712426710425812128413845491409919001397332451124027825892940689572593508460606316780997474477743686711678385824066796948414795369994619553509694873625421608859214846606870454153239875927094652285441593375842423383373020000144404652944771407275178356476801551780776870192806672443086222449283122805953129714528559475212133563622098002835367197331973560713774780166163191766500536890989661895978162552398517685722790242729683735577057031635897196007002590207160516446363112988479466264972528041569957283162721094375146931832050988262469969678394986765722298388212224063991760272056007813346780529927073870552590781177896157139876245413629)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [6253339161641029668589772994804993444683699312461013755916,1050918904524400044521392013726347172653077,102822357021,696982703330798934589699265315005591988255,114096777426,2436534410725430145578361465061,416360263961302293662229966994912707796758039337470554358149458280,416360263961281329881361446321145095506742342440932411248382224806,18733644194633106411679046253890978254909221293,3729330174547208623,27941464329183337755585054582172635948800466656762327809320970231577225692,125837714835319358240735927467513102167117665038933247944314569503433643803887777685613055]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 746823703744139084742262706891818491072156650005024905012261725412223397483550557434545104386611737037952530834967075261046184920135389870543427098916410819128850312735042864548109286130760219753856186956461432873088012097325727357582429319926622865764262565281430306429971462042464583146525678182972899717836101113226288773059023918886691494032383212256742336246664149953360093065723136583871767658328698225781206806176953299642601047390842212834096876964568925775344083347709692011614406378384924726714270333671257895350965034928886939881192094672480182256472780005982760682899396035179010302709554045959163474733306688435394539394375644875279668491890518235888900147221667136592074370846314358109369512804624736265879963914660306720707813948243722701643100087694036203618391807986616825051301874614647076233349443213006045420400858534566562948584688300631372788236659244412778842641576884833827944957944765344328442179758362213856646951261357765240274262185069827069588954202505149295338789869324093840586389079134666062181892455758868678652377716333240060608036074621914061912251344411656736702762274460548581724490069364544586630656574164316691503922221957364551645142244729675772976629689351144946178256117823634598130004787054931649050542124686535385885685879717933323153533032100701729220422040347800513615287875805942170220576636102422480231274753753091714035790916859685467850022747815767435687956636286152952650576563081983985859324370116648570895507442942285152952828359474100364260899262424317970268333699731597052117936313536123215986756685462826567898501568770108475155141980535245321360982522123639509681520168346591599521931793427804704545327573762882760474980338052806329622408503691958681215023775000742057140350658677417193278624873707017050840487615647507420269597518407710509251441725602897401463954806062747718747365672430956243490964031583992155490070925441231560121361934272303485796371919694473970939197130772616092125330189870105477151369369799171497801545345392683935627148885834573033816949827277900415052852856549801834552795157649261970971580952964253770304871558872460400297276539925470992052578895338806663858662644847883126359850374867490655724847811033543213713938297715263714898994932055241071288479231370525994946160453797350228981775242661812203866165984189345008814085088878030745291310749248670717637041511197132370789018175712394257269041151204174665597129032694681189146751777820212949962785257587670894718708867396071797211190710014032067068781111788274668684325415553308266079915936913279328626142620223212481311245109550704235657674527003351867082585563276653052202349694195726621310153605907448213049606183230493446237556497469514415732321921927764347989980325869447847705385369404058983639948968350027408730742787346114470988788467972114520764)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [10299118392886800373084010324998935107471047885726455310878,472846642588192,1851340786573205404646491160354512563743266,1916598574063458259509621684160089956559400,4558164054496520745,4486062439458417194,15165900697084577683212991300057834766845225519,302259497341730127272028720,2505891693479566939222697257521,302259497341730100159818295,22717170354137377332263135310555721,22717170354137377278219939782109770,186110175490105579411574844420644285030,301058983327531287866419816,5709649635920062161694806778472223415649053296,115706866289,12489468230074614684549103394635011351605029490,3387157494051966750919270115955,128285999087451177309632143056010095220,3152895787706755702,302259497341747719458073346,6204251408000012187378680067948343453644340854104590297978,58441194949686898076539,512428528085886,696982702843813091484814840602585442429834,163513948826715592325604758328233831311,23041728512206245416510369722674066,2535609513438380744113234324372,33207039987321870986135,233954513109726622583165178580992699289,44215688136765848354544851253781921725171383282586,30992789678531565876357098969738139,696978715159895100070040429053114183592860,4594223630059449246,3451289536271081566087061532652783426887160147692174048421716553018271,265991427100954327112657825,19797890041791246993900453969013668,3723995678507222218809292893098,2079954478262363281442927651755,3723877190198438995841274096556,261155133526670056931208109,3733781919438559667073520118702,637609324492675843687066028746554709866595155234433968,2535609513438380717723344645041,22828686663135774653767825214074750289524238837073959749527220576446356962305940827070,25475964356764217491943253638818753,3477168185889270722,343782945527311600986938819547988845480396456084181840256441145881499630742523,1125519228213890919535491662797967988045112220917181437,29856974738309073029412799524645887]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 478023705776863485647303648930400485094429699139026878452165701253499102639553427513029864919945206829294208344194521876063660498116636942064806364745680270945853184550381432896489256201462165838525002123919337746695650098912470456703982520360680599047209025107371195298529176284668408997795547400631707703785430382183414904851960661345023425701935796001924561007153119292689056503603624187881078167739709076131923888070009211487747117750239919541994478459587042196798679227254042470494511509028264739547349670940038031143906860851213078566722664372170795712902441504261789209300451753435146500823062161424086713477766207276318479028034766938526160137417109964462570449236812389263881972641501067088362705942424238692252093719928568468997934967066430821470084542394336540410043043349631383874156724380946957687956356923077870142326724609512158430616340957908106160843087026714349890452545812402427621174212220668183115077854611872149141265164534852966959078884552545358857618142064468858007739578712904791890486054028144416788815623108471112171131114714123767517883278476954554008178360952463083766327470943202406821430370233377760843213360024373780260696257898607392699439276363951624636801338824881401476232296627876118600461877247649076499836279331181998524408990585790560599639641239603903784408497796461978878379166026454877654891122933973602327256584348817040758340291440019004954913324190532033850432303417295502772631007293642908512628131983178762631918383320320947767744789317194703492349854697622054842326347112517438991416440464039021885818131803822743489078431402074859228236065458369953515503797427509947693721280867926243599796809125601061807571028327874726497788768052817204521365786953153540090546443512634404752973021882220721221385081789846718278301996580743322163054931101215267987172570496880410681121066590814994264998957413599685325204654330962258422146613754692333867428057495683981630330581202353645905327718327688834069114138150113491074751178907067774054843406593772602101569767478200438748954840288752664005191438752945635984546156410836375584287876801407617226327234081850773873575478215938654051583581391101717283913760512065974312588901062959085548234513212139762659229399170403751789591433141221239247943844485389862584656953092851850845229530512312268529043440970586112631330714517073669326253717652876627748261969312330612721791872303007622112117605012996830779091135123112791033555372202873425512059803296226696255181455432760018587157473140253818202085315752276212068264709810046914310485794009360166782521862684087251993946962590999548479339145484229555766979122618462305078089946423071394212269738151914391490135426368817125583569688452151524209205312925187226894669560826932150249584967442417799384530672112110145307467632596632837803542749625139157102816683638407415547486899313855422787860878037464516628810217885176040510064357357806583720338289879713912887914985998531682088200432528332393667229060936602489853)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [3302963748040808971619362392721556374169941597510373473485455201053989,370281314855596771556918333653439541868280539222813981310001261870,18256347675286510475810356862954800,5397411971243194900738650048891019547103505848,5397411969249352907061276239535308956682988985,571760640504945397914412367086399045806402579919711678,3302963749447370185877916597790665512134191245886551391799396792708594,421300393734365848032279592828149695327358980523795357992634592763,10750135343796111671694389979842320343907839487]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 6001277315053871114655411965134192353344438064525764302760272766520406575429083887725952181801672614620718092945957164357048842806768662539853616007979798149905725501141990980149810619475016043025221993517800981417267079971570855333786567983004619519522457482496644341246973109764623817959102609778878259726272622339047682060278590550157120613516922822482604702942731272986406929919148032099168843440383365766556613588123778958468171672290218563798404505202265529151829875051191483945749049685146726607240209877989173092865515748866912365546316279907984849647981458303564531713405081870650451196042238913055047868109401173245187808339438574074080397673095792102434789558175003312004314217315578536767546787308746119115473769275922929510096189042960026670426340114472880367641775493665366661272752037103174112471431351698933819331059875596967449018802519892860427390207069403439102431608992335921284583775858924727469326788390749093393539514027242274753620125807614032375695714955732662329544867756280891392176106244021581596039036581251932884540597586490738385369608848435036302131864566293457533541441633814250757919535313727830475959680766106653730788917557375337788455205047811652916086096510417221141941457818398965801899022080016889164508906275664407274617293594082780172357760230977928210044802094167434864422675916760768049080462128086405679840408834435407411100936554957347096153523652648074490957148159933177715711474440595940620023285298075757127045556121851647476615160140258642832717587290410773309370384057894890242900372740912376434607332814749048852893301833953097010321006289636226188504096162588517344475568658093631508149996787843072265940504245992384610682273153562202001816325815163313490053141768227345168206883001916081795821865891118081901382767609771959865029924128143796120849139677440928594599263807825049385912986542224122372900764437799276995068364676434662463197586806924176608603585506770561367402452784144434638266831352578498510110124597407846729076610686939542515136660879541309936720323975853574735659602255671828560257903622170258471691571715812694644652717158058686369708772425608884714964892856895780653649751765703900477472173486628160282594056697027777186451469483291471372626778059459356702709736479504592933866070042049565731966290755102122231054258122681495562440527030972550829878891450043873857762882688011320867957153840990904952178391138913943476640371997633233392008746047121602733999155918981924972774947996109932521908333992270417241388423466496451924886225484716053698462821785304107525774114281759536666451926788692121308310442538717850346129603737129187201491096561133096642525307627418957682723099276462905255483512120626157572490181149115971706509374556350488222598218566835422894077)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [49217995226991310292705554047339121160304982613460889201192503,4110191854149645906175587266104,3050424501049698372588841578046,403193817095732106255742746409200122951206052025155340964377046712,3050428136091370625695794998989,811318243473650799548487119374744941145817,85080409565396324542186084122766225116,696978715159895089184099233395771970301661,2525689064472805861821340200671,2864621454982065896,3302963748040907051333612434199158582325580027034430389746539273039611,1388501613037614603097899950137735268970247,696981374102832885625458337764288428257039,696981374021653717518251031100181190553363,2535609509748563508813944893204,1039987993719953361225076880866102844862229,105019397459191629877923973835258474262,1388501613280131897320932084925565281906457,85080734133502651802055275002784919323,5709649635920062280552764076766525960737664801,3302963748643901172727887876592675171897019821405785130047834014789601,230706610872189133595417191647053300779617214090713427264943477247874521542654,1388501613037614603097899013353827328208895]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 730585041895110102518149254188592493522145629174712433272800069175858792163142777268980461887583249721310542883757607362444781890168069127213987513654050181840349170965088288283592141621016064525250305163677460433022016899812378041945472437652903139870042897264079485942486699814681095776470607157305438499721201344905719113450663843140057343543386054579840326025908170253838114464719593939190344497566980140564660337420467253416437556959171252067274952974337413471707189192722720347352005778446754166121785374407491299320720916272627051450694904320264019808857397103777676031211123608636110890779743767829863087973941751810090535364219346808894943822803169198657418298100955395605906240645025622417041273839351140761729444577432784242827026645379059622720745797031994361184411871987511670995017542277205035436554313661651121626503965042197567816723929306221410687870605868396735670597443851860174559388249625026646067906117521760265639129032040485758045953722591103592338140642451486207768935528514989918427344902881416794392392455269158028873882305429474735458805219531015503498032873858434910854039680743036918934209663679557409378612856566014268762712675787381127557273555777075476673378392188149647697409812317916806922436898593536498299141877829809235465009635566627182178133719587761338074587118978845291104906907458573850322122044898391614700813502290593751304223769440211397961833972977536899670682298749699649968699491082575106085628291766487684822195874782848881117372348980092174247517016366725849743651914009017151085793370652384843298229912809552138964297367105887054497764247164030109597387230040052597043510486035464825287849165044837055875692072197391409749684906986054149866291900825254823830468880029404298666341957105551586144876228900461421710195760174736143734994390323743927731528275009018727799512271137959499012697503669117380779784927714599199499287556149695380396394558899276677661164144850551314016741784598276855061042503334436516015035814737356198597605918888743356827614211454413390962001408653948625165300070284015908810888027859635913004417899943223258555557079862348075408455207528067610059975689797818216562588609922023558169694043108583689543035983583265175887827856326993230082179559799882450054448601250533059090113505725478655234709074766070705333398506057017264781296305086593386259442770038878555852109180322260769673016224416552839155055861180015826713475434763473166608944256779485563531045331223723278060396405654281149566748512942896648225529311033833041740218563178353596823998907981113852218603682661714689182868065166996327075305977431755750857324622016054665134166415407502159076268194543089067361307354270096137304472000915971680891759508550714412508826886208646581120083720126655636647704375587434048439151263242100975158886229011720369451004911055683600)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [6008056057981935898564272804481430000226831544435211677820,696978715159776246944607985985818578268286,230707494349641414916213755245038055856613285277634948269146498338152383951030,308313424265465716647801021,77102688326059419759988004473973387457,4341964877123039428,265995560126508718927524244,3437809561731836819383820787155035003509361855928248818391350472258026,169497097697633707674127224990917898734,10036386238300503767513685159306616903476097525,3437809561731836831368137246251475633510669330646387523434648149864955,1393964742534457089777705930853170153927167]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 8635987665268296103959281563728671184004437218011854535515553587291686612409866464661208891742061365295140913073086710778850153833993984298488149974636689068718987292657091624998740212129218182309553533583035737015236693281195339930878422038984814832695555078842422648348283637377391123914043796828286411524462264537855840381438951702049342595326630554100293561758811185279033207485202495562874052292463199881481755279996531120663323681163873724107551192218923321276222608777884692499015899378692646230222813809437456179892011405818613656519289759593094387909474333259043078173426773899091126796616337325734648926874275561073421517018240919036022342388000146211691499230227111519486737531280137531147205039530558480529373518212158809333799498432713075972884847039105225446194899014826339016773324081290101251169946188241282976791864655366255286279643661236108158752612416118919672010887121561659237428524616087031367609600109460581706302665852658471790391822511566590726651724519478790314654816625145601555635900261035907128861916709573434095332308950101501019708069853008917312709610812230649940367776699546470219955246142929938658723954667485553225776188508821148294103952036239175064917318835964932518172810909235836296294432592029166059946090988133505126931037161057212562541943082895553062912526799303934440478714268176849337688443327973853912763459227979748196350467441495488940122399819995414053025460140728298182519491500472793873529906531507834735326368236237651624200752911238807576927490113955485632508823944471821988655431055060991699801244396487617237707815218014617125661820670426265033631070592377902539900151081043399194676288251165214581186855874977468536499889229613093949310837658261622188522019606971359623804139719952928337687028718791160996704261464298573381330892615900193934881230258458308475318766194736474643156371099316912690722555910823764598623099450722562567956282536282041513006829969180406435033723496178310460192661305346537093326941893552388492972880803674336499818424924837687353143809054089501202013229153876493021412397846719248491758135340271127144938023990254170676616685247790056423073124536528013367485127409771873881635289440747698194582190798743897802079117662152708936232711041893477677011810891836235744716667854623065463601431431754937659730429083326731967099379780649002221278372589894625035204647575472032352945941788852310986180559718741006962347142988710681058575713817399239824341362439379352034520175334154975311490492271810755243266877205058942270715771331698621830019832886952729957480439094556401551560102052366305220277267953573696556257326701231836369991025618791867410955791407770423632705486301395058874899957427015014541173688650643309775736173172203544323036094568973250205593516516497951843541690386926038271776591494277)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308313424697795897380844051,51227354376243623928800474011787167388595487669243338287395805,2535607095586705459666366149599,3377255186353266526451082474465,309522645665377284733547490,35274444560822589338596,2476109802223597047312802493414,631625224633337783838457141342288332076008,3723878398533872664346716025833,37635916076618324095981,37635916048028336600048,37635663806857926161394,2228553225847157128276899804147,25475914770253874358691797645833205,2228553225847193157073919128567,83568625444977678877493418491530530754016107887676187327902719]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 2935975884794172804928267078188218160243097470609594665508036758220372121694277890346346584421527453100015481556030501963058788216515664626856672834020410453950929863735826311623363063478263827907226208322303408120293778250846479673315419421995707175744210318093552235834203744172903767505976930467392864254219472132707192912177617001652402183506062575768558560872889852098133557476253241763414390902982037670588262395099555512492580545338035785811136108493104822008497626172894965845422967462047675701298003388502575708803489939051913547133229836734567116157513025192593690614864232779074127995213792792091514575126665793105965760502835393468998328053916175869625744149198771685015124133672784701478677929879517962441896713520996704713879523669024179300500984986616583430002472469232675412436746476690261738595688437723881392634049500301579334416598208583419716252337464125884123462235558697562897332830419042597459832206188773725278026222951320101243860758568676214839562996667294166267854099094944630534347662881723425078543003069996975163290789790298753760848482407369594092769895437835593570105624827380169794608611233889187528201255037533617091513279341962106878147449024972405206270722606215633267675494124686441046025793177341415717075148150035805467804607393107963842412205186090954551146048119723862175791232200156254018957579789508614404831847838049400337826444259897463625145831226634125264035111964514201532816144230366498343859927568577884685650402046258012432144472007092165992149719021061826886051517575957056966637626249811544472008236135660217412240566700527391950930154410766844302678534157354951739803169459862265449727268527879441343425534547438454726626727302539814076851488017407678707233634744792427205733576663294831419369829986142819895759049220162599118262676241455082130108721135865076991407303781091111292278237318987134884944826926084047211385897576902092369021089190989521335982329264291338181975886085634622852156202864208585836318065813888431009208621479764729252099019397285509591278773673435334823719228049991916375203561113996883347596328446762127693391288448752863504877864840981866092540216545010392495831344442618410264923949228661632423795339117654223382578972196052709036239893377183683634563282813326505536246018052659254417624302353011421246753952124445644281596465146416515160532469455119974683751344455994300782756615106605120303802949609170594348123279716165156214883142596534347993074947255893797617857842190318034786831167126917617154839049783542809345812831978359111969990592020024637132219762286291694093089229187420313763708841488630452773442543230202466104091986308841771534109771082298052913722583365013074451940150456490696469768165130200531628424818126616526951430523816310369444788473162515735082945131856027698965556966434217973423873558288554879331209828778232)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1245246174432929026061022747732959476967912064137606145,1388501613280131897320932553352704697349128,2535592584787088904004961874953,11374605215990840502853080362509074617657340942,1529994602086104729265390968916284338385955,3289483775310325816902824637140988467598597663166816079986622393136209,275160580959274943604685319674408875249,137392573279148135108542838493110195449309679072509,169494825839859850747184156176257070376,3451292826074526781696164640894608440114689609721300881695591664891237,146889511369394916912506330647872025958,20771713129248412454085742837118312,2525686645587860679074663118188,127330230831246335322072680489576024218859852787805110438567140313410721831821192810902903,3377386961038708142478320350587,27585225980556744479288766868108668,170161873994446093104884662605880505729,27666078287756978340774833254184323,35569538438201992590724,308310620360366526753682822,3763492480381300689676313408903,4594197233455871368,309522645683371894986716554,5709671412660369955034311818230809626464105873,295011108016880720856888726,295010370147117771401082263,2535609512847940792173610349978,250569863037253999955964889059222500763,3773381483992360453135567304092,37635699906023689303454,2254131430197807832945648136591569952880033,3437796393878679619480064372327568108980834299745725872064966263485861,957903260520711058492333332865914215465435049691461033,22717160465124173262914251029001643,5709671412660369945128371881421107092804744620,139266049435830238636962399115817649745310132828251921362838261198521230672659232944731583,9318321263176219998173639959469907978578020518728140469701,275160580959274942571667651546674279879,186110175173188093503629054150590838218,113745582675872997565605598403430877112099388798563774969999044466925258318035351837817919926566303210,2371653599921205807745805421374376924435391496110390669545157472755423541374367231]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 5048414520110616408260287129118821187935680758751632615004484428060507388616185397543636252686269004675672323293353253427147695512006619587429376169060898514267501812046277933512132918761793503712835564487265311311526362888206647172133435625282790935566550238320167817948794059339777073671805976129831474558506362877587327653763109298868291648031585459226162320528644046016406565947281627900956972648294430996605547841576701569419027155444040436578629277151482036235181291239248195971760010775315423963702686238876610097139442900745414672635924875984384419331362272841329344121344043183368938038136179626194876392501186557660802065259821412076469418090031123940783694886140758219993052672736671281133023653330502922399198602323295358394579174808461702760113711094740286532749909647342053935441551635368060307143684840941894112432307051121485397559116483677976535437423662715100790774960221382771043892351157053480366313108971959518852796540454310650369624528734277194770970603110360251055655896782834059746318699475744441343380252172941040354580086484341663873177725410112025343395257569975409119799563510782666164845302856088497437751485970583062057846625089144111935678042394951127748721638224602954967773106526845846978797730491130592391889968043172090267240912112491300150335853158093204468367202786755360709943443807158914261823639034899821501823022818763110721647466777797349639433329014338785745621183692830310836203126414059970878716719804399572505195318677740391128211382736177979463955027842925402971777622467453768967425156641322815152840524064137632531753056916393611875752332081319731923293439797333861033218407176450256968533580566488306774918271289847711993480101034460887296993052832631169720681538720432123756316989640594858782989118761174938096050634776293989873402017968413822881692264697504019008143956329850352873590460779258474868096286321723546162273298772737270103045001077044857278534201514478212384592106291642280056392395071839389923617930426756394148197656011493994548479641056910354656965554424875598276756676241906018448228298270820769992616294382146024036479109000154342110494012196820615097440784371219363389761001496031171413099960726413615041466452108220538777155492151077105358648503702300605657328380934108222957395376574369390443947289781880214632931122815332530291588193594647966100301010598016604738648966758719111825677411981143779860564028457594122629339244165863607689294686917980332326710826632476326446413283524511062051765850216489530047013542273524479953796565761362556439562903478263558969688984044822395395749852919216223423957499600279454317983785386688748517235056539907196694835160434149298411381563557692941349208251689302683542748312272844877637112730279313819225685862541926082297022442455050296706563484964756809698597955016931614849479307324118720887679273007681414876714880357863425347759722549124966064738974177625252466027959937110618470667657866736649634524)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [3367337155829680722567013480026,33207904783986798933597,309521760077484977357633298,421300393342020040940493595476148208738684840002354145533050140613,3033356054449608132824373568203839351941404056455072412265178361935816,2525669720331399946787579738060,45200429436982660332930809962294697075674635670764565503064014,28883389355891336869634971273410514,308309292032646025866491860,3621195402294605781,261151591571659518334744534,20690543876752105810274801710053338,3050424501049752422387882276828,265987294813891301225674717,51226667791294148821484741466479463104458400157700515806230506,2047343430893508856515712272018072604030957,3405101791461586926,332092512810991,3437763482783197010497228499996430089106746911313824369875010254714869,37192617700917553018871,85080409565402373451433240510618974201,33589859136397576519047657537026044,3723878398533872701730648799230,2525695109101831875173615351807]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2604700628062120083841406769319164188148253767213907196999791242875480407694351493716760573232437423331159635406435090305727232019779333682572317758411788643080187333141595072927980742668916070322420004819861956719553165562098915189467047577454943479819113114607320354207446701263094986813877898901819322954921185849582234809871869715560365221433662106438030023220172895098888377534909626958518348301572856979626174196196604747581257044965414393156421181421057034757769142276642999102461290703468834056408852889535519293376483124129356836040643233540811639846485059384634914429416651325993174803203091703999815987566488955342182254453504099079138662430273398693002381948083453645956647714507606790025435608042752978412998885367228594849888275983344393595706154901428110490830162284497752924119238047897010515576905728940711147729063421351150030728923358790455320769518353240297774098072737204115123564385291107303206010117312960612197472591810992832462993334203115676628084995789297548610366283989727610092800094648218475540401752801694725647572466606745717469282754923899271642700591657650591688937286187129487738477676783247938860417266025008511616934574372104534768515281936752715372726564014146317256621466631290606612008541079074052777975612645076365201504945369350449030629814656814730118969628579052329720472438885270189640675247191724610493733353880644764134446423555642807593998994563015708231383680392184472802160709573452427458145446685028568212127921143358829968526180475686537380458609539520820830006051840781209362317057870049058197513252447781586222568233364423063500819072566631134160806474676993369978559094662720091254140919454222839511275904965279692395662400358687381857299498750922592581551327810297164199009603140271334742072081197941073935027918260073717431625750094197884529900865241871217635972691918001563546326234275393410432579575322880463343510762690302191693653470145270116987685404586177909351631045633993690310465158856777482750250883977828506722767412212360427171081292874708763742890415187497957292688276811084484487388853169209518226797844824338934890616697853063439649041103329297890843546672706230186994737288138385797228114571876640741818142737116764669601064534216329793678936825080123725054231576049232507834332766727550969323667388485917082102678124617503303182434359580354466070561168244335030505697945464449933084914379678110914284586293938215861120069876456542330991951693164514388198444029424668300511138386423469573047974363496164916180058870510363811506094429663489516013321394782443206276520161027504380106597469953974584958902698855792777425196629656443239098112790065300196507889071500498543915142674014895248669005972302584793704435743319080032975851613316724432385207792827788221723183325042160889062229952771140641192911097059486567056458786232526833181771921984508410464063038464452569218916)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [696981373615767782922593417164850371115158,419648862546344523408244418707792468601482748656602947690967775563,3119749143249679667988829714764,1388480343036021192785715721248767862258001,30506893262560675186564740404754771,35434117460,464029343234389,464016995137878,3801475731665140055,36011575443127452580186,295006827147071980487457116,3909313615108520287,3909335605877946722,3909313611885721957,295010368921859365391841640,3909388382436473195,3909388382434507118,3909388385120893297,481642735679858,3909335605878339957,4017487970317318519,4017421996933462394,2720464469087762813,543190959208831,3909313615106947457,3909335605876373892,3549128999011891590,3693384937729833351,30108635386924524419466,550782973051369319459782127011579465879183572655847820,327677014587790,4512065004359212230178432891584114265710610136438931896721,538792912632211,464029343168916,538793987553685,4197618765567113624,3909388381899209113,3909388382436080027,3909388378676410781,295010370038993982719670686,295010370147111172987042207,261158675986180504375540128,309521317409705596817258913,253900693057180352771144098,3404994012745972133,3404994012746496424,551988125055402,309521021829217316309449133,309521021829358071515527598,20284846005062992234076530401065393,393660598139314,2792522055609629108,2792522055609694647,3404848873453009337,3404862071351163324,26861179837974454254015,26861179837989486639555,26861179837989486836166,340889142704583,2792563859868563912,2720464469087959498,2720363298985621965,297428516934245598341315022,3188794843964258768,3404994014356584915,4629973125887441366,4629964329794419161,4629973128034925019,2900529283439933918,2900529283439540705,2900529283439999460,2900458905568950759,2900458905568557545,1584749446703605406305039694317,2900458905031948784,3404862067592542706,3188689285478365684,297431763849446150641564149,26612115992504192394536138495113719,3441027209422125560,4629977526081436155,3404994014357567998,2900667846871759359]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 400129708555526624317488985549076829844564249902891385380703647792446052978575600299443269129682513599502426083412102950257356833067752720458368174008990570631062737817779805551488362676639145413189842331576596252783961428486783393048298167069814536243665533724516740295016879110328182946781588254470641601043499819839340336837934695998659871206261166723199321948988218794853546274934429198810978512788434238854975158980626632827883515259173953293520345137749230729013664905735410734473315737293448951646080798623286238720359999173191372569093578579785428490673046804805377707083902583022462887289742668433492617553068859955684063785998439647616762482540465042105714057346784053396941376123786594816818799245262239880902626720408550389037110272145296159136468157061381771478286847293403051446150828338815805338814486405648851168301987012317021458484336633522796862108376072926264095205412380486015503405271537962064317707241773335340434105288326015463817457616708890351795702340269251889034451279002769567116678710522538423012200538311087197618888776938890089583210465294381434101675261745560315524637660743833343490453453886764813473135610047906551560896964063123072935832453139093025856469647107585963819875177241258765605907050402032950202968819589804390531824246403710425195608316592258213208706517533400646970906743750203778461692134929459993365048441075744714680219529752559443154832652620820230130963772142779271036236228124382405481095458171504109459845033546932335426657172832302013478839835424652758981397446084818360172171418906253072664023611501936053132148802923057289116447127603226955557257780733129343724277062553546788075440037137884368651158653970031766351895896935800938355013600132981977263834408069026749942823605862692810540270944215156891239064893258404440153484031590660154696481231276404868882489024218098674358253663621351286395073270928282772556508619204293334169872716591294726574892012791068826899576837916472716114329300457067295882607171229981351394062142786419539064970379380125535272179303740910088890238238794639276263205602767047283826883279635758007387218450077899032689362684457811879014193895616953024884776671076228945490221521763382573374357742762061306323447761633748517165608817657159372919657228004404044191599266760172228590006186641287094686864811225474272419512642389617831526711484849166132560717648573234301051705778928077094350757777745208113773658722616511293291347489075875147665436007195220245581267330711533442846863584528520041809634678303729475853759843422190942886923504226980712603563643029047122410100655651795563748482791309061349882449060008980546580759384269933166257576391156953657016255365569824449342368884762610935024403983814233790825096927132647210639990780998123883269730304771490189033781222551289508657766747745391679200827002944488028956021198515867455026765850525292822486868553706052364215871511489816746652064500834160196359144190870848865157345754423901778202673199548224382150055119948998422687011900477191440926137131707116840577042288189449329212630112633888542587587151292337854967928804236607980)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2900529274313128449,2900384138241260036,2900458905568819718,2900529274312997385,2900659049165961738,4017487970315483661,2792522048093436432,3441091004450421265,2720464454055377428,2792359320372525591,1862040760768021310176846821915,3441027207811512860,3440890868369668639,4629977527156750882,4629977527157013028,4629977526083009063,4629977526082484778,4629977527155178029,4629977527156226608,4629977523933952562,4629977523935001140,4017487967631129142,543192569821751,543192570935864,551988661926458,3441027209423043133,222465965343991384744147518,261155133346521670568655423,261155133526670053709986368,37783111678449780800065,309521317409705588227324482,229723652944902799149251139,309517479982482315373722180,309521907705524752689805893,309521907705524744099871302,309517775202462693835422279,309517775202445088764475976,309517775130387494726548041,37783219778036588034634,309521907741557939702282827,20771663611648759644268030440979021,309521907741557948292217422,309513052187373504032684623,309513052259448690256656976,309513052259448694551624273,309513052259431098070612562,309512757039468324679858771,3404994008987875926,3404994008987875928,265987294922175630145370713,265991427100947726281357914,212794558642941571084335707,265991427100947728428841564,251482546378114711788468829,268409573888082164520532574,268409573888073368427510367,30108635455098540702305,267204780931709796950391396,267204780931648221076175463,30108635455098540309097,552017923553898,552013628586603,552013628652140,4630252431102327405,552017923619438,552017921391215,285334240503034159461448304,4269929250501966449,4269929247278512755,4269929250499738229,4305958048057801335,4233759698275678840,4630221644776749689,4269863279804299899,4269685155697146493,4269863279802071679,4269863276580846209,4269788517574785666,4269828108046449283,4269801711714318980,3188794838594632327,2540322667446680200,2540322671741647498,3188794843963341452,2468265085219912334,3765255598414248593,3765220414042159763,1584734938414475596268090964630,2900529273775864472,2900529274312735387,3765255604856699550,2139341748600321390945778547362,2900384138240998053,2900458905031686824,24794892297939217595050,24795396701117885364908,280502669871779273676962477,309520136601859309996358318,20284846138062690803795623184710319,280502669871783671723473584,2540322671742040753,3693261792426212018,3693261768534932148,30107626648762680130230,3981522957050460855,3981509762910927544,2540126954376936123,268413411711666180753930940,297427631382417280946879165,297428516826132819005356734,481642737187519,3981663682461055681,3981663689977641667,3981663682459220677,3981663689977248455,3981663689975413449,3945494130235161291,481642735614668,3945494137751354062,3945494137751419600,4017692487531313874,4017692479480085204,4017692479478250198,4017692487533148888,4017692476793895642,268409573888082166668016347,302259497161586142177213148,285334240503047360043432669,285332469507516692287601374,227304030166014491901704927,4143764709392562912,4215875087505734369,3711348761387055842,288967807336567059718847203,4215751927169661668,269622632606972250363509479,269622632606972247679154922,309520136673916904034286315,302267762383909433500449516,3711348761386597101,3441091002302937838,3729294959841917679,4017542958513339120,208706645443425197485101806759327972082,3188924607005866739,2416695927988831702742238640884,32173914188796843178743,32173914026069122267898,267204780931709796948556541,30506893262559937046592414670404351,262351219097215336421571332,538793986374405,3981454772028717831,3981632903649835785,4629973128036498188,4630239236962794253,3981454775249943310,3981454775251778321,262354760872077488655481622,327677014457112,327661982071578,393665163967259,340888605834012,464033908144925,3981632903651670815,3981393199377562401,3981659301863242530,3981632903652064036,3981632896133643046,4017696910007614247,3981632896135478057,4630186444297616170,3909309213839211309,3909335605341076272,3909388385120828211,3909388385120434998,3909388381897636665,233961733657485314798940380381366467387,3981659314748144444,4629946733313407807,4629973121592474433,4629977519638985540,4629964329795468103,4629964325499452234,4629973125888490317,4629973128035973966,3909335605339503440,3909335602118277970,3909388385118862165,4630177661089495894,3765255604858534745,3765464512067812187,3765460114021301085,3765460118317054815,3765460114019466081,32173914188804359437156,4197792511221316453,4197726519855430503,4197862859297274729,4197832094176787306,4197862859295964012,4269924875272469357,4305962474826906478,4197788097068677999,4197814501453871984,4305953663701498737,543207871757170,543220756659059,310712384565024142766685048,194651372802360576362462077,194651372802360576362199938,310712679712929322119510919,310712679784986916157438860,269622631183768794732411792,265991427100934532141824913,265991426992848141084933010,285334240503047353600981907,285334240394947768404556692,2476107382894164710101504375704,2900529273776126873,2900529283439803290,2900379739120745373,2900529272702122912,2900384137167256483,2900458903957945254,4630120473598901159,4017564951967120296,3441104198589954985,3044734649991183274,3296967002833042348,3296966987800656814,2468265085220174767,2468130931916422066,3693384924576103348,402469310053301,402469307628470,309520136673969680592419767,287759176700890805498821560,309519841453954130643532729,302267467199971058545212346,37783183744840985623483,3044796222642994108,2337513710559445538330243382206,288967807336567059718388671,252695900208876776013216706,3044734633616620484,3188920201174727622,3188920188289825736,3765464516362779594,3765464505623526348,3765464512065977294,4305953672291433423,4017666091199183825,4017666091201018835,4017666099254082517,4017666088514829271,4017666099252247513,4017630919443561434,4017630924275399643,4017630922664786908,3585298547746290653,4630120477893868510,3188924613448317919,3188933382429359073,3441152570391804899,3441152553748610021,3441152570390690791,3441152553747692521,3441152552137079787,3729418120178449389,4161763684406017007,4161781306925726704,35274102256442300447729,3441134978205760499,3441134961561648117,3441126189897169910,3441134961562565624,3441134959951035386,4305949251964779516,4305958061211139069,4305826106662468606,4341995662913518591]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 88328189358567726308007921921163729282266049939099864277600260372315378397102085820537883072198652672237425932780155275160618687554206696846614909881815278959255931366289181889545236783634412804694216212074950007317314446927934758326621166814669671365882639262762663490231667247359222093981216149583965937654649577136691260617329302401422114453686107317389798584164228740046774737561183770650057928941850651118273742940455434058454977401908512311848262508665074875221618581835308045131445902061366443808604964500647153948746893023189074891430937107672539022731298397623770858954522518567458243900769481153000476757836794214262427305082650901337106409704818651256698456311047979199227254536617913362811004404104813110227425212713367306656429166379118933242481099357641382189862581116795014727097539993977275061178142038004320633088950984991704608069761015269308964136590127018484111923671187976155144569326528923815310996773115775615299988298533309795966125733312985066150152071498928228800588709163915971369305531230754633169675792149245772277137839776732213263162441321567348614461584302518785324690705743133588881631659482472008266536201511099436468681355111381116410487449872864093930015482073905386883305441456396036300466353632580773456998903367322223396164319762809295831681340205186404453240455199204929413596721940124809583884548788580583159967754050118307324999240780247848227341653031359362316232921371922271280390951715891956504169587705330441032875287731648918589606268278063082941264113976031344673012573248331890414798766048179385757603126996247700861978624700114593467799700701659929973263170057829704266668403692840201696464334330682740287963793090435597211725581468287028822576827369957453240887088264381426711002414754757330475406540412901015372477997745021799872165669575877016023135748971216105851417204666626546444808254857822443482604717269566927788056151537069813950754161911396200166310588504290047615719133876580148875212702626729051689697293606452602666253144245128441940724172347310424362758027054585268058022582067623279239513188932109783089319800502818118909059314810037704516692400098585190917555507887938322336797504138798638764835558328820876862532251210064723469955990211362164523990539574489835274998931210823939408246469840220651268304207119363365474602354573521621939813759450666685467228201547305188237025201595930436533905738260489619907049638693033729110786466588739032096896850201358691612366309192043777309783070223523041157013801366770740396038109329440314132407780766463378744141193590249293836521533563362407674860423316930652953810178456466134901843214826472640147847927668557297194782890995735046579330629505126776279876810486270034562108481403195569919333855430775675315696247160788938144627998568886475481164613043752210914091462957040842606655640425155221810433067751215935983332807773520170358232628154343748386946925142438265037919632115202765269858701970582311147408586857092723838813419933990449138897884706629367949945503898527722249395680356382198615481951469051664116576417868158720320463445996142949712743334066578800290083535340379106716172722203706606365671544864389390103438933610317283441211360360827530331583086129450483388196341344794718429379544391771134766471906760411160742649842063589208691416534824124806603060803876825126886419402671416559425017461308494693837842482697478244082826159904147490832037899040977204100918562108378231558397792782187800484783731790272496868285502384804986748230104035018403321471164277344309355511101031185317622418555267025954431453868181425596955567199210944386951573077464847505337303722571990964575059516331350838547859407764838845534961957046913699609917130178937197954157414999022136101669072360136464259363315977330324015636251317817407765919889514490624937910179985289238143930901509795983053014260799365575349445301840207205746171159951994919770952529398146027999554761834660241149)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [4305896475406646272,2436561007091750084027724610564,297427630913880183925652486,1916636463795692325614072309806430837292039,309521021829217316309974026,309521021829217317921045517,2139411874859382312565744090127,2535586537648440792181857598482,261155132968157723046755347,279293744088092273029692437,1881862307326966142293371599904,30993413601521029019040277572729890,253896560878381844193492005,253896560878381844193557544,295012731402221048802196523,295011993460532464421452845,19960169120815644304629995424496689,214000090081355298722167860,261155133094135344491412535,261155133526670056931212344,280502669439266577239260219,166828499292906827820227497280958905404,261150115507762287208283197,1176138159764676351223178476968319419726916,2060181287704068120257170521158,261158971134057100184599623,261158970233207414619782218,2139414284445511014554293713998,2139414284445529079530338073679,1203318877138182205433531314993798633634897,309521021757291681923480659,6007933303167335759429029374928064263571557482246875561045,43391839239047932851476923866458071863538166430351171231595610,5811884645531126149864828628666341489547330148931629136988,267204928253599367701544031,51427118040398589715041561140555049897755846350331437547928682,1214212565989171578701219768366209109212268,571738715348881167390413556215884902451212966296992877,295010370038774063212280944,19797810808792143845019493331156083,28041321078955369512055,20771623968550035493797628031810681,2535603468218824695829374123130,20771663611648611601989458031819900,166465154312414505398722907508705195892985173322667048335094574397957859622017,261155132914123325489298565,295010368723722972020096136,170161468177813165923924059079623654540,15165900695090572202071140444275536405828615311,2367204931050850553443844570256,25476598186909184560250470242630802,1822458109222024743806205705367,295010370146974803480034457,3723985993964836054261940632731,2139382852079269301783479729311,1891794841418180096408150817955,2079954477524385385892320918694,3451284598551642012140062878694378148169139675020062315429388383337640,34536322565486465268906,34536232504485276040364,11419342826653051267887532238575831983011675317,4269685155697147069,148219307371725046228176305033757539519,126955472542069346786373882226288508096,2179035627816958242905461046468,2139382852079341359376980786375,227316080436573298571631918611824426185,265991427100947724402310346,12982049528298380028404998834240722,19960030464274294592935722260118744,186104982232517322365671068917446622426,208701371739604289151116393565360372956,1916577303738237712725997696316850756926685,23761694406671751462111,1465838286044301806773513764074,2535567196014765604528758209774,20320898246396164584987169339605351507874078541597106993240114254716517618,4449939106989620467,298632867258570470497598710,12489457272583550074175723276909843560140520695,309521021757291681923480824,2535603467923100116571523136763,2535603467923172352289665989885,35124870803259837332737,2198842661361722366229431205125,163513948826649093879038051512514002184,1245246168678792310394186637842891698375806917010046218,9946829340583293572720397065254828850918604044,2535523666421370264075031690512,295012729672812405223931159,284125609867331494414269722,309517479982480116350467355,550782973051282199198238963522485454484587678332796188,35273453658931121896734,30844685631846404898080,309516889110125431720787234,421292558513467791800851263399587643240847039677214325279033834789,43391839209107974792402996054673988013035213042123573261942056,32617572777710674951467,43391839239045009179152664905913965266658075017880261789924654,1039986664816476081606465686439533661011248,43391839239045009179152675539981320461228878293424111048113465,5174255728936292155137239345786455383362742460064496794938,332092513107259,340888605998396,297428516934113639766048061,2060145016977928338897092754750,13738544073474069125600190647202798552849464640,233958488471912458624851263858265603396,85080734083956028188793194526219582790,28558900509164714169729300489092423,28558890615315806407566541313326408,696981374021653712680776126593859327245647,285332469507463889959435600,15879981800516015475851547305495200095736577362,3723878399419406515654096600403,2297877871589615669211180842324,28558900509164714133691718383451477,3367337155829680722555200912727,355470166680874543420795207071933306521976572673763840950855449944,41182299398251863163532798177704889434567183925663437020380506,27747831922914379166236754385321309,28558900489821163078004112544546143,4215789310565006690,3723878398829110705291095981411,2535530924107241687664913038693,1393954103679779698685740509165739033640298,10304702164991478653268008168602988,1862040760769246302469631130990,3783299521305050677263134080367,19148912316904749350100104012774768,1214212565583473854519653259819621440044401,295012730825764712262679923,253228318989209752806616308317693295993,227304325025605711818472827,139582773647307166123072249124260756808947792231808,215211524946524076824804737,2535528504486444589916928032130,2535528504485831964019036929411,2179001769039679858728206482821,267203747914057069894876551,67265336472957658560341252756503251458379122461070913723518578005746572027673233945728397594430193046,215211524946524076824608152,3763492480381300654491941322138,2750217362619503157584349083971757006251422388854131775787601794350496,189990833758070573273286565779587449601239872428114413851100802323907430217465817756777891,128623563351684304423847698988058668094094846770599,2535586537500866839592181185960,2416686253778423729694073830826,5709649634590590866137211279969311724025724331,85080896402660028639841881043818790318,28883300220580992939543570423102895,1366659066207492733503746379583384257019313,297427631382437072156179891,2079918205322091903617055210933,1214212565989171578701367990889923564486071,696978715159895100069745281147934830771640,5709649634589617270856109522992693976970608058,80753496706205384681966236418024308999309815823827,2476107376105762890976389381588,2476175091301586310109243391445,166173459780890634394043350048433978842,27609964770654769307586436860419334695233858945173234167958063730800508415]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 87131106778261729756013719208579786942933349260768645846316245060098453592008113448203145525461805551589556506482830372775800757268179119086909301145237863079006907874245267649043399190325617567533820944610374016784004912710986557744627768775496147842172175372507383330240945291389748489112662438991756142627680306835306659124637675878487131593316689462519120038858075133276894001870735952863133946807047828488873752434500660876796906430730284379703051436919004614529829745094688239220975464426028172694275417486909651328006726088345585034552470765536905869954160021687575604519435546181187510031846995851852311046634895971205876662913572769118661856126942100571187828814337422175526190878364417495248886356928995548179802795117163448773169620603054282509257449633699214722385741138170559759650759935060690532323989933512349760056311516832054140744707756983204337370968378676434575694732750610197062572106434017952975134700265701479764056565866662663381018772455897425198280792528193481354691540536911745250972519514848328085757508015790798947397781639585104905094720582649276441993685816011904902344032173181562279582402943493493763595750998521204191986712696795330527136550887263320328226427446230489986348650088840623053703991751968127866186524688303292797009944655881042503410722892519901461973180437593709027111338902199331820031644869995405895067532303330584404275793483731353806955240273983176066614962267549213684506531272428400138455253008487366250125911810327970057302651464453049937220299455019993286913174255111056110897916007775620230954854853004999956175384906249985773158091938801049371111224607898193721040510479501559953277412903573793216839118902948077746808167946499528676110212220230770206732710695741318295332439383952922489942778688416502403120618293850178992122162055560542656917522689096706933998518607573367206474129196126457693701849243874987760144765418540712708566785992341501727413293455868434267459344780084080916056595995854595727613276735523497941474209034165717262938932309185840950520889099953408291250401510697566323643873161597608170044747144510823285657803317354162598691732294831400757440942251274732052190729617441320607418461426474236744578908082209653544531791927161528407685874667920801397460591190237241664532732300234080522366409065321433289950816487536680630724024115775670716011181286771525104640073693082465808078763257635126428729055910853646365199453676395882691203257638110751186033021626270836319556958242912032198605923050992170949562058858974055843017202486219804584494633963972027824101458139990324844193268236414454119919503301200309379659863860934074601071263383454891720279079186047324835824417392976884462113272376857140679748885942603981915480734633254305558839305527271940227587028820162188017328993252817912141195512022278090691452121913666339672369239172336411731232337358119180321645028180683385670859470299896919171689813261188883999415014001464949293366335144875096373512926359751979162867443799197199605609904297055433872721001621387545071912528951798291581898083929762286808224240193239152259307013536962130122881666467410080131389812620872918066459455743594099964984542978749808236887992113059075812786420098307494244290295574881021951784055651567264462065744830669374934843744237278217896293973231325677198248245246743577301361885366840104878936428769507080415311907526902282453857634003509396827388084954563614717)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [303463109778391991545773574,3733781915305984538622388878868,278081128271184132114955852,2060145019929479540642561932996,2535528505667036210634339335877,20365975771641299059039754670259940,2535598632218290407782499499755,5419455018398506762049140427727382651464979324454727958393,261155131941134673973362654,51427436871306087502592487384886456854363484210059946356228083,1749120946772240641384155538842100086344441150518440296354291129143985237209661438,2139382853850444910457579388927]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1323629748341337425526364658062390998745747675118357925078837187905721880977882474324741139442114224982062805441212835433184662911448842391003092087378592917805202389223328210647089850617367176382016745501346954617012370458531449085842862980627877556611947402450094527653662733527321605873043111670293658821604306050604434284910336222712782169837921057011975318953029426490674721425508448706756561437009703987683358501811728948421648257886352781668189762466735099123598166421917873091655164675692770016093712520166951101021345823064412680342663341063805385943742551790214218626255294507346196189088885587995748625786803852948903451328712743796917890786137200089701307810898499300352736888546652080553132910410746852621091281230781429064786639922975743964004016382590346706802884676526133434449174235179567762262961208365206647319628849284412164943637103931398430441473577231259709865787986649445993272074349859658042041045607723226250031777064055650973376458753600340190448477949325152767157840783490106903346623427540032508415744285528669505876747319449591586640028046936243219363531000712389741262380255680611470565095149868619898112608215150813999144508353793464136615352914851992751956486373707302953689130279515823553090790679399223542990250574547722849342748392148459212796849566610316808855778088436117036543605900505427956995305868451615479259350808292343983860717436992605586317194624717675679836026829543550503133394637857239771907527685298346747702098849854500148287220260822806111774814176125807816826790747052666047404502284825758513603314692773682069363762468205435661932692261334760639908373957625983266288113676805205151890544665404141934053945168361825411989889336113094102045069540355016158513207012031087550010998633150410642017896274654829401541523763450251768225209300375673376400203200741427688399433465462613607778044760580592126637374663683027714174217273555194417984644885094815936357441838271096329387616737893846638301087591595174573999945477092117042406172326878756928067728193683521478810097038888458057230652758741921006880672213447959657848931170923114418424716799645597555954412274755547602995985611654802656098019192357431361542499184748110112520674242108263486554783693533596538432594859642457003515893695112433203005505244978036618231464581241069799457325361175906142748744322211007864321335806786899863058077446115169339990451927347657244395140108706195132807875548349405186004820868700344663912899751729285572953873134037194892665155571543291564578389386164194574638645658437591501428613783924157293497947813287192890743224120167886249032845355900249148125576667664678823149551103196369355878247114274437208503741345486673635922165032365855021773249568941202395217010574744276957992410788246114756002783572033719243956458186975708708651319266800789776684648246994466684451768672335963238130705258191500535035653149)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3496253383621626832231899873318,14280401093487353615476236424331304,696982703249649489134168797521465664585771,263574018381736817709793366,250273620558495683493511287,26122913731888301883592,2179001770810855476200010039502,2416724941175538743136236749099,4512038065961032859855583018101788545170597248993046479167,19482031767178800021877,227297536119247087384543607,166465043830544835289718318406279338683064990406318213631254952920325445566916,1408198270942591072026456040303546862244670227014113727652179841144364942481605071,48235263703332458374488178221816482599675437302237,1881896164924355425496192795111,94502586301606304246399888471661100625094309358472721245005367986489536859730271661375989,2219352503426714351292370812723471971631602074264503424324113079265086895553627678848879090238145723916403670791127220735]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 42402384818473261452328887314638270200773142598059271208778796731019582695300361574560999828143605278724549377873627461420941057688257034527277206562225266545830530954505080541192659563105810266664013041648386067305315880400197948196136489578627544152572095904261993520866246023432190676966549695857870707705178133617312168917632062251292802686691741985001171229230407896012147364210010350447255151204656698760210432841714209052787001912308695610653321096282119577674324259470551040083276902189723060023302658615914074458511116801181191358022098188907874039294696582102369763159410166612190498305101664917777804457594173628297294233325027744667037270260940016444956088562380225680586019127982618738225520417809021740626626174101932709940452457350129937929308093882004092074598214828403285182509789363359448018551938130730019618151474006224649565123047716138654879654852153705674338327950232692561265637310145893448752792455758618691415324118479652579957869050610356305435091286986559452441960914148886357127256423052477531778150487104471038162088808070780911611423121921940452656814826527725736158625747749789109013792926160356924354834713518457736861419799344755446436502623530340210863567574634571837581803736582610285108397943055208546040167441516425174178484205451331958504243438999439362797350833036855491846228766432777002028343381121134218121685550742892026686212327230636969920879457594156437101234984751275336375406383517537510747155003672786882374090881784182331447755355005077549593166550625853209733791484657746703174112898317271959148802319381834199300643167949472767360241273192890732024329274966113711889884233490012975987432207035702254257491423094099320465079080887274970562712635808016657642228099591331630053036235689721198689456618822259277964688809545581003497605894774806102457934189577972158830780110006234512444326829689783974136512243582966457043622960024954212336019566217430770044118162499582218160204758387264888416469495707385722488429176611857371027179268200358038198290669914031359235707022977289356369223377566581363852418992549329874528459427954121881421645105661335377264384932166398136270368169095745877331554441426295654332604021865823521205009155928037042215912339599310403619903477916785225378934252040801120084254038283888938874397736501289783242155911248951415716885164666279544881166454337782762667246454754461947313293065129415430162603831002627396410668141864335944245134855271699899877803371564921506771637601397606340033353220270441657598842243271512184967766806441603118716646593095604635931113962385125908412764605259920943655262028438132800305726324721252431421778912635259738065555393960791239868637448425472796117674690081780443211729630898673692087064074447255165782122341935583836799152887974512132583669882873077043352412023993886400145408143579778973709635281765512127189552821276344272059937831579252)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [20320898259561205747645380513491978566980284860239349006359269887191728871,15416493375809273989673173392966509,36962419667944084294445556823559358977589890368288241863803881,302802971896929521713719252349483437159236576591393213511941669886,2535528505667036179848014218239]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 898162139875153594943779990997672808782001346508187100906153104413568589180891237403999765712883714677294403783265392216175164916370467436664577327270719996088058956291862845006538002026880427305795668299149982573542310527326866127353996993029916996569672029389510438643593035987745750620560222424461274514004358199111299966146896473976423390438613062717828886330244478423116053202227299070777692761519700310459934189506916366450892900323259165911802198104570008346916463969868355889985916413632458989907259216149429365380319069909467845485267158112569915953225824245970729466403127308407009940604261972673291658424260368635345810489969534800760382716866912325950500264327801467294709382471027131645345199364217088091484466644506828384904941661228068673716492245072082020110435480718255946996678737152598802286179987308462311290465732310602575671984059739403625407838869704836562954992875843619235667929958671499932974814078489512981342765179559584886869598369004203591990704438859838803932226867836412260906447629663029097776297811893472226711517791646348460482369626559145371778795755830065391199405581594324310040477626476884163689363480428583829067426400348478267974808308009997354561725365748367769651289735215303452920471831187846175098827547957303346666670788222800774904696750909971424217770099584123846305537771159687583401140254352613087774794362382435839223396984764126510956458120332793958273982402121492036245037479065258274132861176927314787364851897860031056246310082758854544597734818553762228169068473025140516351965738754478070049755838908307254380097837429491539263084165739686219169813223374573952641802186461405442969072360466259688838506695960221620182949133554031958910794049564783530416592774271783577086234740558883385249475378453262312316321431795054301197895633190643237510985846445586909395501585430187583996198535231861898266721900268151404836154517755145034200604751749677924382240558902367953875764830395903303643694521627447788649646444268873127224708847029371576353129273941636442453270577711741239920975115710183341408177781961307324681935046026264546075327068961672621704100136752717900347541766175783985564237634100129057177629410904046559913512856722533436675023657392714616098904392096467156625774773654121271119728427746085790439869983834157574410713247644277949020427222723153439953579524812804069584124981977604059244656873008184374319069034333597391318266681224155367784632889555821476646805950495123420400446163507347905728161651428641306283926227184958642798606307361946120767705118949948533088845205816809973927101793713755175119834373759009545763616113729502618141963046579607902262959430375885867796030972584241796489338219075271835103242733569144287055144743122775557186261832588972962013396542143291474703715247721973792205264703752104949217995327856450724)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [4512014115236103819390110721598268179841572214991955084310,302798150764037672244036607439841199269717435247096678974824563854,28558900489821163023960917016102031,295009779274655323624326300,309516889110017677432472734,261155132914114527249056927,138850862906761174697720184060935436273289209332897,1862074615857860480610784920774,302798753488415890736928206543870763459101207422003306021024875755,3783299521305122719465619834095,28558900489821163060016111441397049,28558900489821163078034907997390138,696981373615817339210677008224256149931325,550782973051282199198238963522485454484594275402564965,20320466887249490174750454302746796980531392908486219797417906318319469946,696981373615767816776353793599939138962820,1862084287411306759111644628358,233957190397734095791747765663678088583,20320466887249490174750454302746796977208322919023930115158388667618608522,28558900526089675608296515554821515,1862084287410189730055487112589,2060145019929407421476946593166,138848231397043693533617085046042226249055836554642,20320574731974480622383946717747727731994954849690747692390770350576027067,166465264740347825118591860590042605750531207095628802501654350289834426680805,309382378729319725634464899999772370901499495135608749513945794028,20320466887249490174750454302746796974549623498921146219332582135770301951]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 72310310816185809599244968013636401011505316121604450827027374954859463971930617903810453630291371304511694621816406165697977753240964805098278873190869758397733007779723087324164273712225745276114897664619872624769546553029883894557441790886552574231816188514631248096918109604619307398546819572585305237151246846107989770972209027020466293851067007708575383004436086165961021669021857704110846795796288922216817072793151253754585196288086146792305086570219816068360138414412979078166885207064719106168148540303436016101922877984698423675074310580304795524431983160559064779602209254327056093145650728770884521854101192197879752228764669485056147495719776100459990109215369012965376967678687952859324878479491157410588428912217301482070932574872847667321387622983145256926310106801071152486644605553927905204413170146271120662788951472918165615992860042398671786193788394733153601903929419844719538095979529850295572793948205997380096313245437786541246713903425609287018178144860362317515511822980147337948095172153163846667956054875357712853592823960882758787608279774475216442253991871514472888694234055228399671817059778682480482880142412353266671547593492590893167103515038036685449780532561186840217552114079782366639445922106199769854530793421290030258061529481414516912091412688490978583788974314136932197041147581869190121975656393408549987146159204831540570204919276101873195588458770585720462142145328927972828072421988083496495583223833875218677856963736586222218335364191161393029182872140736944058831336542100254020955892045387708317319130633543537948225106758801267002414332916534666487096688792067157449436328311741630694641952179431916884802415302859172865566627016183938886032853973288599543148961344089858748155693877086129033112021494743424656526054549954364561024785085455028920375757225450668753534505800645867191186257963391328364487283528255133369246548088611518825410917099523174843577304439432691750309291887526532296388939492500960227096881229727915368854936191136410945709420147594458510788514708619043708513820959335874490621999405511443872389865604397707588427882881288386683591870102533819988822298464915309304151988178007930042707154908853296547634890648771181265594866502951877270109657941179303641597741843261787642782615181233932510662224643654825812655823865090141150272000994021034890729041750353369742531298981826356405376806536480655866017914028268620451244112546013419984517642240706257653214656599748400267161101359301342248614741153587886384429071404239104632674225536741558511003445383906932044362759127063175720317076662475540162722561231737878712815755845278619417831525440729171628774731338214496860604545540394353356893325919143576564877836199670704096880892509926049218149546456033091863250628835102906380280599967783353908103017297230117163318571490225537755293756684321468453792089954352646613383015379301877972564681378640342263546439528783211990948)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2480525743072447531097467566253271115057327087270647731845522356880935,1881862310573683169057360004649,81488440516912331826547758967668107009205654570542,309521907597407550073161264,3387273556539072474077889087027,309521317247553995839915575,3060294170850303987673142150712,658863765047480833564429114803056401860154,2436547709794907636436384302651,27586226269962689858565979925825087,421298182894876018816393585414431494415968937905404822761897379393,421299389471537212219231127308207008478351021286780661364555171394,2535603468218554270910697522755,2198774960039219646396269217349,20771663597138697861373962836723276,34536322565486463108686,170159196122080137613480484889288033873,3367337155829698736960152651347,2535598632220308038011507197525,3387157494051966757516339889750,17606389428134830858890051387442784,36454765969963087644258,2476148492572930182280358282851,2179035620733156281831045219941,9679155044045136116434819746128889754409289328,28558900518836120690575755157489272,2139382849275256179978232546939,261155132914114519732602492,2139382847946568092348486043263,17526081796417994928203347501467266,1366659066207492733503746379576787187254915,696981373615817339214071695524770775615110,1285044473919315515213890987942162798757516,9367750238351931961673881515684724932446988650798666106512,10304702164991478365028828407678609,2535569614457565370476894111378,30992789678531565876379088396994195,189988890851992720568318513735253080496505157177813690978042497106739009891803543632266905,2060145019929353439854069302939,36962517756638167020044188737953535686342375478131285912110748,3783443383182509027734415427231,231611346660230401128322070428974014421902772891519535393669205261604211836580,3367337155829680722554127009445,2535528504486714880661361870502,2535530923518963604298142336681,37782931523471180514987,28188894899585663485613,170159196122080137612975870623984699054,5709671415985387095433842538950714818587936431,28558900489821163078034898870519472,18824235340775347997534425465767607,265995558306801545015477946,571738715348875719547525443117660445912095893777467070,2139382853850444941256790132417,17525824338735171113240961443448524,17526081856871222749514195301320397,5709671415985387095433838554381930699774805712,19797771156017880778713777266509521,2139382852374705366970240091858,128621779008942860494481291656733814726598719194839,5296855388284177784091175671045342779914559754549798389473,128620530134518711471289370543784583762366868342499,20771366353693719840076122569885423,309521021180690184077526769,20771326816993160454655685795006200,2139382853850444818098602657531,261155132806010533268440828,3763491271455481050865130686205,8631661474948665881919332286806226122509584748165840258819,2535603468217977810164298761988,309519841453951931620280069,18596551996449538066186,1181545458359063772907501782150618164250381,2535603466890064579184571402002,421298182796616711956109000439398470537410695908004369700045113107,34536232504480978454296,2535567194687464722361937250074,696978715159984231752868976417513757755166,58588696765509108254496,691534197289090749130765407477906252154659,9817835193146799265425077967013669,646588792515158416256539111412832336231870604663080747,1862084279737208899713297303340,2535528505666423584736448104237,20771534832029731627527569276618543,170161468306633891232992272972762728240,23854915896960051037652211330439013545918689379523321472248508468926269244,2139382853850444941243904968511,102314928117172765154336683786472114406683960821569,170158709324407545182366215014141839173,20771534851374907582130056791607112,212794558606782999480813386,1128483881385618805554069287878209042692444519894796116,5709649635920062369679614744314776324318185302,691534197289090753966468613810650333431646,2535528504486444453575875577695,182568018140783022021822305,17525824338742845138919611322615651,3109858921119466429900986959716,2139382853850480939254598354789,43391839233058698472579952337772655545738662823973696852903783,20284588605422479766244762825148265,309521022099644417903708011,170160981271278016495393566037111687025,94768056178,143572607906006375960495949711672100726,143573175942223457783169224452635379575,34536322565478410045304,1339498958115557432478834268451795490359163,5709682301696517112872505862560488812534613889,28558890605644399850649522949900164,11419342833299028947884925535744638070156740485,1747775317240073450997332621598355612419982,302267762383839047575390095,51628917271743535085886242664467823982542618989430354935203742,85080896155065975563353879781588354984,5575845163397378747639656463807911355879114666,3451236855214764910699055229704615604910846573932431293275273245509547,5709649634589292663162301654604304740514416556,85080896363042316620249683705732286381,1916614522040920727313632339872769125566386,2535603468218554270909085992883,2535603468216824822681478055860,30506011840789780536712618435168181,2139341745502133229442694793144,6866346351972768839476850896023021729844276401777173743549,79295563531119517451325235313857910713824437913550,93546720629981966760006938847089824081539987687382,85080409565402373894641550811883784152,16999716488613637000188601419207673754299820712004842081180903531991397858107072104420,27586226269962689858550582198552550,15879981794533840368576797056352653936840820713,16714448743360997212434284463802346,175077207980393006250886363751266095386622482710353938511221312014729069089738382547372030,67234249640049096581816279726865900190244444489727]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3719831678621187435208564903472416368952013529496115441005658158158218293611800406863767964626905696058987329318281662562161826921933324860775328636727403045629582487141942690037237012723245736632862379055982081597418088053788666299158983037630894386373756169597556076946588486269146274953863847305567342024987855472957413582601934088061251537711084011216881141810117863899578634043293699741290146253138773806548275345083691150573052886208206163756665648804076982720840918615341238323168285590992841239036728407374164327078394986075666326615101586020840825926469667876351316812145045027010497347014559947704864911846954870616274609398308068378426613096231293031375369584887686470975179220503845423593117474335193684501522461538469424267310815456348302679568443906035771643351196800907222803250960439370452143435413549387660080162324830910853878858804215981650131199722112538452088091678361610190853522589632333111851261777694877469124979006403102282576146811935574291501424113124002808765907773131471099041608117961333398455286855108428674795507840718991949158602647546713245985640799021244026115886960177891666746567557203774569520699939922753548558153863805765487662532272380486262317155573911569038043374657793220265276237712822860197004759595697142531108000262899298395027232559624543095875813606540471310372222821374771946953536544689661502139083639916090161374727897542022641524945881930783777139221285412469865151616718371197056655835670738754441669129384043224959148536161248008372730628463459607995827774049275993558512772148234510512267824189252339947524460896739105600070090137695983508158592903399993026983324397207056010247599545350032155720706972112451864494693669249528598025716530879448811824518467567277188217484853463193704100526397287847603531442034216343184698025195054992545949381900304237265271742924038202030173369454218788450245761776547861975049646447442766084070856493085861302912833194247772713708250999082691846230089464270450527586400541674793966131211111486157618958986776341358639745804986583211107441643928479356168819855409703097300381108851921600750856313353501896937087912648345842428979808098121611042903132056625317526983728402054557191867555539214817010415072423163059807446449251901021459723798152132476751332240595450332398673755919890006326773642587546568421842004529568220286858931696857300272489411369853896775261613205156788284659148955340585807344115411088653911700708130400463947732661987258128908610089062505693703249233076637695344384313386033999844480639697474837227120857603904596834035862821218505043688742446819935849236400915887506886747452997954477486970644968512860595088922184856162477018454387931567051756961204824786383918087934603464194194155812709686658760991096779999870003124407263988515100540479074102379311499042470450880155712326806518814470674089487034120084151619554568109903101213916835695450702085182200972099551243511800130370506337535499015159926178119307593897807995200607671140496880368198571649078866991331316273556780321246625971580735998187388567445066548686300424191405535124663218222591124419435080448869159231866892537914664171967760779749806590306348634557122477899354999191421908464067001965099490283050670198447335538394757529329887167893732955994674020454394472679788324145890662591358402701771789736253506949059778481)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3404994014357112834,4305962470803556355,36962738462939930741383323519731505476950780727448434614126596,319167042423459687065503749,14168612792238378764297,31879288692395890231307,362053189246341243006178966687102529212263034000184347619236431884,28927161102461859153933,295012729708867590521505806,31878297830102413658129,362047965545260754556635033824825456016772330759162733660452866066,36012007788691680151571,215211524550057768519092244,22286135026951052511253,222460061701173509232543766,295006827147074182463670295,295010368921936332549572633,2535567196311606924750318094364,265981981647278481251649570,302267466641313578116728867,297431761831604795537115172,261158970269229623964289061,253896560373899528607057958,215211523379097668630267945,1822460527368811834259684083754,2535513989996182022297066817579,268403669200385184256378925,413471373767621662277945390,309521315283707463119882287,1822397661159147686981005756464,222465965307826231103473713,3723985993964836027870440343602,3486193907448782356449415972915,2436527156283483226676721895476,3109852877228238113106425727029,2812711000025158366473415706678,3723985993964836065257055864887,3783375683778881983151152416824,10385831797357913579243797868070969,3248549315490802066600730970170,3367459261470054914375728941115,3486192700884326153643471718460,28272869465360155701164651346588297400906593622279812325197044402828527677,3367459261470054914369285408830,2139414281789306021509197711423,1938379301730730291534909586351020142905408,28559781940611000341638938524403777,85080409565408418375607106258709661762,9817835173803248191738478056163395,28558890586300848794992708804331588,27748544975167638985794910595893318,28559227342262408222011327688755272,126951497169979990430404704166650464329,213351235726747031175855210111131633738,696981374021653698173075923343752974616651,17525953113526168670173089348995148,84415389731118311823644582324145375310,148219307371725046228104183661603014735,696981373615767781712782153834683137935440,658863766751341904067402171331178494740561,696982702843813124129501373055510598436946,166828499292906827820281540474875922515,85080734083962077540762162490191431764,12385877872292511989462558322956206444351720624644895581828449334844188613445260068950,15700900757927595275205235797941139492991420503,302804980373325420241331279558705128676459078515372278553889917039,3451175978375679739062253764227697176704595648772691739443775777720463,30830500677841897176270915826796689,34536322565486464944275,9946818448224076266951494919852163202376386713,36962542276566819848344523077554142089132196138971019644160173,60212082380763015039150,105503967407,31879288685806070024369,40981432142719489379090052916162244109251908551449384008992947,211586223082941356891850933,379621450313938518376630454,303472260372298475667933368,2476146051696853665834601433276,222456519457936985014421694,222464193483615634893588672,286547592640418585009408194,2535582907033158461037272189124,10385792183276656951541931841308869,9817835193146799301453874985978055,10142353727461674522191672728602825,80427868191265313289900691250754898123,85080409565408418080531313656492640461,138850862906761174697720184060935436273287330285774,696981374102783336584288512222973991602383,2535598632218290407786259171536,10304424831359697510227923646302417,22717170333582096533880294559303890,28558900509164714133658722028538067,294996496538027540818053337,20771049508738785756103596741282026,51427338767647690805914857017035160892226357274117577949104375,2535528504485291532071268731226,149923331644471053466880394,2535528504485832034396907981195,170161143659307871615044882826491808150,2480505994406117540803766978401502326253717968530987293221575266322906,231608143818462670417254846638556913822441123458459473866296218356642426046954,1742352731793528139339795640900105210972651,9946829341247988720058309941968798556655372783,15542952035829914703967298155464834416836356840303922735589025874031122766922598763000,35130401237668093864627041675004409,5709682301693920647495525263167291272429619708,421298181423509689730004793895403961237329014401753281426973575678,282920816622887099424852479]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 24474586625844211507057340226133853396914450838170933397020149955595565332918441236460879575843957962220231624680420267766881380739318038222646944185636281015798773528015737373027012804251610181622165443465380771517962754731356597025722654499169781481617093908323195412788461653326219965558413741255377208372099061193847185873492706847444590716332088051909642365157096937305811144371513348596752353913950041829448817085846692762691246874898261351921336310366728887365504737184409324579457216295917655601096407994298348682717988795112927343335751888621848781146750003902036075882858749236209123111538758030553109271654693957366881203286000192901179850857772936361901447409242355318498865729488523829494523802716981878594191285217505641574166046705712845245360446817175083329694870919258172338780500311508972536561293295373724247694290157018152715753414168707093735323346841168039771085295490343141532227383812692344313401405632800475458346586543222697592984008358249634558864090487143417314292322338852789544245045176038482285246336917609233777279873704932226380018490659962972193144668896573283568904552017107919209698890291642564971887146287208759794368526964558820668757080492725600260508637385435198148464728054696531078687682682212919304581326896448388951477860269955919997005337167689125203840749643911766662233017565067200759590174621633193824425828940650234860246158143062401095683111716695735189182924850831520105937253109821775633895999566027597518930277528942038474318432393969830112058279684654963572319225614277160732439656637634724708311543758525752410873784869297923918222150553859972455305866577972402086385303535517554749078081467585474683339610436268853353040842518866334194114326676672082684449024402319739330143373080180636700155791236057839259854950592847310799206290248646105247902930642364012395373137911805138069588519119845011981366630567343875807321844818636753493175233943147364166262012720416988125493163030095643533497303517685558007659458757582467252379068219956415486562756465956342693762732025849427936550928729909985462341816656405410813990471733801788509499324004474159404788586342426643214819581824844667415091156054792372747610050844234357371800341733882332122632061809993191404797582121112027877638938751698678164123097626530767330981498268188139813907645914593254306229767936852315603610999697773847283310190268144265881948326217907056360742250484894438788910657026795554112442143584083063805625678881593212214967763326716395702694767893018259668576773021349605001246225320715240611451230305454634650912317397292751532516810195625748201145324364583493262062692518921496339327774548755440267718840314850207621270090549076038524904028623903305258340348550119712723854489572067596404024187187486995192438191307845140779318924265993150438194926985395595774205931101198850582989407167154247822773897097063129625542113656731884393952006152538558850493595065925836918254393771725605933185755334736102075708836314808144011399076795265328515253338014820971629147695323277081011268971017001939451822616847638807842258735649886424558446578446079313142273018072031463728679843692496579850673661361109465529584760196906080869819751961313529315095059631599941144993680836711976919685501839947866110)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10883972486082852686502793218097122847910480457,261155132806010539711154887,302796141895278020117647336225334984023595691063773326569955052422,10142403268033574217700783422229385,1822400080192243272074814442378,84416120086069619604328332739973499796,277154422952952317414041030264829397910,302797949798690452632887045112193017935660789612961219449889147844,51428000829665125971204711967213210969368130089305410413972430,3451175970541611562040515680412643873072908845613704741909315583396847,33945450215193973836784,41582636273387359814410310340045850763179622870043378290445311]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 898136969326989528495527982885101548240421734425557588711419185780482293192017517206881659175866415402946171858101353060333717119182585656178275946524750702328348184306120981191527552533907103299967278609432427854690282814630133530600711890886457755413125691078061132883874680995960379985848266019796724016452933650195246449090717476320332979463315342802876932312872127262383332142363199716058061749211783960045215233187407698652997582324714461854420767927913671956304566731214259028232375827492995028925664580132036531650358631752318538808077056239610138514337585873655739352994249854935509011240720880238149958905903161133945306629860557440261739014876412205582301536421175954796502940092672737469501165744417565280508623257456438147003812414199599948310162189561462636464900339852869677495480896792215922086611537160320963747680934187043139429033686326070236548163052403815337420454416409431146607573537826488386050437116687576971319904669072589366581278099154036522915528203821694775622456678505775622171109657005496525257372963099405505684392940669403958912191622209120632808053332565418273814486860346181113856982905528302608533840223262511855973949248817982729870270916373277143723087239629172470175968070714374061152312948181148907241230709697843663272708414342187970068688827030586877588019342497784902474569246594889850061063577677474609582731290831870812407654051747089965635844415644402295547212238396180816062591567061126193262488325860439611449484743022016128656295636894999884394506416863292714769789700805182500040119865079611179438262009635051678148235509610072632511360460611865045254409944219200257476170295010608382778965660915710163724982058688247313827301762205641638873068468567255218244438504575916838205871726618295449985321006298633638023538400887444998709083733929939966514509910055194703736020819483215053719536029126673019667790921804262505281208782330365846510691165318663921328491767211469628319687380590932210624517793061768119910694289959211612942780438636792499555018185912812988991680597894281260302056798991808474940467029323915083323613927391677817723790706269613839748847796595841379858702122985854441288430696746823933590043084501391892311189013330421803185277694672790522386271718224716403487748511630745078212447829830283728443744719007046249270039316376277650239954302554358215966361616155160129781496462133186909012766161647132480716270587771916368572784784111322464658626793096096123437498800814545764105011769754327393518005085253993541715383523674794834340688277320247956782162476048892651191737106228810874285948153380185553542940574184495536198522061105765346881477569297991910664331267346181234579788116579495120450836860825448277449760075788312090287510846260921499599057550002586765940515019003961956739083989850936951406990212534239761514814293291365480)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [36962419664950929654837492071541093030991583461672690905435243,2535378580268996095571789663342,36453955102086224301204,84416120086069619604310258960319696050,649561119685846294293668750108852666394516140780571874,128624097981519265922258109448342886109845741784319,2654280067161604426718857284865,302796141625507911052842027977795460040421170303584541205886061927,1624356272192570948028753005933,1339496299578436233903888876517266375560558,696982702843496172789981111226475985128866,302796141625507911052485199718406658464813399048158217019100417444,85080896402647935396644543494500568486,91515064909503703266905177925069621451105747474825673437130379745156656583691987233197567]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 79324182691188012418724189551144282250272399673430321059789965122856060370602934861166143208210492305673691130154285321351387437057238316364465186256223414768289041181210563626462499630977652847761244452771036313545646999494537774036583391442474479687864473178130255543553019661036019278071685461324068883799041367854774927337867203191335051765365704198229289748360408197931577809138476276643654555348879751292866357709864180788337406177649652435145526993738113155399446273783553451857861000053153936205908328976648024450212933832315061690450234400195778930790838804707206497972535193004324425130434788655256654513900990835182429029964035414943669214542660998811370995882377255436436629267092798529185519657799084402830286133949396129729888647784925442091677171298105610718974979988767615704765092714695815234991459989489710600575701643998363424773322684413006485172413268645525550492945116848826419930789312715179367010687184122635100221984761976045992895749781717732215906991579226624349733800001760474694474687066668785965652174072584947427145556301422786523926545107564970014066608342300894297085137338474584448011341899643960873621404815953389330507328407446878024594548912968988356670749127227056601014648108204450537341987474317257960392019180759144478473765830170897607954350220391808830185350865850846627033571573488221185957024562294757268383843515297943533928048772536082837492424184421953499862916523211700405224875582494864617340428343011661501647894453477671165989024053941851561558203002504121093215792112015756818416788767093770953305243501936722548290190226122022240138743171970138706528155055070019833134560004132665929489054642803126546341173173014164438219815909840761911701387642510228759758039207074887921654775279962553223320371259848463203950825769753059671245612520880593917088917956306909122084149472356842321697518611616744518393684854195573535033337430160486019746217770525869694775917311762584484275775148988473252318566741836605480611566171339405639804789431353777770942113317742483035986653729896403972536483638009223641734567791731255252334048131389749529036940046738653007358634549338648986034303968826377918628293266182474686581809353385112657395354275337249075226901546184840550645410215077466769809051162352512432050290832177392177379734015667639396672622251746408455459969389162065134427103201847509895760122800962476325013909055507009792155004290750067235833951387671149331974606293630005312750279545500704985748545156750646489858532971316138830673338542483514112918337891041690386920867383553316788058254135009854652063000878048352715645942056010470762417685161586408395477116055093746091084784231797094144276144838844548276065888146872401991472511714658068985305695780836132174872453996607043968075027771747217642845279493134804961427020478696330223159643337789892)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [525619979144796,285334240503034133690634001,18600106526753744732702789841948696146155589396,4129908215306549972300877909845,36962419632020008673399072231250812800880541875995876100853644,822207278890552744608516969918603631153038,20320453407277161303519112497262881372198555267884548384754008287389077392,261155132878085723250511761,2060145016977928413664420319122,212782898895321977332223894,46773226782769946902737407996117850486037537247128,6277850093652031636208301582387114881649997761065719058332,234619127048220928224491502469831610272,4129916686052077215054167691170,5709682305021128614987110346628032149041336231,295010369642523277441126313,309521022099574049157304235,766337658404108711575215001379344108096072749186437038,302798552621148380259627694525723947064772730097163308562270048203,127329138146689794032066862970682635445569582589462774156646774629427819251745963922345946,127325919815716660315823335914232520053811981101506356812016571669854542472100730364153855]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1714348795822962659533448092123726964252227416689889655558463723382443354018795937920169615034555638111673265977419276917012907762406225493982847683508036833454685486810790691176228659587023856254246686313721424467997386302128932954519567499824693900193178606330827476565267296359882580755990634806348585851602692393967935427129941379314176032129625631513986259086410448673337068761040560191323218310422863955054441245478016058432619924949218124895001751753892197282366949981411668660993062828226005995484292529511207436125542486260191852855110758123589526764916066266012182917148766012434292788096541521910892068275946770132563148060219928528016068044200406050921167953999739857538459407456749887133530192102476618977580844770785956577651281471937290575246357990275235968908789537966234457074372234273949069302796851982350658699339040827696228532884247370431761816526423181804458472117324860166233972148618546676414305230566067418310069263720742744245874596154828722721545881506642063482176610563870754240315255644836085969226899729580259060847515159026347985777022414730530610292681778486649395470049972732211364028398731700798552214198588582561690048221876023960359258299448486356914672641041185112385377111330214805378033710846775622634106283500151611514306688939673692303646787464284901662509391081535334422790177471644074533315697969685958439571323645747095219409186276779186850208381525572666295450607185466531818544505289585463236793280155834068135338429162446703859889658978420394803147507982764852539112008830044364582576910070286383772128159490939291794216606939185290980263938294015436552438650155498339795054557330430450851332597936683671308084520442667794401759406087410569876067093513817382936664786249463726049196064838867401563677126275386339749333709317563736201042165341318567697052371544808223077471914403304971909971555627594666866360798783124585581688775438028487649190587334015636748859166332799830664189282739441417284981274989625065313278151723146620622427582571083041720364776070540636139487395527968718001748034758686210991912166274979674983324929741697872985588923664366682511777837772077321044136050452810430573150699410247170699898788459687859326792302735593631944004173007590890943585584347245827213703014092541456864470268239819875435925013812969106136956106315792062273755216642141238214740754650449236000103279477727018526198917174116082464343443884351223887524112961272160642260162763055537693980945732186987022028155836975430305343464299998683074065818276360996871039425700422898054027062532894449827259259047244170184794026237594386188991174638035960325354358508965584741645085429719647686596337154431471923169910182371833924647256409871359427837092770510191478488253614410803457120602656638179937271801547286713540382904507905985228038053307384150738234356922038036375733062638445305641161332708694964243439144483954962861)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [36962713916067396604823871018499589381827055240571120786002092,412262447948007033103241389,2416614926417142660428587225276,1017766366024558415000062848292608636744288310999535971,36962419632024393178311064940005423855378690725054843898483185,302797949798657515865720651407152809855559061960062277119306551806,17931680524084111734056436978176511]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 7155396160519593397259912830688542436942579665056563230762269392968698684384356620012019910119329521594162381491853483090124649119748925140076972017397538100963828294057886608600051464922459602698748885759777376632847607886338530971469827417925619004595888461836968483944083547022272133654314689683891323453802716800207159266861049622428823433701911771236775633242024948349051605763097161857146351834831479681358082149195177431585354198595767699760188258670653675123366236611704737035817763739539092606225863261979614956276196372075188957475647474670303299818323796674290381859994920208721910528422894407374654335725793849437104109858862422747763161775561373211761565763831655370880552614491763241641202162169689580314259825766840070736392480769275258462640392896113181969854533800738659381315372733281818287249902581025023494078516981154385307065632400886880726414057385202822670522504379668277415003279657486931539944101828967133160609580390445978278267330629956331955636884643079016770759578029604268765959941804236917803127736295717163725979771769192631880303615360487169217858476381888418461338767435602515412630267039812110357929265828745942251283354785150799987197378724344419543005933306560233647320191007827480669111513689042161923197013916731747967462298498801006690235559988290629542049315630491262544940047627465233281194032735829515642426194514512382185422392444354028195670233597508474969401214102638830820009912305976520887975614271001528484512692610888099729548936999096140280661521088082871736140270262366539013728366199927389080935991777754218232595517839062490471445334568031067026344052533260739820708209556365064945163378007670305126108246540368774167914750196673329967653559243405569602102345484520684087685374142734461944555364742581580318750548559644047974495039862248005782706302063819799077471765310200201721193449646813048211164646199322823014728745349585149488962918852769182066713227123439260796415648917436154755065108775791270978205418990018366112404323512395166640091409009743510564028740045079747636536209360788671657795097258040659295856133663497536517743877457311341645350019046940722167773729158608366714703113364567418019170988369390880263862048365307520346876343800203890998621531210897115662458497155573345577136641203122802218731552271234131606420802537255017014172376162555018930857042161904828614956757896768385217563990426607394446892071990739547664476506042626037313858441331064169206807546351765210585178211745983350464953010757802363550316982505059220774712495923671898942552207788489779581183185528611192355016862887350506879262998752537336386546635726181712996130428279388193955196051965045098029661265561088020010605012737412610604318042719576042263079872660222129173980860682949843006765206769644997107818303839322381650507112393180452547844)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [4512014115236103775831973589176200844908773820362081620621,15255103678543313638742456420062008920461070990,421298182894876019547501297692760577740142414935544264383007216273,5709622410006097034021933951089678672754004628,36962664876210090145374591139268142116024002877078219444900508,36962419632024393178354623077137845922713623739633251002012521,696982703330798934589404045295049543504746,2139382853850444941245515846507,21094217361535236469911500431887173958838929553395801049193904483716223860,166464933402603284229481483441674381933802476195071594593517712418581076431767,1181540805655400603724419197400188193624987,166464933402603286640697776321598844911063801371055120537992524412184665969571,3451175971345203195785900788661425868467367730416645733495864421700548,28272033557258899875750623942973564601721275960726789156863273886789587929,2198811229291168968606778938330,231604499372880434324457389077416298686196813546380302139795725604340678185981,124235846500779056116066926035670279003819133785087]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1202474986341919824130352751764853743683627948701790784821315776996198672449482319472172823412027493437808278154429152967618239213139249955209850488917744293816178146788335886968124682145911829185367874265087107994229109719033091584330538967696022720422718390652887255026545504388210650070731263555425992646026939546260600510796068843760482014353706716094278596776199876597762743341709389066793044498929889641568648371136068937699570681865879570538340775178161108673624697089256410870653691639681679474110483926423724223676893380411984685074237741347938469407561730043218610310724582334048843298288397430111448314557814552357180091664380772532517354922383960674095834195047448679950930327986180607763409445569279921042106940377822843106401382308226831359552459512641054486338593855391522259952043037232176736827939701461618429134888423071311343115290905151089993096117792858030490240444155653472107101764803626765381537637942298102722564669602278674837538066081424348964167447621150912420736807871412791641567322986667680246722151940833803007276984922254050015609242446504010394869667345248347615828629840935991173279629911150477028214679075376049297088433753085794022310337138387278599206983561361888604701614447728283778506282911261983564348549776849151377441123487595700341724416203855204964902445377787711686282624674935938894835003034141066356839229286767709385471993512391605361565172027290963937476135305759021538199572175099322572542589234188086799443376504562458048630765713003513469273166457850514170665977875386695561192694643077883431419606955421817471388903702638461580911728143885501735425706225883975910423810909841180213685612024062749043103915728971278927614578050716519789668896270901616816868639136615197128541538957149835582629268279087339697403873398797611730893346803144695695925738824387892700076594031808428235603299043711596598243547280443112644768667649134661736255481711177488344658542434450357688819822543171949869839986372983370601847126591012103040446635447516336895767146878431314697894788823493787793700405193304201498364199626283579551621357992111452389361904953748914195741984529267129838834552655007680599308528979938931440005766612384215639881869629792603514533453270367466091318117724527354461834412772989909005936096970430329025750180864739396922330748166472668090739618870565766496556703271936646551030981079780002162899398161484167946898249320321224659432932675429857193674802483087501449185858546830062080750375278316244307742935299576084819502974137634064492250670728050910920345381966758769913213542164621127874364387405068894138585152678454217233010531355855585119231920831659091929856682175616340835711357008051400463550338589997622503716011660662592137290975777197322353708176635797269605829551693743311182806442850075446505346064563476749383018463458639050173627541800)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [295005056475738919154766997,36962640356281435042202227954974708234321174555671663076627763,21094217358242218094151662721333833910950398746671836655977464927997056352,302798150788557600896641965658403784458569646727830137451414213992,36012007784290412418410,421286129093860760954160554521713062288509645532831241767697700265,14814214004762340677944760629741476721195916689090763234006219672579619885425189377535]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1334414291781033835761114441043266746975614907537581107633295905774242237087494793416735920655729156430577789295492534519470588585815342330286867996961083639274257997820450754412483280129940839394428958394610868416558237446347890294310259501479724841407849895051529385649618148493967894698146304404660975933202444143144263543646756569078616721343006416517000513435313153441422715468315095246369337823919699589967669339398370657819126661796424881774500684168490583426003670669626564536603610272869478773359536448968782130168403918082531548668557365462427845732796987728658857786720549223913149179046506385868124850639443227335966077223276037922110131532656198384124633935012678983503112728355062477343563850200029762173865112408426877489885909754375797489217381382587190769672558836976225030272273272646793624431211015967199964822310933584455325224769074333503870536728407053374524701517104405463672982213129861806029652943151732200624947310933287147992550350528703338715748008315227544700477026177500262613439712427477559272028898330789639873838791213277278415159754687574096482728339436395163855740512692293133693354373504653229230503101127210133103575354595435856908101347449239939099575667841161854883013089296650793609237908770938424353554304649985158842460595743943053892331173151091052674375726641976274980986994030078655089151327695848055220590992942394460523359260941607252409954173933552296743945353701805508606014812217807462604378579393588310379541471545068028148752526782692455566913028155736721058672637049099776385554009568606952259238609233425983645011629295370899932905870162734981841111627767872491118183554568575143119695171512210718993048061440266329684589350734322173620236158166988876061569768257236290128475699401832217147265915329192124452719961726981592330009485067655593417611141484533279030067801639671920194317546216031536666530460303395220716046281303573978847338190914327795220713091145905525619868037930632889226805273474731704134713713631806070729716999667011075283988027051515462693213492292915940473055483805545369851015731319550805389362423113271905071821380086658801820882511221161318676836522044201245620980120940807605690607327776943227658963769285855095781575085736613721834658929828460920234695745769839304032624268215748695622455308419388122755262619208544042021617986830905808835542022130011657776800194677354855395836212228265555499922980281775624329312381188240593258871789805720715364067494660879695777079850062969450148885719488525122317097967433666471863485299493206766549721313980049769003841870091212992841519548156611799724832732259925226628641094743819427804562584799043422952530486937613656100584467567546466212129594732268333651232289729614025060809697588425748421907817990709911656041781610968747648854500556840321522420527417865650217184657683116150634)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [4512014115236103819390110721598268179841788398769185150668,302797146329635396601986436886576906987842055192441911814924982025,261158969836807070031828766,295012731402225464567682919,2198845085706867772596064835435,253896265442083553451726707,295010368489570968790259572,302797146329635393678983162224771070580472389759875872503059896298,17525943133832163980566098675783660,195422342936276345414682134118502426076233159272005875849837786362299701549049,49016907283123047262317709084199077099208692357336011933243391]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1671682576369505188312851896991781858119283166513434499421194308738506118975934874183419490432609353534438873371196376736019409708131447165457574433705924902316665200267018344349760602825717328324546411673147451770969001735122058987087389144905168930025418206639354961773722215680416446457935897846684078048421638107435290792970093469857974631472374972888462637874212474465028646196299341879737029737796429265481504971237074060428222058207892713534266638626489291218997585054279103734690912653141541581172624522771416187435128904984143958825739201850698768568645387988641096598647694771568428921491484136699187940386902056560966690259334830445969303373761837274265371822666843421035513516328448524291604532846217032132177746310931040428799422326353409523123143318916061652054534797123750633241150390912625390665371169188489620282445210323831334761653612670051862622855996832121525921104142532859958472605912726742360894814316084118946292291023659827852497710624291242739474220885005786581746956521209249007075046564251062092840830553085275405387636741965907948441538841480021225740894859180508546846381831024981497594142731926008701483208408023781594333834871022843520907659177807621540310567326588120585814029189434161747070974144676970247987977866890384225145308954223951562273632029637369615809496709320400067909830719589712324181338997582638861839462259759482622590083002686248319458822697723198918919130495721250215617059733352484311031703081427183442050154142843689633654598926926760359650784481799895671576640453782616790238502179832555387437544659577576191988079887852830805531435936442279594336780165308843477521703837989613059045888971068226593208516453069288774075942938559038985242875002516666878358474065186017483680478866468946377931652324727047231697326395426056875369471598716078441785615923662648063847713176261102252988162544506109676881932558367975079146689418017882853788330825370075684638865250272185341355676843272660389619602078862904737408306560075525700293145352220866588292626671268124743909069805570786373002766774768618816397609666335906480903661182690521893923906419497752116925549187031945758194526218953619012448754042089019959505107254776240312635487059308478506909256715935450519668056164306486135941023200628232692866773390184477329761006413439277562301469737653571887457845820152171709100553768500578313840970122838428768792314784071641326204636733585226805581961964736082669540972992386418841896397410459045229986772785397295622995819157552443815241810107667237634895432562154750040870142776318661894936691084750452915911540792014612195589629374785371710125520033403212443733769822302240991732970505065807542976005939435561458673468141887959870933013888827932942663924835606020122542308119662348253614771974630173644697799317318725272046992007004216984461177869051923041610416184482267559234719141)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2198847497065253061516075751480,11171205862145795964041551618979724547478476729032786717858073439763586490560917461107,4512029086494973098788053574662176336327940666720732502136,3289416289534003601780583641473775119100230413731242297410190471256187,17039175239502735727575826860628093,3289416289534003601780583017052909560242782450731130663256068303804544,696982703574168036743981461117401287383169,1808375730573814172460698016401446985888154606588154640076203833153181708055926926,309521020099808671120644433,4512014115237352682899299919434255841721031582646685587958,2616201060329005613313103354235209836920049213310950884409882748048041163073804799]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 2577388243316453700958479598173495185962053804964810506288849781160069097871168859221084137490587633771550267721677523747687776894069344617009377604145751858187154958931094982811737351835151516686422270470951665958097559569637767533244800277944688340324856970713182826349014412339412672124485334389892211481568792097261026350185622215543233883210838295444617668331803942720356131484066984953263567674744741050741760781582955443727862443901486061967700926088500189480199179346520026860323043657519897131219469027067975861701845220481300858553156793202449515085801274980967701322624106188427163094047546237889063604772108269987431319352400140072404768456757340502194503223703223410893601871700907866076653157983371017599567288600648869458766644374346053957386793954349559012068353829985390347739387656640763817677141564653264143186571293159942882705670660669342390189187688581169387893790196632196691289437109867731628138449626691067082245607443629451472144711304015889510406408668464805821820500894658842724506985877730964368486044847392071121039226506925815183855871113874240888115455689895849471580764758759719436309335183010767948475877747366879815283251665452878484473657964043749303612209490317183732468926084617568707776985114397209492554155071522690601149475634474405405131297021896326327539991043718266301963705564949034893182863608398916966370747290321508779767321763988327208140478760770742692766616220501744740337830289378916347079930802295102237349673013508987688902138186957865978434114851476844634769099523165155134031939605413400377098552014330142560796565799205048175882664370123672709336326841438713303697140309608115737649449034896836007370401751117118591822236854156365818608041514738134964495891049602126594402000534192761610459791535753889713030023917360066651057116070687457099395046537656124162160368037071487219500488352281665019486971077954538009949803522164230635229485965591393078486516427323839525563658905273446664394587726836027354603471910953683156151290878209169331865672685132068415343128452456816184861113719408285855861966221220953058082269312347815939657803351360604091630776827723373934557850887472389230684190998959454369754157583095801070844093045976235911018381510050486519724025066290036970376001063551260779469799357888778157743505869982785142291984144572111949793216838946407848072133446776859993978172644123533616830580852213356044044315943350527299313460572956125727872673164626223697834529904141295295899851678145723153579393561186666024742468819702622821142700024398032503807734895237123544209972513745755322218598609992839534596333847466367790385591351695517836520420144600873022535240860151016207753155199155687977614493367349623630386443397558303495540208245826283975986300538991080471801823885686460154488277738641903335062800162930190043371954103084616820359677051979063641697099179237666924190218579932870534767226773222783029101011037)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [4248764971648702724182182484500,4512014115236103803056557109393221933599807242044311001655,4583493729557234284983279004686891409023102007435482410978811218156090,302798150665913049701185137444905515689701495697900693321714948813,36962419632021104799627070408439465564505079106283812652768030,3451175969536907410613743240955631444968427935434722764091688648891184,550782973051369319459782127011579465879183572655856433,2476109800747425235229465271091,2911977038203033135500301018602786202057126787737214684647752781454133,696981373615767816776353883671931686542138,36962640356281436335667233523003200070128068267344660529601341,27585225980556892053241351174413167,19797810741079603956450006169181098,696975389574500567317724646947443633347501,3289416289534003601771448319543822428959923310028533330311822099012589,2179001769923538232430102600687,1285061755993324646542841401210416639007728,2476095285963203893057152769011,27610301671252210330578587248359599169005990723048697970260158569855474687]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 379808746766550802355936403437930895481130175834305982868287313542394622441531329084481245874062964520485206174629970981516066173171687012295174606158850792724831903979375772606490485033819408604525596385413246543595544066605325437671147315377416459380801389875943232323430399657762226193178297197331722106829468322186628109203237854289396607191586455613632372536828984274928955173371576204363012292344144242510015118536537107514031132290897483339394836077765982294452736375418997705152676168900279025514215609242788047523800361879339529807506003865319416499447255946366641594258011630841543157604585423740492789575116304721971762457734914784757548470690054620212785609140263911430659522426608450685491672970510188414049927590869481289049756008532833306069366130673806570811435203210987015647880107338890653058449805516025962326019141500889916701193279076375597626721056971620494145036331537751318555871661381109164484094101743312451053784431273340085078267413941352976087623649205192844637765409389076752348693559817115738279329183413138355027056279049712123013915712555927144500730098374859714000771883437076585311465142302857193586807132205015455150469769443541808444193438762613122052004151932015751186112357697370750846609778776895727361417483336154868781784777936295702124762402355429112964989511117516686887155152426682693656733742131650741284857339079825798243610527812916763977809927573121800785634450263850428774475371371930791485255450888687250117698218302965258893227360674500567248722227875003282120099917310771656777621133575678949769204586580205082131292764524858662758844767314889120686181366147608413197387427354118366911067636234101416530496181991152214659676407481241726468744671334478943702373185641309130558829693155743112816338588043383263111021294955309464901980252987935155620365633297188330319552801196593505020756677147753378889200229813263279519822870764202325811174926422117997236322008827439445341235622222895549996690751003006669654597790740864599459751052170298037831942916711764705614302743471024670955222631533781814772906902879161196854243758700914835762472323857726832847415019676553010088984822316100676993100584344861577050969500903004596629422164854747342710925397537899517872898809655738682894277445584238529013383192200382974397285164034783700701328472942213823460347436476341358210462516345828298796479253702511240965116161969438252799725488994136572000610749919039078707982673011061257474224541398956025646977061869183957999148202684177652712256539148861361571252390196064925589415512833763568510265221049455520520914292625731302647934924140587563860695869791502126616998665042223850900105154385611348779897062716844474223078804186344937681434485171894787442510923156301158696381215053324865367371533441065989175571465653729656823985409213817963796338905020340851049657493638758040485424203620980349660991227424875332)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [30587022593430725945529293236460726,2047282951019700642847627868058064464403646,3050424501787622185336264350980,36962419632014162533045277428394259212333891350486788061191487,302798552621148380260921295648226752467615307771138491998200585550,3050435389646270299072333765997,36962640356281435042158669817842286166984765783552960699489715,318452652458227530916483831506218331604366614796766179067671265198577151303109,5040518369665387975192694248401049290629766604,312682828408785786175215194687046676060862064546664597222247030225,1897360154932589776496702049233054173712211422749125653909557425340287408142966233,2582550354011143915278618779563902178222856544516058320864734883208891545944910670836929303928553965714662250330016112127]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 51258918138110623372057404502607472161363670248639089886675104600391936877126591052436312816655287151378238673388557035863130826993225941484083585757814294440926972319676474043205888748001345975296240264703936053472116506199012267643848856384205425302715830969091567586708251192840341002201943794478385679544067271248069400142498348232280491939291591842215009261078727885163328516921681253836852109673012615439746620502936085299067577243295296125041006047154172105592762918434229240211360077471789467379147553569802303081553175180556909006747830433440131013870425113505027091979748369553555721819942974676727842764919761380682643296241083486623790006445873505678647527153519867535625165402455040588809145874889819974229895789241145068453548225749127699518505548393174749850915306418704728742461928543219194071825660067090857641153120252390364597658618526326412923505403488136808498036261861958023052498365412839582044420910459065542896735957054860871936091882444030039335264497507478273692759595399416173515561323390609166230760108509804819116586086178650376831254959110808691474777747969902412339649227644987854341099178419872677823885271087735379213954696744547038196596224551754100776517345330935637806513962116742221756043633641003849156483552770578598621936151108509431585099787442057232616626932781167036046483224076866299848774864700767574561645785218549040096567685349296456931103500561628829304212185334474484103202255168266456899613613024664343746453856982457049008773839666736521074578903367494702931089321986961763223530622079603061568693661399189016873646447178878798255022925611168549638259209068611365976218371592967835271047087952520476910079932662140349385435633547852622021141921147861128468083456045758025247182525557321298477568220839221981170627362349125732204545507143844132151849642051641894958580404209750611577473736261508184810108138275542901658672899227778236455205995976130293502062614030174652850206553850845556449990762103246695885772044951440795896707515359716621797657325310404977372728980734103817230290502287049881087179426769668019055457987782486946949329527309421247937866095957006016082882167905443239410318027126287715848647771742342880995985068452039753112440365598534114678833366969911364679487673013503576125294831088435062281581760685335667154185462507101080694226133624492545355850397893075964617891697159727268666654131758299956263917130662862628213268023850127970467013508096655157238521588591828936490290855592308262672017864694262343006619934608856886900739507488469807495117763392988584872037675539654910621958185304941598555905063358401678498361554995377703275491832151960709847690211554389805885128803411824497622552334563469915856538690400992139535882790556945336330738523710808210878600211749290496710025205080410299635332991472457544268073262667890167602376028983916)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [1881896164924625716232035130951,1881862310573575060661037981456,921959083051776315453099498068890249783143411514531602,4512014115236103775831973589176200844908791841357660872467,696982703574168036743981353024407523548995,2480524095759717069261693016916063503546664097133328449586799061688145,2480525742068111253431213068582884236093475061725977771267604538122099,146230577040490960002082851671205896057,28272936899792465096494473698638448577264892920033845334600890126120411068,383166273804511300706059168397810550215973400537096131,127326163064359603546271960772179019154204659314944492538729210665657503869097013968035784,1363683448973906604332367978488556522101235128903361518411903746694288464014663657,628634168309064074967312709078159613861944181414829694740327194623]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 36233544293574444802104059370090217131518709321095069648973012305588734780548394124320930413368938892318623220159048574773228848858019850740860890468473572042228866573658670751030607824625818176332513895638739662736528026218370571087533227399592045379465213733243790064495770135154620707006391389721551765417802024465248144179170972614698974596151495425567715115675248757654399191402293155246477227838434311067814998144452436765957771742311430021754304332723720853283042501171911521885566204055486486825755905243619387455445320877947309045729121380713976469709815642443559022233202663595659763517648995228995017504408507820418277712044529508077974019175857086685914864076109915684173207952116796728650553427335638295108293689721001279390193716970305524763428527456058692783864458576217107650656015337015858102817663897363371951527773106554736988578782642202737210887635800164298412263118743906195352290335800328284399367796915548928718126273888523314728302087339856838712339844961362212750598155580213986509356681540139468021949380926943850069365254739747128252228054148026532935244666343351007455841542458188464030306244723910343631717241718759678411876263515030749302582094323730518494710288023868746952465355263091377840277986591524384420656973121020137563242205878828332907588347763686157775807059841934616131073036822059785191003162940115614054793717327176055225905784158419257583510881773355092123205772200197132270557516542321188639637404272472285078939995229334218492723742058118136131929409682422928128724178810349692945190615344182529979249330361842839105290339533014954333649322444767408860850175642796541665766243459661265244655839235162771219498604534239495578677730683096249071869564253291905634963160000587800910543188399589505192892378825171346819711721112939610933447988492158281900428111203793085806800114061005443264182576327276391907214424760696767150672912612395430311839685841434362101281823632467964109415397242223039872189265824071638615256712338948336864587181126599650069546748960179447226395321930451081117682661009795562196389791576624172893154769663230297613379557435827195555928655764793041903477391105402205860738084240087577268381301827679778405420316860974977310312618008494876940567659809226772734047187613434956796573643667566720242289548692738680196012611107631058114798839418472461037655527111332152983461200372989554724636698033215137186049058758944757080157611528136085170792739764824317882513959970360076451423756188205559065464932496642117797881409909896870476061630464518987048937694720173546018505753387369001142740257269521513086965096340514958664501315972566420550667279185027020439824432893912042698694160919225512006076399820252445770807826863854424110583689063976258219133475533365660686443159713377696008189596081781099724218958581121911863326575634935524613166299002453670236753925564316)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1822400080191955041698662211642,421286934230312888258737678423904369278160898696458974002210594881,4512050038582445874612288942687938156961310451970645352865,170157816987490069197901438281520669098,199037973803076312851219066333702956256232514476590704083659768556865465016797,2480505992196234418015946364255433846047697143751159173999664113836515,7343339601106983259803490378386086361609707079306457150267109340063173658882395288111519566848511]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 80991666837968998611672959864646555249797015442652673929643048252641281554435477179458439240488815303512308065643213411971478699902587300483020630829925556823938872675694290050762529084497594644090519312393215825794251503397752718728065270415614976545268450912116886095091594866141666121998123949755405437658100551552912097109615650804484711019350134365584387640370411158198711387543345978336998941614785836015912236238060015923412945356032869986820356807708503906714158062061535908951922035772781194744560857706409714167546280555737884100950858792572207812115731754216304120546899779398482041370609712939851176015520683889262801980867827755307505715328428994215469225139267591034504924079522121421506438087545060502128821141996343782268414732589387114421005131784920788865812759235880313388430029653796449498383413198689411429854605336374911271449752409371841517076645541985696794556776311067364750155171003205517187378813735482165343747002402044947523433144195183737393071907358835687574955344789629288749933041464928420557505209849207471035059506118371661038499248228867954874906630517716777499059082494183723617959580103514817606780753027605312047066990812716006971477477659016412731658811584439454268625597536615281851655325285923549047839028551580000560235316508077248639516871565450318968382879043130027151133340177013554322914469242112828001396158403462347063250474280290090937164709140999763207895214281909942576932008024945851466439066156669718069426028733444256369776451152179782605783277832990901968469741685808305155981082373973686655703303847289177655823240399177628671126494713656283149059768413165167200548110696910526588213047864034433456031662013615941686197860413499579902432492640157239087496592197057830721124426593917578417518967039591170714641550836050261431441062657662472140278660190240038917245814786916593817832829594031990220929911926925253802365445138146984462945011056107304292868005100625653046668613210003504500030119443296941401178772913087298577196250022784667921344095638343605859661491943292448861367972101984679659027836934297733143041766735956534096571666549721121696833530220387674687611695929106548845453334183910933742000523554855951347403753601134837623745026281896158387883562615081976308231073869050733665858331713983119368569067164853648168864578456186976485617382635844196816222002100930174468134774582313858701531231063523799267544469468297896393448918940479851229732665048907794524427540834283850186953645612851510033223642048179954386127032688039426317799425137312942519224035987760901316916706858318724376243421149685239559188631141763581444601696245777456325933636283854612634679051007857316998292797698453368846367519816644570776244500682553798703276400656731725468928939314993962940174633161726641673565054707821304306730976)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [550782973051282199198238963522485454700775853609378624,550782973051282199198238963522485454700769256539611969,550782973051282204515394375195101096172093307712103234,550784800597530895848151071125753947305656816983532355,550782973051434653674230947196564433803836860431524676,550782973051282202521552381517727286816382717291586373,550782973051282199198238963522485454700786848725656392,2911977043023749143650709641161451295291989106696688728015288368817051,4512041059116386206109538913146830457543609838936718238642,4512047048716140506950665291852688855222574097240104035280,302797949798693445788374125058607777164351515913673337157276066810,15745023091536235725552870229336141396418618367]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1509864216202490211968728928899828896397710007119679421434868612600675417192074814516054409626820067723282211349054830381632660032300407473504610648002733930623518011224536888871886186218261782680773598283680502603756016866831722795294609725995615618727010595786775472652302813024072314451606556078502612938307499540065362044682271483605974839010680514427605464326647336670543044299116765639145225675102666409501785733950157726931601112312746059762666432221223378542339204167885390542277857507272761671345657670446616482799268008482663588279791957087216560756393338124339615873243230007939617795717001821699004200852187588949217854245827306863771388612880145245627048995459459487213797874814995781029629023858492059918450047963050931079781309065041822516866674563359023091724201174561526203141377561475339162467195013855823413357441136835979934019992444221778424209223887570585262035644294146084690056564377243610380690304545867449442081278720218790878708931164011931998433234776440819447172216472163273681769147699265068885373178380994284532279801229448531524536378477333930024882034314035995838216575018769204120796366801737066397048712576983960379578430206092621756490398692637426626479539645727841985015038205144905157183768172689441088368269650149843248682163011348245560640682300020944524890352648058657702073831830706166920934191509297239609575893930927550529736177492184620426233981506681043812355138505475451468367150826322043760500962208508322532113271833965632572042107360590376923697472278030343400156932139929383823069334748816204618751014247824551426212114360315625064181841276594205033490507313521862860388951871220121962534918199961410987895979185663296375863993562018924435579332765016208341690028818372187306976782764726984928732563990038134257897048491483159981526277999346516110143875412820236921748121973994523855228494476578260939097730664961170947624408034037395564030455875173921688239474323389408395431850131984437903186925034315960575715902056329177366936994858957331558380843127625174166597770600318318023452412594818552416094316241397236249393746587093393385807947415633730073193676406391718702555864552686674414334811825953029606698651598145071501452640656472325502024720787917379543784210097278657655512294450318580080617691344686286278405340449674469433516675600718074758759804683598742352358609639330192584480520033746287464868230111499759919097146642960058345420235126742321577496582527470677208032251682331151694937696060269602511380990810748297182556645002636178357552801948115741240847248007016844983876930332522205957566267804532468652072737015005402460064996554759156393868911945831120176502336258961128639278249100522950503121328931130372591566214413980639072356642622266489846507296402955409503636656909682536012101943842252614326396722666144070022480459858664)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [67234249640049096581816279726865900232025886352594]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 211 s42 25600 (Replay.Compact.unpack 211 25600 802414523298255702718424539740406155851067736200422024391756633261678648998265491635343817090915202133197541367171122398343743552071038947319298499519971322278300833714982163372012477198610306849990871885568035599566008589116281718921840973527963137696028055320593764614884567586810156688913274419028470372305864912380049983085007539646517941858698373597811893957382551291357690922442987718536272190775657976221457193293419990476752500014701050700774991406993448709927653290278057239531074594119955535536474404999399507576878961479221816073613604896497040877191414112880607346294789127902486359204277340597723862372790413083706390145398538069865613666676206989747757210461369571014589328538416660049286260740866754934766116439826752185526311994983245122609527575494846264793405271144418952576049770944907595511177852031911160228485642145530042826991549047562913482770322654635652304199835861748063815433323443301917042059586809943751557867784542001655463310619317918123693119036160440372445616767783698515513198998305842132221882082857935436018630651665741022076770751503492574451821876858436936956598153440761984849008236600453134717964326121)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 24519928653854221733816631719442704931644738872652865536 := by
  have h := step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))) 25810
  rw [show get s43 25810 = 24519928653854221733816631719442704931644738872652865536 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have bit9 : assign z 22 = false := by
    have eq : assign z 22 = true ↔ Seen z 21 0 := cell (x:=21) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have bit10 : assign z 26 = true := by
    have eq : assign z 26 = true ↔ Seen z 25 0 := cell (x:=25) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 92 = false := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (24519928653854221733816631719442704931644738872652865536 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=44 ∨ i=46 ∨ i=49 ∨ i=53 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=116 ∨ i=184 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (24519928653854221733816631719442704931644738872652865536 : Nat) < 2^k := lt_of_lt_of_le (show (24519928653854221733816631719442704931644738872652865536 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (24519928653854221733816631719442704931644738872652865536 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=44 ∨ i.val=46 ∨ i.val=49 ∨ i.val=53 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=116 ∨ i.val=184 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
