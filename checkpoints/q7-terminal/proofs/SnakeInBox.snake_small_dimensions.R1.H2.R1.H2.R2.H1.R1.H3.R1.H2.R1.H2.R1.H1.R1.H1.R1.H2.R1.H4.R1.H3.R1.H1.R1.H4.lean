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
def a0 : List Nat := [39464374272,234555518615963271040208897,28589718409218,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,50583172648973,59379265671182,59379802542095,332092513292304,340888606314513,393665164447762,464033908625427,340889143185428,393665701318677,464034445496342,393666775060503,464035519238168,2911758290802637288882579902489,46981746714,49129230363,62014132252,49129426973,62014328862,62014591007,278079800105610851337310240,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,389274098044969,420060960624682,389274097127467,525614076891180,420060423622701,384874976874542,525613539889199,420060422705200,525617834987569,525613538971698,406868431835187,420063108370484,406868430917685,543208410681398,420062571368503,402469310664760,420062570451001,21208928314,24430153787,3268289863133344099724308058172,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,521227842523210,486039173369931,521223545458764,244112790097997,459651433074766,490438295785551,525622667874384,459651431239761,490437758652498,525622130741331,455251237245012,525626425970773,490437756817494,525622128906327,208931637792856,490441517404249,486042933760090,552014168559707,486042931925084,490440978436189,244119232548958,525629111111775,543221297156192,512434433658977,525628574109794,508035313406051,525628573192292,244120307208293,525630184984678,521231599505511,525629647851624,525629646016617,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,56645750914,302267762492004626020765827,556419732115588,547622564827269,547622564302982,556418657325191,538822176313480,538817880297609,279308438048906,266113760596107,279307900129420,560817778692237,547623101763726,547623101239439,547623100190864,560817241297041,560817240772754,560817239724179,543220759761044,543216463745173,279309511921814,274910926442647,279308972953752,270508584964249,560818852565146,556420268658843,556420268134556,556420267085981,560818315169950,560818314645663,560818313597088,552017925607585,30506011840789780536712618436202658,398065358508200,468440545136814,30506893365331175986269552153202866,468433028944056,30506011840789485172599460515844281,3763492480381300689685440237754,27585315141255268490995351576252603,36011917996005155180735,28883389355891336869634975299932352,345287726633158,30830778016307463190435649757548748,111413072077,102286266574,36750057930947762262226,113023029459,102285611220,86176993494,468434102685916,111950074077,102285480158,111412809951,28883389355891336815585175990833390,32470161148251430588656,308312981921943310526550257,350530438470778350638056520329509772699674116649283601553146089750,696981373615926283982748220930853237166360,42789654520776706971639836328044672912589913509018668873912634,236971304111765484544889147,3723878398533872666546276143420,3723878398533872686337485443389,101210689854,33207976841616005435713,30506011840789485334737851785154882,83163850166398374274693694128317235811814346280381393734603083,2828570663971066188,43392550526511827632377476233428957780815012511630201286168926,112486027615,101211738464,3733781915305948501027127824737,11151728447728343269381988608708802159084147054,28558900489821163078034899139006831,3486193907448872443835126157681,3477198968457204082,20284875877634163164006128634532216,3763492480381300689685441286521,110875087226,94768959867,85080165988320244103218655056420966783,30506893365331175986258556233093509,27747505070471363116819264557584775,3763492480381300689674971222408,2816385695874967195155961347039663060057399672686077533884645681580906556735394201,409051883999642,30831174205481346995383677681537437,138852468925220766119874323716672135773411310178721,43392550541491856582177987249678012686561735664803939133821414,117305339218281948552615291083038276414679479228599202475492293432587337098053124351400763780699558399]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 60874865052621664184124109206969907956155381756343183334606601580496608616682391694872801761840677787727856644005702307708274172369427423374366367197941466091564362587683325134548780164739357872084709740468327039152541975766782850528655965287945830033476000992380930012336144137354166073446641434061443436694686459768683318774382983516537401164580571878996922921878322922830339201729840237241145096223137762280869176507056494083865585351847719869293089011963477671776573479869262578138199958050152645666679079594405986638797745003274469567261837439802632815729329018697861600026507543241975282322010967171683352679939910802068585378279875257242817042186045214317409438957143682755770210638911986296756240159280585332679969316821617103754478964547175650527697832010794193350928655465075031409623361102599150717268606217063503621293549130219145672825745305390621062220743424740325705857648815221978628500399992144472830341131460556142115483580418486578685302820828087142357301157485800791309475365848139999453288834205624736619394718129786293933601951226809282830691130042833289427146940752672790695361086846830776776676036604474291633885310919436540860762111909120873833792090618846641420110420760434898037356475484550211851042315111416146241155915258051643525245872689031545986598901778589830127654170500148997894843969851649745279458103820348157100315865100421279264550882800558580472119640390988606047378152739784879122290000086616980997121387242954683841779705436848173378866017953853283241065903090237488871016392607461116926213846787760761301035821783663371277490529760684743576759329007379510707019093666084983952680748609003936860144093872054599311094311917089860365484511986242586762279381617147491006667138475145116387532720333253763392548134257822581204027209610633753117302416702044498388268689533794889437289924263989900311444073725685479115728863100589692470681194975324487932542577750692394785919606030000120507217795515009246882483664024646624851333329500132960159968998421849781090634640035191316264924006747021624330231684568687773906899983234574360834652417795254725420710884518479972864448485764966160331272752008630061081495207076307299140523452111462920690383313141434487665542684315827064238172182608361740807629010131551924544152970858091301610111571202969226459161762192699927068505598349310727347782536835892583472134597286153146514057421888183318430979230239373725243168182149776288571105035542473330778250673552369497017440708638889012935408322571678033750045545292426580396354247376653040852408832546034361837418225212488900433481081598348760702088605565097633051144718296966193956852337948138956829385177390808007209527856211836277801055559724901278371196823711723234121750060282750661013635278588934350274488507119409726474104834248773922517667142536561038545314107129064470479362781078401441161021205389075458773589828511580311958759871592679501979270434507152994827494058867479169919280836191675041537218275075764446524902127121708580286396133650263027286856505708348901385965176783373654609388617035867066515074956688871800903192803143955239588803121335017285428421035810993982950289996653528939872656429455486319789546687431788426787921929407045834301369438005708790719529112985985118986569495220047739531810562354855743401590077926252585878217430195173870801105789157418490087189373824261822468687560437892214543989314464929162459660208462500341263080080056225073942474578873360985673062213873444408667399117382780818090128239223144112447536779573576414638960869464383356838338350789264858097508044327761116285402485557740051373195195075382321652614104785904209922)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [42789654520781091476551829036799283967086734138452336620179997,30506972598331164416485742591906342,3909597323735077415,30506893262560675186628512347591209,3050483746679072898637832458794,3909592900726428204,111412285997,5709671412661668118386673425865560719585219119,1911606726309908463647973577273,350531845228164002275409334753494434443321056730201702746592547589,4110115687248704104596461589259,2179001770811017834515887461132,2228558062140731386156382589709,82218968284568326028752919997367531795330297205537,309521907741522755330183970,3763492480381354750475570647845,5395021919021996599552656821569282219459522580965162455959,10385811967347694962967165753136025,2871563460337599764063765204206162432461470298076221874818629348856798,257530126738967899341624288,30507200271689680037104159167353848,85377239881451205838387044685610747531236406703526792299975679]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2789909126117908415549806943332431726821292714213484684696369930266145224068737260737840999307826088268976779342220808375268994467222625618438086412374672091246961346378580543748405029266667146938402979838653233951668648164131527205690600208490933206223347391081949765472448919325327254419101253472484257049498863586264246975956928985333333042570940153247294363634113481803400387181995003347674134016629562216363923515088902703483501486153917340281432705452065588820379028147054903983852316234369478490952690004537849641047064459249164765098688453725254040669392426495683927845798446769017502278591859210782242478988176833244416032633316606990472452774191397881944948233570719342891609317141221308001910690201483517806468708901009065887964232663890922033209042693950324714257028435010865508769030817677266566391341325831155947408308983163177104100028695721533492873754498331232162731912399634730603385396817316442755649042208663484981699847330868630798820288096339102301183069808517589045867392831491724863600700737241705265438866872111723307970660688352606952735720973811688073641407635487635442864732654704513640131118000903271372443830952763682855003965664116863589179309519270616350952642537808811225388333057970164439387639854448340894607775020778443560353702815571466701077517366660292691121684546039401678354576579411082533223621047640491990721884879410672868599401078886395576961294440952362968231451123535487335780384463734926186854918163134229550783491026084067194147061850887328428629054185873465473623141461935010582889455155423628331236430988513486732037407716770019212372457444291728587825125631890305069917413110964080721316930769173172313333708761330790026864276778076524784561118646087690511585675995569171308991793094165302256664311436668238914826795968147328942438024170970735359692431374226741714532296636857699931037052629902517550886248108879706045941961073416737757124775017021952330371617829662227848151214214868990004576161893137091728506427169433069678270558275170668561923090874319579712321441065988488211803684219420883005596780186480682946503144203382707593426953752144130035673570796252299110380743001009447663632530923466648755917007750280945676510213464346383709200886014799419347358052851309812588359764780420677898821645571525923396561233363070612626757900671991794379019273239218927140430350518977701438328318736184220912379076338782805281682970339792622456574862703980600523564266162337756248929858640381722877946225096425706029907549474974483885154289670219075323889969951988394647598423867415407032620697489567897905436637083328684247858254589825220733477273839812813536772797981835383163286066501595160375967403803047930468683913259833827427481842757907444521913981202202547825020771705098396627991290200923513089225574599815662524235666869797973631539759861544575834604)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2468265072335000610,3855294611787322431,28558900489820572764194748492452929,301055737060873274921718851,114097165384,2828570663970149449,379621450422038109478523985,3369037809532736594,2179001770663443881926211048561,2179001770368223919152820294771,5223331529321640907887149075553690285210041586730282685636,3603145811899356357,25962752096817538851023880478266566,305893801522573226439742671,33207976830610420045010,30992789678531565876372492133438675,39195907287,319167042423459685991584984,24795162540335207421145,29517817253581004346586,29517817271173190391003,29517817271175069603036,324003336069786156507731165,30108185121534821668062,3134852824983639264,3711348761659151586,3711348765417247972,26861305980577678693605,31584104822205959607526,31584104822205691008231,27451601799733551109352,32173968282603196323049,32174472690159777060074,32174472690159508329707,33650104160455031428332,33650104151658132018413,43388579648772437710063,4143711926126646513,43978947499132458472691,3351060798986622197,4215751927441757431,4215778316257694969,129756600833274,116561923380475,411265941476604,411266478347517,411265403557118,27452034198080779261183,33650680691584670012672,33650536567599693698305,33650680691583862576386,3855534333513405700,4143764709665117446,4143782303461774600,48701314078768254817546,4215848693592888588,191337842971917,186939257492750,472847183615247,481643276637456,468448598136081,481643813508370,472846644647187,481642737669396,32174977212080062010645,516832481088790,4215875087778288920,20771713134087215073809799312282907,2047375332365407694500056957029581749097757,3109936306392582184694204405023,4486062474086585632,30992789678531565876379095108883745,2476177509891185314930331718952,25962752060549764298616001279268137,101211411754,111411238187,102284432684,5709469946223156043013043959928746906203985200,1053715655224404656260171102906525287379524951521137973,3289475547184520608484455745302485130904182101382298322203063573976416,37635699906033354151266,92082574692,32027385062549857801574,11419370059213399971428561235814539223342290285,20771713129250330392972684065052017,3050424501049752422387882792306,301058098604371898172446067,301058541002038669656855925,4314011120428149486271282511313982060592841997069631082590258209756547,70711380146035761075478078728107192527401021224549144310093205,3763492480381300654490598872470,2069121502376488532259658396730630276781463,30506893365320402961618717065876891,3169357424292756897252252849564,8631972789051608322764595488724853165201670619470664570271,2525699947904613748608421696929,11374692338253528000999674354067571808320525738,85080896432399607344496919866110645678,341071498133640073156497521960715088869601622432002396093884493337729055856068,30506893365320402961618717065876933,745383749050159555478813810957275983949677660618397145,128623251168472122859643859377371497537420535829990,19554352559233979247999911381571048,36011990053599193241067,547623098324460,90989227070074885880168828853215634380662957184495,4060598090105047969224826230256,3603196387286095346,3773395996563116707417011787251,625341954702140029653950618343486538275500669309409905441368839679]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 13591753247628973290969666367058682954762581903290748575589860171050637136252203568265655791503896514527703526176963537736022232841682183136842752017924247346169662002434402524790823550568670495135318546473574935282676660469227696004327294381376344616063707652602486873988668790196716353724975308494705832176968893707367687212955768852782560935334007138735323978753587362665650537521707249140650032773611002336677153028289956506058656614255077552839185846415676947817591379316716818652998766201604010358214609567487392807463290677729912529960811470881009670657161768052059477426603607902003166985417684919939066879995667827367303919785411598393859597392253068806189477776529910894663839504151620972454035473541125959405656200559083612500580019416574989760081805543804934158398219014895096479876219873773299805570927031716750260141277975950066767313954521539035404704758328333866484241515367222708749664889656797200009557644864954899780581566165321333756834408715536187777095504337543639481920576925678725770563702190221848161433590729875792968142098586088133263249151353807010944752655914867660798082510926232302750604516823617293080035850313218522069541939277700222616311479680878798312971019924005449048977643379370917598515511365020725929384676341049270600301049068353641996591583712192132467988991254100830884665286176607452877906918794627064078899419147774273494032250001667556669584106384881932719849285049999657236057540525424514479527678590497304870494053358033994846891150622012114281340413800689427528702146068508971100589583206965415966837355230918125962791053346072194506291080821508387518375613037408714617432428090611096723915983447059678773761088789087982599635775199814268314008269025436934848735348500061624883097659534811416278107698333802722174877844550962532143235842871237814403599993100942905710402882706287772843915896643195826747404069595277727278876547508702944039542271752153786978101657520603692274075819807260820501699156659287133604893756329464983649770204461783361763915249657357302361816700697681397099419783689606085588592076338956987542239022381056177122648913695709118903786746782883510576857325105170031488361691101210896328395753175539087206713187250247880863105659428823212793807590423297553835061448687086012179010594549581412162687455968604365937099732203995363538622237376889708402641494054012723265725195675156961553074542696676486014095296037480517707134059891557322530019254001894212975335558455684593612665345479072093826019400169971408671249907829072045099103228244434598017309103224716503293381750937300542806181584328536892448186899365097660185431317717276081379572574371820649512566354497931369661972217797877010771703867494187053450785086828212311704570250735355230288415152513985014444992999575637797638315345305468368165598108546301853641083792785089551899499093481528552186328835112214902045909927114317153849828381152575944464058594380815325760040588565521382638104721175642035241103136290948123225746358293637116267944737743795132507953710559300879696632956984567009734660092961861772402693067158956507990224428135018506902567433234589132997216248617992953387154562481258150677418275253011672017320088369145566398704400179266237)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3981650504696469145,275160580959274943604685319674409391771,295005647258146966304593604,2476113429001218344078231377610,251482546378110312668206795,1916587273921850910391467805476986654004945,272039746142385536235869920,113023686369,3496097431305398786334775842530,1786151797918892209652968959753678330347677420553038757711442407378821949428831972,468448596137701,2416716486811801317281138251496,2416686261453242209024809801518,36749967902938632197948,2386998669362771676685198956350,2846466286233032512,3289510102780224353814264002859201244167641059166134064706252097066964,44195038634758821311869541740686687056362052023378207902046182,1050898964644139659874939377718158842173416,580902482345838609262438974906587894592927962406184478929463318519,2476181137407378887798102628345,36750256177291491481594,110337497083,383170293156961514337018986924364701631793876226054143]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 3429132459664511910737313988093000842370888998570457569255875839781310288281118656550479223254337215294253736895238834160602223230529095193819066012851928083452327816756907291088571971912894908816752797547314359504250592075687393889258842150296350633562824043884851202195494578591224502504755530524508774547562322237228325351799371933403181709813852280749413203676933426180818968452516029417318777244668731867814274885884884180797675437391421858404563533446845924576491690276255430154319180236503157429180043814453203509180419167420952001348812574188597707509550603266602859238560971090687916441685252502191478878163217270006783871701016074151801772944203912682162915482178585546866328002476966643289452485317740888575300026425808648189980471849971692326576868872669703365304538620875356466117244675802451991166229589902178003304518595766786411108820954141874332778380701449066039340133362911222272140091704680257329843933615253155349568841130761185730226591646771956596770542119824353045101024549281352723339993082119637123701039768739930772909630894068503003721442250758042668424718968798426627545575996626127323887716061246820044722570603576066930775477580340586635847409413005110245032723300272247507062211405718722771844736552697158308705762849689209019223740106798980282891934603862207906247408629870980641332631374557171234789296302799488257971173197637883592284995959128790351106049274929292324447639239147125626934859345466243047826652771679761316856069002416877142496627465151617559059007703512246045366521845792260591470867688485320521241231663191762254661599350763832271687133305318598999933467738751136241388707066807011847512611952606848466751909300086249512953384181657272884853706405757197187873462762670489565593038114485939556546339142511320557857724956202724825331444372053423546556893192787334181101232578205572206113660995795286968611992624310355250730182198000383318300848113833925359091937614440121045449370312532344583027574272182684223635984790989321051328639212663989450525303685708694552799088865555867062441260583514395544968702807560621714965144750900632000840461297207866821215637669277829172191393012416734819015946916768339215025244806259394098310809405650531291971183710567195848656562813896759759780649216947080776578437456685206571671261511014887776151715294978097813373863100522212013692174526846120262500791496606962731177256776341203835902354044130218799998294529451208721654880213710846516314090506591393369636366776323301025192354830424417738314550119043258105511775127151917443407372008863751047231894180759094279530044116607956540940535422350692738775696409385655936389656177817680465030328067068734708373800690056285085670836472422876542844790475379719836887069822411406089608001732316769351610437844608294155379289463126609587490206528489024359297851893958314416770010601418)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [46773717312046046712997605638513705534516770936832,309522645467146318597036110,102821304405,3793203032468739777818262509654,696982703330798930958641585321491863443544,98526664794,208706645572185471189752418629435693155,22717170354137377332263135847422052,9318680468489364821984563647182534089635374158963810146412,562770576952741699465128384028367423519485891932100727,102823270521,696982703574227489305465317472948042209403,2109658994280714175353414523008,1388496958548881500465190639003944322734212,20771653702083816029053481523878021,401545901518262477168129892061242413793826814617389261508137359827,2109658994280588074563848149460,2109639647925627311953611725269,3050424501049698372590720621014,3723878398533872666537954482647,687871127806771096188865425077134865741865681511514805376299866603,20284846161028591721209543445682672,2816404693012922585427765159832467665883468482272094508335367898390973763684178431]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 16036496129811621266356792544451072815409598076560414095816634217504246340190923411037365545607506681163573710929782893030280242193221489417504981926585705596087864679808518597613966140719277568013928878648890282119882867747906069688446556105852569135598464789879837889397910578274377820119933836277392758623825391064325474310977518312620710637083849974796695837998625329583361720253201343981446042149334013816835075204829603277009052821992925649790742643937528180295882161635380492953233923639994768103910653457451939800244967855435954245777031092574473761842616263500458658167738988239092538790219764226069446323666099274890656195165822491958614308321372104533067557600975771200336113894623616821295437701565674032444782354519532829149496490677792793235550914215594092938075894227231063082403764650403580345838071097149600851360526061319487936954880516389666472802159956597007762712669031068423960214856882845636866990449779187519398673673246412709528968227378943623912583972843402063388267653074446040984863732045110524682235271816262333481362571009388362472901693497920483387589581813278702021433288848374347649079713370298168066257044725514438879100373216436001805335011376893516410409151504851960680102224777531820302310566421769440289123373366606162529911540976204097238861170220031085155816423059775873289331282786799733579010591027083874987696246149074680022656045589195285882025864243952035436722685545064311926872604272806493971287564059047134484434272346329230166019401038589426492245396455932597633372953393722409252573004828680487288910695426575136007689000330902061380189720984609245686953686080531947688282439507609588853370480256218012703691184716672760312387607764545128073110052489429063999897185286266479131072681502547382860224617336537440606955471399217245339237360039064886843546821750711614742365963036809249661871372557890031568812318859018616256414370501238830332712148505376932298000747548323785624282895491955609989452099918332405608298667718172305325668670391193374082963075537083609383826629970936816456206582054406360334208108374079404915401959169105849057672642999469686846713531291015771514287977689641848570650262617766969001313764279083684955447504832962971517390553572095256978636943249959159060285103800700272251571717451229502487030847006731424913019796448757562688104551044906296182690393482091058405319246709436029667341206032583356472057144016192990316473484804536574010132026368077847147361296386663691196996159713755347214533090496676136467121418323306419540509578222436200377776740798077370066289839894628309073791154220461672182870625196024926385212604828728613842921574019313119262295657313334108517615946950358151585984389383332603995915808506430221714359736114153037697882516891240124908391782825249599276657940070941232)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3405101791461775909,102314927883056505791840081372924224602166291339818,309522645683396082896181803,297427631472515647007332947,6008103948468123398722365480517921933198833573192656329486,4233764126655847183,4630230433353636624,124345745155737299158796819110943256882761164541960006389308727161038966990248659284237254,88066090007268136586623421779071327465688742599627,44196019548652650344577975760580072926729326711079739017927645,981969716941623514824047884941496857587341894066032057857870195584301801129800618800009976809,8344669100599077686075235646382546416207942710736608453180927261872765140385871062687756067642367]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 1826005446137297695953810339691410616754020025193972949439384648591907128966406789483649330372397157176961948370365681819535212150659578419621069958414503173509011794894379822004136672990154846365134282841895045638909675142400367360333272013663790028335143890135674605974425130190025011579723763463684134574822553107964444314844777412802554911687580209562156604710314356845197862962752639255318431966919038787028655908855912065611512360683053584518370923102678657312478995824013755309641387081234891322989783703675531664133881213163166277679201160402493209002419063182883847233107660072352281748781261534585858140469500151192803165224785184287972223411923163443180817187274904859659322978751432773102670349804037421389477050614209055444228160751599291685815835939512158225243487237234468417838971356078857248538734464906409504885453946808326102350650389978813916899095907204520682516539487476808393147762497393705697192450822058062119501746918583879865447446926528357431466250158791644853748230045265167977542913880064961023643988222961106446472614962985795584211748590401536827946535407138730758035615642988071300972745623015701890787539726927691102839340914243603711798974449706507884664990501468186403590758906130437363405033549356326708505128444736916091124427881549504483550849104478094740081801272416481187858676423805782276769731148623560460349069327140535985028618056026920553349724571493757097143221518355175897029476230951308710917333570624530420121990282395840267564039393347043340679170702628514870964632802408392790019637402841940499291746362726744198554815252750291789553793506519007073230707708973352780274166519553132995222900014526927399445433199079070814449280278532333783567782385007936005539853392073259629908490213353856887251272838802969185238931531859353867609434338448124411702127374246861816582566903886401838244548003735715020634750919450762042465290583972904336300155328773108250003020333311061602774268673338849944466868548704002427641495190050001617890900321481391358007322979118194809330773543492832305206416102317595373564986066187712583602816508211900348688156702726748033102605869612416899478693319489666470722711529094448902996577457381393672055476071650718789379886121986314058028961633808147589004697635200873001115305804869648603889955810122569060094581807721877743278319493002219532017829534893007303961447691015006847073366985134871006760593226269287848498173340551714003053947785470951293149059586114190229264754089438546529716640785056644978685583147109966687631532421195758987752529520925368172855746403012538286549751184515377365626627695692059438840440156162875675583777611620249295336074526652041184449273077395249609013008342170008402773231033850614117478994440171121706550592478993078702760400477082121535792)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [42789531888202882317411517248890578039263402795774851076758603,297428516934245611226209356,295010370129103360006691940,3733781915305984529824146791525,24297018684414857143655502521945812564836739535405638891091766621139016831,20771713134087215127826616226356352,166173703189637101787670385428721015940,309521907705489559727774853,110339333393,101210496274,110874172692,20690533973234595540424794495196437,4110115682525797128192438312214,26616099857887435928833846521921392334950834054782770270491494358261865857,2386957563523451315283724344706,2535609509748563508814213520771,696979375635865440794415236090391373356420,102284238213,218039090035813875129055922540798884276537550306123255293722498628351194209745,2505892906537799543916030500307,2337513710559841927693408280022,80392091314101360415056021782787210102763183480290,1815812664945954136303359702414215312772505772462314833250187832295025611047869925,114634300902,49820572500606946141015398403361924548514487422669877196103154,734791768814698073425136809827607503743200893367097669877537665447935626521363002950374474388221079955599297850606276782363240699434178737249791]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 2052870639785750309934170211993965093266183283965785735073466838135675856985100655070164955121483864442370147102899695236884971173320247136336313619664156361575730266478765144502836301548905759777000066091393408339343067752331665024538816156136455057032226891561812453889187089593673413411281387811849442212449686620920574588008224953405562270392073995968785481606037880448725656376433762054781617979792925527554705167383750224829781896188382047900956435382175912716477555391360200415444671040616276324561082261070541419406212990347543405463396701120713792970934469755568266591802938225788490214710665437669586705304234981791255064574478221973181586918284216240850347300211198680165651664301837669435911964940493425513934116433219199746819555537289438980646895607409356971426203646812357074727074644599047175932824814447804483689694843065960525937717243015142307162621590048671535265999858193320621089964804380729802351799174751456395000717787226885216782485857362543366455014006337063279145401560775100589711554409505838694705097490690451805115826572127701552057202930130529409136044493430528335404083597174806612609171174888895649502395709682186268779037330163872063368052013892941364086886348559987168229973591336320327364689165045897818930479880152335677677517826515763592628986587814618217533731525297758139541403423643035726218323315677327602201557220008316506911668387054507312466616610986278479505160371921759334354941156234789467443146320886417511190424345859170626031732021294901198340979990335905289992281061047010553814586256043516621403263746659996119164900890691633359713124920404409758418799760783223919420547553246250806546296645005222789191545532096478696650339477589204692569239287155497499666306985708483275910151356559622712468162703219759046717938751125650196752900153614658797888151522580733775890996392926697155890435592523178162686172714573505559999615672183990626190160735184837069356640658787218505933745980258302170995925198239157640266952100368475603950032399879294518347114624387280932528401733516935383844428050165905909167368150736051723089215699423060922107110980907435643527712922949631790705792876310335364895697785601283384510888745375742547401662907290667964957631501236112486787298512485399362153314375725147917424822900426517369450261974727159612163689880491886770391973449625156860743252259379023799914807678761037262202418625352514886430958780858154105362642209557414943253847338925615291204525550411954307125131185166817901975220059541656469643049992046744340526271930576536039168179636793947729388930508817643111248357669437295730350947546456712534501983825181142580057935465785912408123216376659171625556770188970729324379114063272779383163611958733505531247314493405983407709390332769812544397168980354369058233501960689813715226707652396)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [309522350427347328759078437,20771663611649202150032199376641574,115168026342,101209382631,114632466194,309517775202462680950513428,26616099857887435928833847252672211000402293156625186628633004186228137920,26616099857887435928833843963535301669120686011522098595726165669176582109,2535609512109710710468713062367,231610794547527044422989137619266788409263453167470817064551045131905289461748,37968153713247926218332502201092508414720947405321068319088639]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 18770035122430519622371931589432360859853534167595273957681503839970590751045681969151711144885502590736886235748605500032712524646386956282156272706085403247394537416690661402523638729672503314491284247837828244885509829828932580418276964190280610725846219048891604567631829190095234709156452224083944840076293748236836457977147649649497402659701731270899279368561959329156171240519442355772437309708651717630136130234809911134787496808352584138286329496670660398566476451816283432331618998736716036371504712176479253292768052647560798212939350247778211185403832456261769586755675374549168787697961517932885105969771005066956590673270330887099111043275990307212902587967498598570727790967505129573193548124240899296684039408239327792583341285788196010430381019557558340282774287589661163300074986474683912886649186738389267363249541725143805479190988789345323217440247416482574893171262776209339574762069134642058290511976028408670291458459129206902948340228313154518740986660405073613907471048963078609121442692254990078060258115554351122460413065508738288840635883151018055936730012226158740222316353151898434187311798828356490899423235264803480469475423614241380667277387431252118002468318334966732912785043338472317031011303950494729032384554949225901425050348023815686782983822890330294445645156502899649930774398768394249151582369806768219197293200601271466098104523781663301690048513341529532164119883084834546118253716794301044164558934623207455760915383862773753265104104374514993244111649611165344776346353025148108252497230861371280764978137582276607189801007202072509225286059756682473423381171529474608137979708371713808554150187097485001670347314221648869002747252741181202801030258444120084626176968757771163732963613474313590259100199840540853961720151985128754626549885272251103159629360047370696882375091896693421802745171505038551743708582574772885248334815463867283284064726483129746880147688787790910755804522716985146123650249758208466504356254018727429226967942772362222213864216331290871687752857991421134830086977661399938309924263502270124187050557247038701786698687361561637041927283042504101725730408429869969311541608802238027468279864182310799940833634833214777126357684573913010357970568594244063961875190658976607418936116650953504792350098744276473302336201581599187528837932888851717943518872635149634735898280362214788839326785419010291670977908545482097473050946220581818123320038843127325723104527366436039619767647639331287826023808198517660459026367041227095722933540451417985040112758381920305941397236996842803499047564341705842612866991361241447445650851823531834221549166396511306735423443015426405412673017805343733925308955394797717813209118754380044338186583048949891691515411760324082991044048364000229)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [37783526058004213342252,114095857710,696978715159865378626698897816232640389170,3249035627183524893656475093134204175324413240818292778168070315614428,26616005451997562497182610830165325651316396621898605182803694039505215816,112486949193,3733781919438559667069225148747,308312834257918736895779163,3486308759976618446889656787292,3525797111177821447951516574059,66719191332542334490364205147570660516843884152331301272586685702123928567108227907268780639383101906,981959770173331079836806622579881363786823917610869901533178064712965519019876758331791548899,8044214437260110279356908710700501418809707017309374845015391411957060801714979474829185477353983]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 5018952414528917422808589972412870778927959631342019317294361551456896781529631504624767722299931901960944786870286699850026890063327638086482088090132950390976988237330555437568756584514838956036886841571876497365273841449094279765562395893717779835305500059556721530257584457546683579418568590507511376274347799588124834401762353989324858499923901434415360089556638528714750780793150294434085286135037655330113528349857162141697196880388806635759977003307267197723385250745219423637291985614826099308462555287479268737202749264141295134459730306778896142513149455828636680389250115998339396571854867904004772193442002704050129467467994142616207308337504727891001238821866482312230618641219134073994167146876335669923580842198469906472926003178018037365569377007401968504973793024046622021900772641495485799224445255616922299800967474797245238794582541733944503577941649325204840053990621174731086299626856490630943030312328906240456751793818138332087239332614720627578828798216220384135093281225694505872042416503710695674552093059300694326574591485908557202690488182935387078571667881403584512228972001570620566977174838038275409642924998349077493947784674983552879886156315798110521599643257662535827577778471617478229673901197138724797105772905209573492163664601309556965816769605340634936000715519317672146325806051870224559076979929529467039456747106835748715304109929617514744297179410149737635942053661900706044055598112771499343897497375349595478835496412767230215157810371899649019952735717080092020572152357759350451904923658055531372034539292483860146655998417516018558225177062699524810983854744230486756422679708842875410571396119773544273478136014502489750051938694509919659566564796826067962185803012185032673891652400242793802611795427693485897632715854159809711194589352163447011230645049542488184659241448895120054450931541535379815754428767443742071681597774712203077954757945180862823849346238649110023503491436480498725648301870995512234784419792771065857485808459351990899590217123255578596391584952566274372448543898349415010061126215797821716951176859936348151301333632504690107520138764439560448748448736484195876898384037335953572267369054438700732299143644926788507620555475138813031015318356329262419676959535377973300466347345096274955727040850359752486373976026632035294692780551633970022417138004330029600912393718894336762756315666721637344552445819938660252079078600989820988142943672624333312603178514364657620494268196150363627689012502122279679760772082940702904416124755388553859724500504688493314443027498602194801021007478983061624001286468516355530387337827139916447447095728449312977141053140103910264281220212608696761977726234306980107059836465015111266638792043250941362949552788453358822427586593782673410367485)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [169494257635361510844028435956245078646,20771415992205140432098727211344516,28272963831761335898260531584143170715185301819805667740848425750336283273,25962752021863400147132920974058139,2535592584787088904005767176860,113021461149,102284042910,309522350427347328489661087,3783299521305122741461758976672,2416724951801295813707712209571,111949292196,48414231881896463803577858042476032032189057571055859940106917,18466176837629571614000147156401085865495765676,20528215243840060803342805264376557,362053791872750504593878549391945896575529379108395387358598832974,3356875413852127404940637613695259141254370274556902031658542170547081,3477194569871139722,167502200840368185860295686196086317998,2900663432448320432,414711344464459639237382514212002407735850006414374501592596915191,4558058480440058872,152379966738916475272965993908755850793660573328383]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 40161454849715081383879074399635386166072263905820335790568904489884028963602485466597437379356593796915644149635728222485289393529656777788857638170140608484671591344949572314637780130430774170905345175340263640160855601368384497312294704205361522399338772663166133322885734832580708429265847190399408159080721407016828444927382458568515731222835652089075016421070789765460786552086994761388531742866614022578845633152986592773459741787050782435743717480402647159197667185374531181789322621076040855408934862347504984506515280325884707044923274042358127628879110286583858158301052073212639103810160396475292494503393428900768901215129276551009631185501500289137797772752746019142600364121038331963197669340896178338106689584001121770763462018145237233086269471422476449511196161752065000441801415327887946014573569577359012657247116109687979490660490065351403552425606151177001929739100868009353922338672082350412655644654947856177363607970435646244511445498959111632773032888618269219220331683116003559157077837512403183571130706110039670969163287920877598325405872347957413383227215637322239531423681320455480254525341119000479529741680501313860999463513556507334605130738803646022687494008525398823155148388599890237994548769002231820952868340583195870959359662309199928783999347701296498872344516286217800194721306836050615989951273533039068055826690511583765346473791073156570567093218027977100143097612552374270222133615304599879955649636653727418446156952561468577833386404463287596396019645164379642939291351644348625819131815050999718566732740885998635999531603114013817904420235956198483866116330807030059735575482647741437155149499219910510317221774659590879916199030180433481516923855712354410288219043835663603390642036216981955411609428924351637523649815412298255377326513546300118814350018285407668846752568987006361175549261537492845763765113434407614947662680897492342806856248593271140413298336911542658425485091449967730913679466832531542719709299062927825134109347868932510181057522992492381702849843143515809307616142176952725998902911448314233373597355151447244131650650164201084604979327853166790602666002537674318951338091719091549962693491810300188587895715618610247277259105608421031673978696308500626354850074308481058037836035505302359644482801682495653905282535183803433374195952918246379043171957405736073987369412853823157339770015369696226957673772645078275516511852885440702843228158053931534972040193896420906852855409977422732474421640479854496004934313371697006785357208741707965258479797697833346952327300571612261442725247160018129749286623378176626446931824948868494186028566737263662351267750817434635574709311624607951163422788730351749717170759774472899878917780604938100909414714008320418723348883926009887299415177674152806045552050593873944)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [233964330687431858985564340726730335286,5223298594381752876250010698508631207692383349225776653388,20203716526246518405137327590253645,1916613864160979947011366254238134029821015,17525992690126003298043480203371611,302259202013680962824381532,308312096280054001072415839,1911588588438081488895001273441,2828579462211576930,637609691696827972393603218332407269178972164464223331,2139403405146746744934171714661,36750112053307322606701,2179001774795568617424694125678,308312834257920928134243440,30506001942105612290022095569298545,30830500685095895032009041818559603,1897362869031305682240679273038018757943459943993706024579119042332654107024073851,110876402812,82955904125,92084544639,113022510208,91545838721,110338548867,3909566521305736324,3441099793833665669,3909566521306522758,94768899207,4558164037853521032,20528274693979708235415442967012491,86177916044,115169993869,91546625166,111948768399,101211350160,309521021829358088429118609,2900667845796963474,111946933395,279293744178296237845062805,111947719830,116243080343,3441099793833469081,543216461882522,268413411711560621195207836,413470488450011326327760032,538817878434978,102283257000,3367343204000553657863777166506,101210301612,4053699314453062829,2139419128709628192471013139632,3733769825604958437173826888881,2828601454055204019,2079929089491877701312470164662,213351479115662273667680698567716644030,278081423725371495029712065,3060342529211794655077980972226,3367337155829644656380692014275,3477168178373076164,3477168178370847941,4630195248981484742,272039746142106232361493711,115170387152,3981650504697390289,3723869935314923325417062147282,84567303379,3060335275214119078536250467540,116241900757,4053699299419366614,110873257175,3733781915305984538622387299544,30505942512520507894589773817062617,547622561391834,30505942512520507606339600282035419,4053730104537195746,2525703575124884535462131934439,36601799413621196596457,261159709220025824889742570,295009779743183624014013675,102285092076,116241769711,3377206820907361338047855207665,37340551996459176797427,30993433484724132335303426693506292,308309292032646041167406326,393664624665847,20771713123204816301605542233122040,696975387951878081210207442167602361279739,5709649634590590866137211279969364507026793727,4110115690790947402684741461249,268405146561409287078225154,111409931523,91545707780,3387273555357886358417650164997,309522350427347328490185990,2535602258555117275268959970567,30830530399283615339979525578433800,30830500677841897176270915827016969,30505982130228542017157719531496716,309522350427347330101257486,116242687247,301054408678979835053253905,113020544274,20528274693979708235415436524561687,229719520333741153487627544,308313424553731295431009562,2228553230422868340097043965222,2505891698054791874441326798119,115168159016,30830530399284500837703067544495402,2535602259293131225977212675371,2466273990020489103136084239660,3733733552221550857218802984237,696978715159736631650144885105955707692334,295010370147111160102135092,2188929472002876404135522215223,24989077518643758166336331831715128,28558900526089675608296515823445305,28558890615315806407566541582214458,4323598591941190971,18256347678913287934654244387071294,1125508632103991030462686182256869025419969172814439747,2505862676308218940559023154503,25962752096817538851017276697519433,2466248598445738116050577990987,3367337155091774904431989630292,115707258197,18256377389476297719883186290271577,3723878398533872664338930378074,3723982367187467326339911820635,22717170371062338806881139238249820,4017683700299801949,2139420337929748923379275769184,1911594632919551361721002009955,3733767407458171298334319977830,2139420337929586730020476233063,309521760131561166825891177,20528264790463526527589667650872683,115708175724,261158970269176840963728749,170161387157154585189711884206973068654,2476164204180790063686679864687,2060181287704392399250813887858,25962752021863252519130538699433331,25962752096817538833002884093715828,558584391509365,3763492480381354750471275685238,2535573240645719407059767666039,2505891693922288796991994930552,229723652836803212342011257,696981374102783336584288512231770889921915,1053661210185349227376045365359784155813661285697824126,4630261234711537023,15659604969511309263837104999998850,696978715159825763332973432498943389476227,3387150241382492785279350121860,4486062470865823109,551988664083847,19960119603223666601579153784284552,4630248025539618185,3367340786149004507199608333706,2047364698541441415170712255066095569479051,205376111140952779020607747143664018833,35274390528624593085842,85080409565408419409273415886410098067,3723878398533872664343494796692,3723869935315049426208776005014,28558900489821458297999871284520343,3763604910925408868345191474585,3773395996563116707419159274906,11062394778565036960462012813493161023825814946,19960169131705718057456368527975846,261158970233148043407828391,464033369695656,32470161110855148250537,3367343204000643734258934490539,3367337155829680722565669725612,3525793482629348993020049106349,3783299521305050677263940036014,461828554846755164491031983,305894982708768070848751024,3060342538067312797524101572017,253902021312825652406756787,3763492480381300654490599138740,464033369761205,261150115777978264850507191,227301668694507496554767800,3763492480381300654490330506681,3773395991840173693419876525498,168831915574386437210405419417130968509,25962752021863695313052498836104638,305890112173789270858409410,253902021276796855387792835,3367337155829698736959615804868,25962742186043669650287302456288709,2505885651211994240328923129291,212689218214041012613627259220384064973,115706930638,4630248007016654287,3109856503562993133419739555280,1742393945000874939382005333612955840816597,4485992089236022742,2466237715899211738235194615255,1355828522664323636982549404707485531645401,30992789678532008598214867998975451,301049833021608881235600861,80427705743796209186721612236208448990,3179184782133857213492353770975,4630230441943573984,15745023091536398202709564798879574753651926504,2525669720921750189614031709673,3981527350535792108,146892432085930503468685570847589279223,268414002115584923433707000,696962762638974782829834699979537490388475,117291216045439547748114315623153874312769001301503]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 44245562199330805387477564262717516330110477337908930448925109987702527025863313821601420280131848680223312057598941878483727062422288939141875179016001340669572670797053959690230808340302414146997880681108833645962463897854630382426550202364524540029891501957831571385820008509974554497851618633232306065155542914004059148159961904237424651630038768391379287328142555821609962881152622593206499114686963479574161093499497407501583485742316360430082906042669884806857342385602911489935390106200325470981703326939110452122997435857269953512613536220106507027585761010034484795512332673376337002272655331389197922672949975697987111535605312625403630642065905015710874767554196270146075527839319922479451992832441901032599105578075922732822910460579257169739024481974043375120364618546902748913753572977819905472551539763671483404562453809916965002987736972419222927949899702223752183420256052280811036686480573532300862008995725192127778968624648436972419543659930897852547757465813147682306080136298808629427125902825410576960039266322363434027013443745732647411610052809476028401114976148568506646162273321363337478879969910826440199898357265085645530095659588700529708821465382148445973934825635522709964284537562414418029900617620333275819850031183103106074594363819159383974352785884535070018709873613299989420887711610543331964485181367304675730324624561157911586486786127961967529967530657772357225693887832177602984217739918819776447124763139203844406751582814431679113050934548240877083384745964661925143224283790768538705953504985227045111312255924100182454408199083869522211032600869921323647469002070322541971095443205891617185244885994653596232337768023154274309904086546302112082193126353918397711660703195913780570335656490341976728170573925296095871957165268079838703995464311074735832466139533709366874186250493579414854688460213115894933432902355274471867244452197775977449808267637083788863403066696713691135996637055700755693112096120261184721526368332884744668440095715819197598456976525591864929834289492025373878039404515829319680465610610988616255424482234797671295950770995628109253426834159022958481415678116329882242915671852634979659802256531450734747480741786536715398332357103744124486512228847518243441835962369684152159547683659960606827838127459182506858583591157562504974657857535498252760288069710396336328779499135243182288518872528744619689076473408907436878457425228740317243074281279770897295472508113269729749436204047272763799126975998315050542520989401877859132702716759292737608153073836672601334953191356761128688282049520586895169472536913380541349119843733676783460831782152094532718452113863690923328844981654248750763770709314982200962722835897045743439792150818283739204667218447599047805737656406970258550172035157763463211364784354109795790162560880797786668087850486340948239994443197130430779512602342959203856250622736836952890664569246023330945747764332991800726733834735596401582844279663576682491549302902028382462327314187858321805418197645981779887290518206822965815396975449363814282791820712257715588458387324785520904864384330930172771158317730267187950658261491652717454365043708741401417406229320053193201888438091820097479055477662476051556802268710154782369953290342639674243487992334932205914538292115180871009184214479786420979346870238252263788296637516531647346650110472035245280446669762888815530229609543298494331021055742530559006123537947701558521742047244867738930641871772761294404593981392847784281335364687162355405108734899507936161605426296834082442213489987133690421135424111057039721504556466527627828867775717411776566317473778657529021)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [5709649634588562268607797672161985380414727680,4630261228268692993,102823142914,168167706273830821572112055185643939336,696981374102783336587683127520880899270154,277818063068330149456789276096889234957,305894244658814945802495503,2535592586410618537690994746896,3733767402735228284338795324946,4238846938763663436497638008339,3377240671421092814961251067414,2846404714655753751,2069121502376488532259658396730630276261400,189425375231147869802389764286326646302,2900654636356609568,23762162853617411597858,10223433859156518355135774653359652,308313424697861878548538917,309522645521213707139393063,2535607095586705494855033202235,1388512246455685037051962381156942803019405,27586206572935639493398867787687571,85080734133502650473727616095751120534,226643759113131562415362009980934694557,14273865431993353348070682093730044500532700835,3369037809536083620,2179001774795568617424693634725,80427705783404245519751944290551080616,295011108088938316237153962,309518217924320462598317740,208701534226686264848368706165713479344,3909592909584803505,696978715159895089185427939478009283618484,24989077512599129068293972283926197,10201053662684436758056521301881780821327232719390652540624,32470161148255189771986,3783433712218764044866279122643,37783490024808610932437,4594166460012504790,33208156686498232379097,4053593749522491098,4053593714894317275,1742395269847870307938294691155754140346079,2535607091159018465829089355491,4486128434318419685,553791109465520563150896050826651341477047288782563048,30830500685096632955806379701872362,295011108088938300935808752,25475914766627096899847910121711345,25477232093217512236695174521988855,33798488866542830003965,85080734113695608073625505294596220674,1137490388838973866107058302700786323071322379819296524,30992789678531565876357098164430605,2387020436816935488611519833871,4323721752278640400,291385068013400438760285969,16770857370669050256147540917086097514274006802,3119722547176363657377157424917,114741616453826454426903715431179524102080307308315,11374420037250576941037591464803903777348167470,763324407358723901857627744488205190002624765473761106,571760272498031798208457080417729868581984283356735374,2535609509748473419240485955472,3367337155829698741366789121937,2535609509748473419229479872403,37635573774458804381589,93182014863755344439072552008092181164246978701250,169492229374503421885751605616643450831,20203587728492718965585551045699536,281708053610262798514530258,169497097727333383856858756505645361108,251480184870609704674928597,37635663831053085714390,20771713134087215055784415351220185,27747901236672262112155390320617434,227318677565578017557153854616320649180,302259497341747723753039837,2476109802223597352983478249438,51428270746469863965841418960250176561554328071382629201094642,409775835325028911818532210332043196515293276814600565517493643263]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 388119932080383260109312209886977271330511264436441407421930772362625717676333832568303622142763740983715648309725655646554507728346188281131996676717158528694772501141823369008920454132630998541963615479849105348871338927558314705055079696775359425013784870430657037278476609519280220426315635313987265507463836018491233445725809281345052245703471545963376789763340648144503205040510357457636257711530695756095649144886060958017893223753471593467431450679257470451474148014895398906553290608185686635544380406413155044310975782015271545669904902609198226423469592840280156148017864778037818843570872510601656637093009613219389897962579332077435417157443437788208167171302952229550888043257182985022195655012595822488502789459036704053235050060215535805594370831037138612060286244308469751843049518840157571603362799119049789185366088371555808855020850217870943889809646836114977479014808718411598356793194379399767882292652835714661513708982599384017688742268745761401431490799593515381624825061883004047415145424935208249526800679994812337737806628109442380615649443080780193161695008126653172159007675836258222236497505622814108535353698838603902046438569931044630125216231637993539512819846650800826856080019737144560250863185212582070040859043522390548639824375093254525394244276827146592027790532944720766345608909104591050191416186869344020967017803494983584757560019095145175627876713680907102111033941269237784960799008480025571452399290110690046660981940675964649090905640116989367112072644208208261866479728139295481139211464819869952875356450982652325557739959946773831977829362212685313928849637744132576874167707697092652772900630024014177809604303189564493707129535277670177393419599721255882100423051165796716308784002954224826597561488587877638488191423745177493335012748704124815160379854261919144073521932749316314559717112642011712344087629197882866880519172680600716147097063213587950179086703658183766609551550935572477323252095808813497896544492045688852311528519645002592131601870950648979503787536875107268427463083525571280218740272237903369412578661420781056774357713705928847737710268284719721044948318533648273814867054387872453459212439701017533833807383804088569113133364830152803707825465474873215144703811350116080143531516503169538842261798597014372871009838633458404330553947395278847360220778795360142955356188499797994778776126988637337050278495110439344279619304795250715934869148891044601874106702323953591937132716308867256378783005429314867361586104869931188266214792695949983695509252467478403896887519487947102541904049101663043293696274333397008840634216889262894276025322534038800308298291094812864493027276922201816819768568985066635867749145298678252244098943197312794203140778681591821070075862736455647846989885335168104475924052731006027973944459360673202472347757821809258354269667928374155604388484808938777609721127930087079051905249286117586032418243841027817904388961167619658303196940204796439377730935078000729)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [763347065630030307131403520475063822968431990796626005,2900667843649480790,4558172851124185175,11374757678450801153642927313953569185716807881,1388520224582592377914375505012076925724879,301058541002001273374517456,35274444571820121532625,4558128829587925203,37340191303813672118485,82955774166,631622563905409290578813469398817653270744,3367453216250228667713392879833,23041728506161468258095874416715994,763347065630019418095662050444232994980994174213859625,37634798873796911343919,50825546362252632117148218709092444605999419772669796146620726,51428123614927877367555629664951562926574040071540902487271787,30505942510102213317329964324628845,696975387951878086046353748768245974444428,1889955792828784977570268023016989341563148113977513339793230644859883956038183318,127330231038771996693695957765437644546251907877263623321408395878348135919500690077428223]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 639435867821482354976178430513904540128704631514219462639970684854894622140233206422253081509723165255057585975097800318523291670333367158909289462481300367826647656081089040315112322118371828421817615970080795869825783789396714704815390776840975800195342575411136114120890425521966066508537560176135751655185633121516890240032332673629688382164019358331556281380955221565898065164139265181007977901526878192019523205193391996329967597586704185611702255878668088535838476690027948442403996528715106410577228923141798578916790790192513340668537778743014122463122356577797480070716867839897700500607620206504704161987489508415251437176312744607195010028840361844898264140798687894688984339964705812345865734793752315667021712352874417338982901309790980564306310016362220086342323988617394827517714538414723773694282662366795567966918691893241248797617796335727247446452774243502428706975462728276360190122998411279955889478306217792845618450303637604476160209563192537868808845596256973380667529699221554258700902516934990191419881373816182848929864768973657680061714643823093289350548553797008529851896414801688571809744334852717309519860556839828067968101023778233431574532346023989280234291984406491555104786529893227995552394216874643390288133354009221800359849395899065478654933446090312100124788224280801496965731264296358946268389904667746286225028025345522829287433779877095409431363829737969355098526431453155887319460225203823116232079049810168745554668121351304263072573811948530878167960216306972438707264677576041437922880982738070260342391716918933602798657359073076373931214098347940290981291908384302010726236873661513217272963596313391091217852269997792444791908830155009940295984481135590579334363298575390964031517450005599339264300365301329777520852353312680572848415355916440677032736863136345231946212803540608614109521801595149537835050554349924306204424733478557372679419936353040216994149979726012383362001406459763291126583867991972871729291797636098122687526466884173208697073569023110562340089895798904290117123877457104430759958402423786310844282031293670675511908954854337973067714140304322363902795145973536328070829078981417707978542189619738973220943979833221725773990855605057029799791773318426980994887057524580965106784720149574316718095357569964784282675622052354937381441904135008481269290934372101194616797893244704628005033862610269083162631540671205381835130699671111611309184578649794754905851601498201562182919205220228946512011410155557651301421798492252861673920414503466465912785793295724139892111098938106291775340018095261518724900358133346471288129353880806809060168026471378024515559619390889499397270699493108606529599616162197497718750520796471929427439902345224429611122498661601813086503163730028828717319979003625675696078779572149362656048123085984804)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [6253339161641029674034290865540008860097693031369305139742,5442013433725413540335577953635544120259389984,1050918904524400044521392013726347172653607,102822357568,1862074615562820714625625533026,114096777998,2436534410725430145578361465633,27586582918801562721498043783981860,228897801257041875158845100157194728124813530294482169592106886018316938685256,30993433484724132335303425351330661,3486192702064917774345849056103,416360263961302294027605376327638437347679247516541309272132594596,20528145920411066880804085843930024,416360263961284323036714700010321576653279745388556666598230240226,18733644194633106411679046253890978254909221865,3729330174547209199,204721639338257703218448559030244322290,21371433040333830834889057562995085436988263965719385978220293913371025787137668295679]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 6788341596592076911337244520722314226815360966094420069821625183362429599671285748726606315647293413280938392026970646839212676305510610507094425713133775100411231775483406555306597445908154215362624789651271599965844783022092930527028378822504755582827081651201497766659324603716292416761858103616067894133801206064352886707334062197105125531282018787330527001758090729603773573029909089816901363900500877911584315843917762321747691237185552204739559750106057231818229756437047812850935554344568194060419957214692886672199254750784605667256080816021117098479500669370952717342701594413156572013559202417601777582488833137207030836977713532132488601737896575525036346063404577185082080920447075053313034225129396704505767530520407561651894822634087180560813244232173534415898384527794898838414946750127717670758115422934477106915297332805006137172759508131807919731596960497912883912763993165011366854448916922524979638371121357361133050471458098299036617359329621384607155243254822758242135620590487413085329275438426437348489016328005748128737100841650473422887513094438403441376689234490020162795373650787836538333238602533165199240903640023376897629751652564897963594025468234509385472672647267236528250149415281978798503702192377031189632703015576817461020146190820409798119895724743717001208814886383795837429057184227891169108520563330047148504093336532109568286724770443373951995588773227578304351585559872493183708399374321702125876036194639018697112075294297074994158672766869499612156787438876746132615420409207203317362586887947135149420658330002450350837152154180195639725104523855703989428537674723206280011617060068521204363501348058792418939317854771472500829430689757613488672800028450988422553172163332200135714766049765854840417963466899845749281002593237652997360347141580811000028569103313175404068547374901009058687358931120169946528685017064138521618557121391186974578880179648653804345393461445802600269142744064894055619729447056819892179710607973373401006753928078643223315276226428756593557495181324787357415051396036079841869152792082770170530815383828640227350710292551298718934402721386594293672148348463609071155184345609117406923478951437682430218888824356615978195729748809503498251302186003801286459071871983314084033169778657690402484635618656968690057851829983518494737551091666574840191053230182370221678188053894632280608179639780819132531856577724099769525634888780420605263043521395178370169638725844862581956091436448743679478983528113459430210576876137640303421401404699586010117783670487713498972597938657470641777970113250148623276837564112250942450918146827435390117132478130038264929501871889382932651880216274266549665038528843310810722417651532204687038402737339730738087918079361968138172682596929824086059996591077851451194333465644)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10299118392886800373084010324998935107471047885726455311456,7577406312308981760639586004779985997364131169334289116262,472846642588789,1851340786573205404646491160354512563743863,1916598574063458259509621684160089956559997,4558164054496521342,4486062439458417791,15165900697084577683212991300057834766845226116,302259497341730127272029317,3410823282370841174314939276393737425114754502796430569723109440925092,302259497341730100159819173,2436534410725430138979679415734,228896475784671549603807860681289345930031690926623375610488545315464921132514,22717170354137377332263135310556652,22717170354137377278219939782110701,186110175648617515027247286822346829297,68703467738433672407884095515036768358368018458657880875347448,1524593289804030112860293174877901954887164,30505942512520507894598569910087165,2047288275153152534738951427538641332481535]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 93533945334635277862397219381917602046029493287112114900881768208280095166652909030910176294795248157019605598887349408973756274500734250395631009532448422526126361492164453472637905522181746962992011823437892200438828972742121181029179750302650498480375356935716185809565355254439861520948664757617362016404163758502892350418127618491742612164022284666909447501088605283395329081395058148789421260600085762194481861004219934349442078413858206161434347139554906871657809158772551387404564084424280493840134868569423923048076731863074763267470042191443721841679042645662455658635594668626585553450792755812220316905212539295264695455939830356802733176172835140114566375314507339542593370229076737896075186256692510436118520179799300953976573278606279999214793301205592219009069911818609115006554997993109953692149961785843135429355498291277725186326942875567471884673176606825266337772447282583565645578107194841265974766206823209742786872331443196880605777998219472472009209019024722350484906788148489192337355542693426550195293630689686731659416882265984757332682383666426019706940564906872511967981157195514213087421204230145739462222796441825006034743802315925219427080419201229870882135945729984652062835781920457426993027256686779695624761798531352029069362365720964112248976677777594942671882144681073987201952110678200627447325134076242541778177431658140219147075206843464176600383647007473223815438513034363536734743663486166526088475410463310951197570846760165875798255120421504219684052648050264539237541439903488416395920630338958844185981834086499592540365144776286169136986825759801037869548651158115094892856074050615911273780892328548899116315103667684693360129630077435466464120039106282720315277598825631252373688325258117235298526296259844337818918202865056959473087324684013433813007310629236036166210747953349062929484957638910561576226014293985576895392015219950990114662056257673583546450127907632698315214838249258534891086223256661013541325468903625761208622588184506569846305519915343681326708030045961200499843289340190045325676318857740996997686244669296832006050206816004298045863725999317441948842398408849652913110476596715350253961036383771793802763856487750788891615125191622038999153015053673570541979284638106974623397677558287661427660297281467197304852577050960794039032230648036888889307446050279703958355384827494051583656928243390829798551201790615105719938160727446020460879777690698874769020957182161627026506656635367297300383511883274427640868464606307681449332652384018089986955141629582985559342697642331511293086563189736764276446195490055049023167851173321504800545002102456806626902108152780162251528326797595902282751295822052611404620946706289910677591055392343627958248763128537796608467650723150569131576626850247563020823509916074484)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [186110175490105579411574844420644285995,5709649635920062161694806778472223415649054259,115706867252,12489468230074614684549103394635011351605030453,3387157494051966750919270116918,128285999087451177309632143056010096183,3152895787706756665,13738620298054461313885109186455356920329547324,302259497341747719458074256,416360263961284323036491610868632621002445777990971371206469922609,58441194949686898077490,512428528086850,17526121502389274152722544131092309,696982702843813091484814840602585442430817,163513948826715592325604758328233832296,23041728512206245416510369722675051,2535609513438380744113234325390,35274372424054317789071,35274372443847674572688,1875130786903619828538055515186443335401141595083652129654845732786074825183899611,5665048144189634991116334122082656076421509086,2505877188141015373096894738403,127330170330365495142860588491691024386011716115580502784377256050284653909211396237275121,15543241093600097252648432545305658207763949125833852386153213369151047973528727597055]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 32178929776712372967071098020268118360870281322664085200774717569232812244904488365471336700863545258373520681426471082979029395341187156792781601064428171347076252454034165994603837458817469430660186534862442359365166893861796201649678800289361448843948103961742577989728340554560699054647943559975936390888769736082857020817196397682909497459830185141673634697494455063759446856518919552457376723093934217231656337384479920187294257099723876584350047198766718641956972876622926453106731855843200079036545345516905565143534034146061309068480922800797946187789128922887402862230417594575064106372476825541137620085247816274048075141886910541090877274245317653427608553313255365913627623795903646392000280226087386915145342710030893474274262756221334373528853323164157899217892699293385905471550037836920161816567046563452042249134928235967135699960325843144396730168089443674613931475130133893696824125487440850425321033286165379188368713012847209135671676276216142089230804082938268167577988017779559731972746862293347637256930949785016607628162117665263140849584251299737962952309947712216267095273735203875060955764849378531043120614188034984492534844490985363017026411142881998654294609674870711563294139000780613888538499344335919150926607530384218944383151048987356396338547291633189672900396879823933283970215695928392821512139652408079878879926872498137664820515560729546251211078273878487675736687763535465662787021983605587885779027880645139548094475722829582150018249283658478502911248760397520686442113834742291531383628804165700329771033683744119020635843020651446651330521563559082099619952450989673226989254942136272315443502340245270340197790925493768042625396859399515883851083887548107894798412797011180036906287405015569206999807164909587297002166376297202671009560464912900896320261205339013848139559053511389245934264161407824470292048618544080444912507941436463607089686869650865977726204637991335247310295268790598340147685340796708288895075075681698025261942486759365089042083503750710978343062925305829403311872919880556962514630405189372552947970690004005047570500340653776083055044360954780442899804201074203585406201117478177763228504398869948933151463553856144374901870086977758435699243380824037950518229551309271855304593141979725970413496578843476031407258365132114228659307758477391770014329496824106486048478916172839058552890537698858573127474268718943261742177752879363618985814741343337887224342209914179710214297601987641956277507249291788133755663410670715852118194959833983312026097399996639486132450044478876498081566664783197755183666281717387009784431559776346282842044774640276595838563547076274552289064141675278253561924723521821098355587537964766731178223578824642801294573152490214124003097051072368505614056046170504888135981406247926127848439863315874069826583683272264342218023619585829501406485)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [228896475784658370701112519050252938114418064620917995574765579445677339357241,233954513109726622583165178580992700475,44215688136765848354544851253781921725171383283772,30992789678531565876357098969739325,696978715159895100070040429053114183594046,4594223630059450432,231612120114239079951443627547582555470113550178840559483105613382173199872065,128622001972838703565266767997045593858055806627917,265991427100954327112659023,308311653612226236653711440,19797890041791246993900453969014867,2594321892443205716,3723995678507222218809292894298,2079954478262363281442927652955,3723877190198438995841274097756,3733781919438559667073520119901,4107742508908589154,2535609513438380717723344646243,25475964356764217491943253638819955,3477168185889271924,3302963748040808974612517745975245550651088134913321097740805049070039,370281314855599764712271587342616023014817942170438236659849277920,2179007819424666690570567660001,18256347675286510475810356862956002,2228558062878601162299706585573,573444380959072037042767169800900028737699033141373619335542855337993824464604609673816958924615976825330,1838073698519741247404684099695708059278057362632085834773866004823507053270446591]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 2346131920763449693058895926433963482792518239187094500120428185467199546339844442118351790161534063427373621704463096939247045781301278882588072980846318429149154738001286271654311265089255504884707144998788551753969417526996631966578955029615663935312579702572783355726574069442793478906372206508084603423011861579360738238489376155478623382170890539573615132725776432244576363413410504751985867424543842949370414308832179166660799070712071632665573446339629717539406112537239972712765252875300093602427702695694002445644570921158793792368377541332850663105930684293719312277222283950826343746227543602009547434847209748009488551762236205509691263544821203248043297992201711801259642343058530291826882671343983666177193987443453003351329410853545100971705613248582879106524781664687846628375348265831517754221369214685826997184983812303790614046823327223547238358274998165361573795042694812634875221471281285938741262461257758917199593567500639795542856669481036022258845172482638526632774970508525999263220047212636575645379179198378727326085225019098266974025265372715092572195037937817585312491625689586350825272991328507652526787810950347980517731617367052763922983751631846311245983616627068972621480088755547917559603444541246110324605793065533471367810000368509234884702373894589833892238120269590790200010149047802374615686236100849147866160358970692839139865409220382416368187907979417950404923575763652833046921314692277267362491404968893818629883625028318378939701379074173314394169927741059019769598901109530010762234010802923517564211555721205089057853356832392701636525189362561113938744278240364971894504309252611846925329159235591905188050898054031799421200649355197886778427937924566251702422970505493264968353960830283604449606652281988270293898773359664398263056428679558769831944551596745167447575585686999579945570745709327190157282074340606010315016389498378635722080384476150801085937208553886721617508224866795236539119184040747764600867531586649929746861571227615083519679916542021276461527727597657972046734089846193749747906972031994460597128447478565195569371881185381990974145922355738608567721469862807495814165381308077506202691652424308969961063425739316104352402533974055348013520655348980162325306264495030836038852887204511066915845794595587443937799434666175322938695326466688808464261632310005545608190122544135990074632485296051663990460740255661669225687618906612671003071859111634480889037737269262555876217381480580993631397017713618845699098719636672980559492455639580940919087730688963457059934865094257219060413897276454817425999708274076230533897146046482667392148509907200891547523944518473926372504376289826670562633454923086247056500445163564779102832727861715168650578522331780581990774656254994543841418746868540835273669932078527272185114945005447637461125030332115192385380)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [5397411971243194900738650048891019547103507050,5397411969249352907061276239535308956682990187,571760640549546888311473613369470482351699302931673712,49217995226991310337307044444400367443376419158757612213154537,4110191854149645906175587267306,3050424501049698372588841579248,403193817095732106621118155741925852502127260204226095878360183658,376351347900306525964742867138630655078290510667558217648726151736010750735225,3050428136091370625695795000191,811318243473650799548487119374744941147019,85080409565396324542186084122766226318,696978715159895089184099233395771970302863,2525689064472805861821340201873,696982703249649497592664533680992438629268,1388512247267268692208607853587410241467289,2864621454982067098,3302963748040907054326767787452847758806726564437378014001889121055661,1388501613037614603097899950137735268971449,696981374102832885625458337764288428258241,696981374021653717518251031100181190554565,2535609509748563508813944894406,1039987993719953361225076880866102844863431,105019397459191629877923973835258475464,1388501613280131897320932084925565281907659,85080734133502651802055275002784920525,4139817788514937198574881747918,5709649635920062280552764076766525960737666003,14875226307610929786002444269416314046958779632444448242002918479717070177773449294834,1137490389061926846988923864819706312865911079387640825,22718418255725416337082434013377531,1143478891797942689320520689704629321730450437760037886,4305894281216242687]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 290085343177351975259316990017498869472003120819660307206720084135806303516323785428098463169720686471524873616351625825699335064063120040311419437472730167570978096533174557464028925885842439270768237456819614727621322664382755039209489558054272278725061632649411565632271775884584390734116256408656468236072928548977287855234339356916161574469519177385977030265756824004857939899916527908182354703979453698470044796108169814441322761801033656123437355852237923765233758936601910643730949363581502111859657603495710102366955926808105727940196039025499012336574631236871688006412244339681533647227815282045085659681988966999831773502807971750439572056653908358312529415875042421493011733365218573948457707069928376537593009377036139697717592055354934645343649580359509869718542872601189442815526257913273922777569259009681663435146934239416360148613752826341254244915524714917030120186362097872763359331515102983263062575791493233617690919403948233870088103952752070287486210820985164345240613804128568279097178353975085210143779436434752883759530935989459257538736076845286144208984877317749133951024247282839104818066190689778154470178599114693090179006350611552664832172122650319367606843620675711464630109439308145730005535421140357787502671273518413947060960499793908052845848554832319898224166548584335439575749913863341479123812979020163982331941308426962200097063230264461627264059160433587809502303069199207634812918557684620612601749735685478370579421731464468799618153885047176372444931307211014858624727311069911775443307194832594315221441991322545732498891499836294039151842929501027187439651290931283248050539503272100458109016069100844079193023483071417542935617332645207261234050042857717394872848286883899222873846300769527012650191372119599344164755087753918384544894365515985638940937882004125505270233462650980109530013760389603626544938570721784613762184954039288333070079060691938320032257416231370337661017135454195626983917373969248047453829164442037583716319839416779640017725058818647247593109649517164047282604646105390804397510087585222153831075015644211626841935712378395557918248790636977488482425710808395875627774906863075256887815087796353652054577238511191934465566080747208645002041677632722755913056901583347207924775705091304471637006383325825937286982315753188098645762276996606200886421954985523934048860974948082882887769866053940393648140741156572132000424254904313794981462306438946849743042453160202553213555477762088214986872493275690301620896402003962229378966308292606034672297079767225183427476581570726537321430039815340572081527550620286550195072321180464263063004862666218333786421637058104270010424099397586378869713128485304320408091816193077392476295283955436370216687130685218800510252514538613831274989700744062860009774112038215466855758399063646211818275269949145624)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [6008056057981980500054669865727713071663376841158223639854,696978715159776246944607985985818578269488,230707494349641414916213758238193409110302461758781485672094122593502231967080,308313424265465716647802223,2535609513438380735317409576307,77102688326059419759988004473973388663,230707494403592574645277239448517545688020482966789714492173881722381636384189,4341964877123040702,8544987157869528497487554035295820602542866552046082353816735161215521264503444341881781042689531,152007589641578763752864192777350162214816751302143]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 1671322096140729618881124267693323382982102380542173341456492987064740210013590127604644973599689310455878170150840430123875688189173270159877563648383158694057586510793851364910159559546211912737322955206614756075252891887821771506228742283200077033327855287386711503027750479803893055086040025338445639574982854832340832899760927720204509780654188397834879354795174399326940439731577841307855373064303126329923866049155328240264001578940127036471209328872559155851132200106218059067473361185520045363088849258015034214728831781633567565499314698583496915570167783617396653635671765437159298999392953590680097527925861118031988742715032263157089395194288597096222149864489186948613492325243791088900692693596490727938095101931866991605466065186470402977644647951163914023005152305279690508738415802738409519918262231821511531988108401075768025635131929813405953469720301281033882895821780740106420261706904841258775854441604558100553390192672164546066585607843924775701949702671153915903169747958080634099516622957195172736414796702716368970805398756402034544739839362025531785207416362630879898478559133028573720182934005873369762464520315978896024656512633410672572204271426169594110033376203396692678816883036310431324664119440118647574221965410860372418241969252866571093614791281242898746208718109610787331277904705203045932401107511398245046236648576400728091648175777807776635773372544005421377491512812799721087555215010848523697127359539123492719266188935880775008460289166742478818236725177279789109146134886554543657905394987133998496776495669078810699060117731342250064980312616008951036614403361139796951761030276170567204106249902441487432633608353989995530113124844318486070024509155261828765799380717240464344600393106077277135697858697699950932043102719534691682372781442015502260447146721731510521973665595189756792686757202534712552814988807489700511197012185239029330727479278038140908254464618307467121825613599252586130325014234445178007312115640996421604021647850387600869997499195431108851026134607732783997213486156657936171437619815971456056435677066033133492027907166475340687464404954387393979465038018604353143484013730414326810221815223706629573040869494783043390343861933501214318546785090971241571771390885129486458305097918830819468321127927620715582956023276761345517330409675408538214123923709180939124155045851316839806139881130176191869991016093277393280755877489221124353222682124610032250450324538867953035548146537685144341995264252153128872634121990894081379245938717948047888805184219024025089310170968080800854229092023552673825747465298449247705226096036216298441260867404727561259662996323158693826303646432460702769129744594988929366929755307319697655432412482764428257670642940857016140124)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [265995560126508718927525518,169497097697633707674127224990917900008,10036386238300503767513685159306616903476098799,3437809561731836819384186162564367728508716316007878868403686990067507,15482517854853848638992074184218239485119258356897559631193357280355214561853233870675,3525801946881099906468214355796,15543241093600097252661596581617075348507068186124599301232237818971262659661012809628,15543241093597336149629878551932655330575657910681202111858855773996594833336838830018,15482517843997345990109571846177417331734434459380683902729345958563376631621376980978,419654487540649211549267209104940662888097838921197350442417174527]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 221755663099255904496980301523485359015303646450159839400162612185621488343979835041720509605764758711865607195182588921156356955111533715758752670105374787777462596032581126923291858324410846711520311716598409798670911788084779154883375581898211737230045559463296880784769622975002318899628080579521479913160678079063642597566519526704316041141351185225541471691098487706778035435092900814641359936950560537344723715278109434956477190823905144799145147958146150674238073025390919611344765228244747884912182330171335759916189538686299417931325517716925571226651559214677767984982342080249031394633015891699234657256174913581393005899538969843329942225065514412788050498627176025602529298483330221259545211619850904760831931057487008775025485666629472028371982937847108507403380755765520609800559077914060941315089826412931366438917234685184583735621807091263626274347607535914666927031343293810565414820613489272889950217986980974262078471298807465124664232474466420284504096150934282678317897164244564520887683331427161261146961209907041853860818281346417507823340247831044046317552080955173622552428454991423557209332545527438730824046724516118892007696284630439662248370101486234500823669839767527604159033803432624537329996880501119255460982920532965431001266914021170275560765278361068271325060961132607803474822879165153030579940478370836192206301941461950529526776272719559399426885392988115814825116590473156467229963431228066304544508362983010780318122202805738764537523869705047004224974366184855467477350007090488324259437326484088736988938743487356624762012822917014372424586758075087706216278669783980954287984488358683265893748589018242840347394062340771889572218051681841622287770134876503479724381356013130582224692727988078177713157905217034651953035165427619967082574491529976622039214179554381401265633578997353192142572264512474024214088599663863766980121092782523766180231185423429962100845323808362509005648515222499359293972699703790942749124506588105060453871965841554872235880898632855685711578611492307930029588414983011873932933050147352944024532877492328213141252018518144271847088728802170979477684135474746562990141709119812402156839933931500275472469749896713440525008567840073645520962546242141450427013022640304598228776304672081906765579328461159685575116026544044006364282993626023377073259970254833832482822519174759855146986979835420094921524553948468513312229601151927130497466138157809750054321438284122198531540025202150833981968304417773585257277016741779021785966117379160458698217109867146888104262492687637750347537699900005829978935156439763293029000435347621495101122134690322529549868688859990956153685691750854282986497129007901761828664714766801432840182406541074255759272282975254772039910437516832815363123966849284613025046532204287368)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [419654487050187767590108892437286204798295443165512228345320224991,2535607095586705459666366150881,3377255186353266526451082475747,19473341764272217500552294321600740,2535609513881156612091100838119,35274444560822589339881,560817236556010,2476109802223597047312802494700,631625224633337783838457141342288332077294,3723878398533872664346716027119,309520579431803472500275441,37635916076618324097269,37635916048028336601336,37635663806857926162682,37635807867068273146107,20771713134083672740419935598295296,261158970827684766871894275,25475914770253874358691797645834501,1245246174432929026061022747732959476967912064137607439,1388501613280131897320932553352704697350422,3405119383647172887,2535592584787088904004961876248,11374605215990840502853080362509074617657342237,8544987143942777976030250785111078553191680687824458561750010599185941773998629218767074809526567,680645161547571199489440275286449560631593,20771713135295107641551540827732269,1529994602086104729265390968916284338387252,3289483775310325819895979990394677644079744200569763704241972241152354,1128513115656149547521669260328633063972963357056580048,573444380758737685475194951051719534574790630790906524574078858045821050829066358762199026703878414842345,275160580959274943604685319674408876523,137392573279148135108542838493110195449309679073783,170161873746818186858063863587929963007]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 12039276140001331818747271637043157497348858027665586524757035165482266078054517719654349130035461109761500449771392258744513958182452877985011287363968542451835664493718070093565380686517002870538146246395591416597296018593574537819990529441251021583890673255216397778617338362921138598858083768528248120146324328035124210742713120334602682905283015439493311359039011550059463672921217077165506088644763911535263945820070877623871293953940720303983399435229911381511517117728041992285409826403871464342282525446921010138047723811833797172982572066587921342738451583739555595399482917592208122259575295135855202342638374646747818956724101040986785132031312403724244985748062593996938756300750460994830034619336818136551757334080617357179961964130118354315101199560516761533050830366993416562485974632398960485551069842674135897420999848165399162090531633754614189065025858310760605971813665794861965950387471435207794652858515506013066054001192990556346497462143156741014304306931905366980266748017993312385480775699816199731835233169991695351602751651468389909285902605346772984798274656988053322861311231489178840030479246801893582323798746071051271684960937551808004649985393630135962895961492467129866781175894293472576733911488714644970596069790281362616424057829181371011607760916923236333159303736629493667036172934318088593637547965191563780774879481277422235653565673072746270131199140745913124980081242289725389219323003181251784580062303556162279622169084167594577882362126019797175701918591571398186865494404003427107394295544360728602907367272997939764338431027050105075170278333580226700984466826579033239104690543159448566662267932501717778523001931929224564352076244978544273061875863604656169150359075405674667339435129012415266049040423550095802864710817013898695307443053811946420027297219341180387799675478123342423879370501897863364520452481227995241304226110642936743823223002881298390526765132797245312181478306316306752085769708073685718424071244098401817373508053779419164319217777284453250297427385010776404765021215002462025467945453429622382267430343204695813455800926029516306458451800675419400396825184453797268392929810938420572929498653720031547943740269253702419632699292428345035074209342547952941244648336241397167349025176138948782634156708255970021566318183852661948898383378128772544770127169853990011485683039054659149705461272614704332319439468877470734610124446607648838787593206168564684204872137611184707505338155991458096161491241452251017818716357193321217654021446508247407286701081875597571326281615496623956435755645276540385406223612354572307103453241349324949339714312600428829155525587491054759570469455840375903562108362036369428622902893809926160809643990783090445126890725542797586191748766298562399394591101914679472624774815965536417951237082799397145910996935854707152107127816312539747642662457341)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [8544987143942717267600226426077559322725744953986853707500029891664035951907108309308984751733262,169494825839859850747184156176257071650,93547479394352573565949930477330470113040228071982,146889511369394916912506330647872027183,20771713103860527412232169717479988,20771713129248412454085742837119542,2525686645587860659281306335829,8544987143942413718175118910960437541881976702406407957744624959508744554355819657690812871260773,1043089250969569978958419398572252294958221120079854433895299363952443369112038922947656071792,1393966071437825365387176421834016080837243,1393952112840038273504167502346858683480706,77102688524137080043342485576487975555,2466273990020489103136080018058,957895584603745436556447862552100213195339542534535865,308311358410295443220347578,27585225980556744479288766868110011,170161873994446093104884662605880507072,27666078287756978340774833254185784,1388501613280013020013737289247012074175295,1897368296564417107248172090387832325339222591543219093901306029166960980020083675,35569538438201992592348,1897368297448123756927590575147090065027677316242001521829853195821878099858734079]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 4693804816637954133666534407672837536911886505204277938757416238763649081482432414893119311496798402745183789429731958306110251771168871370547316554110634552505404619685504749989390761143643140518957636421676683413153964304092411707700612566384567320486601548837220016670888180882559435830774367546664578611239396775507848115773381294191072709112489546819278106096544857650453242328229426152884905392109977059239271715944177013969970328020603581903466668238566407108726583628196221958692397693604353148647879781886004987254708038081533362737883702959744030874047493947362265791609148286199629905061271252617424278852149984103209731255343026475044904257591710830153706979248494642977201506827639446535359844992216671377142256558035575784933366014324915202584452442922917710760764276363028966618242483316925005494203171160718744301612563328342596945166544018621216796086353115630604156184229442042465423341721069776067252596471658598320812781835613481123923955615836260799007253048359546578909614714892841563579541598324468865248717715136469766353220907377345678719633139381496106240604248410087374212676221997969605918864458824847982974251305182116709485084841138715549535580939419671827586860886645225111189291946090015119440920339854021530992359104343544387841445472286968354630416806133817181757037626498637000781699471093770767327212683640013888349435175502302176664752490659824455437132725452904838737420360645756281938017098367543732555122810432761150595615140222610074995824029749992274849283743534366337099489044572737556301987376522208120099642414434541501357558505498832941920786213526265678197551514688948903641625639468352037309244105765446249229551304027552409468431543701915260862027729814940813716064669261459407066319486094528732800793691444085657736285719104435362935015278222245987582832151570855906023822444121274500837639439697433324651066011305814530471976825959493925958733891445564404640652070755408530803167703914013708329839968055045217934316002873202719305690081574641876843268098650852734120951666398933824781085178075506312499558465020520880541641038620023184512040704718049831686567475115961842711174921728834724981877592690271163994783116169879812062050823194161491256157017051763504209626851329676678273700157302294951670968267458905369508877770786423244044885507371601924334659794933111063750469798596181465525198063398491593937216280903016302669363184800043810281958093522793573349890551714789430941400851160419636559845988384736937082826640190668541469487794923042613980019319417628498921087737150992305336521592073845321780988657353651556328718859190071758171375977613407289376639128762796192331930185873701610922713487878900933234528419095639298640546321023326683732030972576020219374084860414370680182753013410436910955804168162503284928983695108807102466717869849950704093779773490363632637)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [308310620360366526753684515,170161873835960750757325718839895243815,15543241091790183007558659706419738008097140323047047782960849563086934251937368292526,8544987143942656559218156064482910030059786944052086171454551993740609229749681381914662215793867,20771713126829232270789476226219216,3763492480381300689676313410788,20771713134085296324112199046675705,1897368296564417099017636294948816507797735499833326889107897570385718926710848783,4594197233455873303,20771713134087657903736380098133275,1897368296564417108893676647709038367494191774100569598884041894800540843368693105,230704402070703823635117336527771462269345414989150877422559674350907976760697,309522645683371894986718587,6253255348171199155426061618891072164127484717834789600672,2594233920774258081,1524614555018073516660421154983380152696229,5709671412660369955034311818230809626464107948,1257205640680598788223002526686843217699548268873530809,70000534780967905701331105036007284051314200364847968096511934144351454398506860008686637485310524916,231612340970130407183585735244506956445023907713591347413438606898439545175547,225989449569793101389048068391075200511]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 68915705898951615905337061417150671840166442999853317866027848616525407470799038539831411279061112172862611922757726114025200545349837090135559604844075004202747892539224596356280406317932931804097842631246910232574217202359655440223998730782000202946929634145787015294286107508610034004467686832562663706185832260052921235168538368116413029106257262903319974995070493277318837311192144196514743920620754587924893526609518554978139774685472050291165913226194112418212400637437697100444744346677473477156772711424818000670625178251013087838540860325321853614997987310104920485016425665856905424692170175580346714256222544142199993917059449254958668358606644258804954720806952929075622666367291397103083308073737381961152441874693218597266282597832992835854057053407877944429334890139642830482927243463693963630633263410248697637277726328515757357589285312242314737664649575322275925710756534463362721379449724569230551603622809325920812407092596267690513134212959037627742544203148789513314754349406714822480598252370632655538551467460758803085698692523321697303767391237159341318402341488382628165998763164825837363874977911026569671757406116771546844463475810486426768036916280905301530207426253716320280722970469969751635838621135648896783455646836033770472249485504557634628037823741056017999710748785668724779309429989833479489894987979692325830420088943237893931384460726195706293367154254124989237224590139389829620629388410039823704406650479968377907291228828410274483087339459904158673327304066958047972115392374193768471860140020938923614705147623523965620992777978384081002844613135467653380374935278672464538453243297661897285764212682905915866464713343378996361952775676290169432168411753435933564556122752805268459086261702452270711464307130980208324014375292902149274419058193567444309434221531215409372153116840633817574238468099053765651813261941388850730146361073507149525356067214098811197098529868862528820151945416099087841171097645370012660754347104019355629084459717080446453858329312459079975199472827323616418325436129891635131656758523503625786188230912128126789986383725641867806356740221330140758324658549220018904347441650817432375157088173737079960704510265444123543896057452260692250147001523844295126020490951779909069175489876877093156880617051927496818045900041361521793284636420958796851878985910306852258354387534338994925683105196476337458516154245474475863563624804941895304945130236684307075603784566074087569798010489724710766316094528274613269143848764339867283893068381452339246123716848521161350612168176814695626791849363421711077795845519463769304842668688198177641721072021149270550620880391382870927835639119514229021340329517221030639315040702101763628883551385786353351509390991941495614336263901916860380018283768817400682141669824205628028795476809736332914100799332737916)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [231612340889211071657205605200560469487162805316044900685162725181526901177920,11419370059213399892184681947863272733923819085,295011108016880720856891000,231612340889211071657205605200560469394598025902146396175737553013118121459353,295010370147117771401084570,2535609512847940792173610352285,2535609511667114938090986913439,250569863037253999955964889059222503090,1897368296564417099015828317994572309551184989556014146235837586294540046185185108,3773381483992360453135567306594,1897368296564417099015828367049405259161948886500222622605367035125851382845194118,1897368296564417099015828317994563175165951671412775373205633109525667196606791658,15543241085455704956056999098032633873936372013382381640050377330102692243321479675903]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 18891323502230449317177117285086924436260447320551412934635436189496635151623096407218888686556150182872069537572555566398910597339353134103570758571394076630691445748121956078567837991707002036492886450633007199978948540172635796956752796676363962003496336346622066351777072627745226138367806807143545946986066968918715073454329976377549660698631954345487659898071742684812172288697938307869184349748047152364211145937790235121160450406553328033244097246682049794959400046946408663533874683287758032701248370088461188407679536327448029895334240554942977153833903568237085101240656565267070985317977529517336649344460312246514021450410567595541023938916678289773150288654537450550210606308788313607809484304080862136981460110874730313131682998253369138596091439148020127215918547239610151732973970104445777465747394959091767386191894178112370827429825319471755870561299562701153552533435132875045954784514062696406381461649160298831059794942955781917867887061365525818412733304324381647161966566316418652346924995042279404957386309786771840243618494376791939580846801763752767951507641976635399032328292941383659431215489036188555935643299915700385093081731350618291762634872020437475221480214911118065025509060884341608022177877834783041454023782209119332946839946598935713254016534209671546812960846565531078538054324506197107633161693352440992558920156918415162531670290697317710641592698617838627326231556881247132154918843604529786100701092521505555912506345123616749428743775210717243633902180781263403878955379109510969086650562989413536938050859048529825717894839146095926086540018147467168027782382701475437897559696824118504061239709638579267846291922731648731720909313421805242608421705187146895478143230246246572092566943186091295709410558161544725682733615175128390328292424312555086380759726759875553673296707012859467351346878742007423081454632093487911549706308171628001795964253168977330133032370083711784064855369905245750861965582833568210521837491233872709249186394576354106220422436215299441956382335841145441592736184853122572410705062082405294895133578437872425785308884036684900581248026882641505503171412226147589640917575241612263126611861821862387511706441916658239694541607155711457483735708574193254767837105674778091487622348892991693386472492252665970524665998132731577076221304850121983632539406813751251698082291502507967120516025024018074597120511766081542208525447535599325096665846957658740096824591236305407323229782735027429701816362141849297977637131207944219918550926403370898032985440215256743279859701224207258510631759410403145275656964889843824610466492052470694118156434869609754408371336051449982088751604810702410230025934752747050974163476681494661561339460982792961018397031229556564931961218137954503360672)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [231612340889211071657205605223945164793925493857758350726795332449399663411224,1361274370817997264504687130654354963316830,231612340889211073063864893192168507037239793930481714521761271394280749318449,231612340889211071657205611212082748347967475467806031573585934734669275120039,1043089252305325296461369788324654673996610497153071583901368027907639048853373647548018246085,6277865079894995139247287602764854073019141612483558130130,573444381025813475814036371575051406143108649128537579695940020846918366509607402839639751013822055760383]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 2474048771738700502544348429964986448876668534396608985942874578849631664706550792964504679023183245971090771807234368480816543326818354056852076424772229121183662061907314276948374044506713021950182702786961177702209104922662506040974585491007036263290587040149574410579345823145405426583891786935270187569392822490229408955581154601808501208445841195899814000131606907529094490106667312701145930885467047449685842598016542806710037202946163743165942539496575181527306000349162959962875058166748658879965574470292833897566407307321478282347993827592946314152035640680785614547401019631084856259327849338694464946630199367425595094447194258797488773376288651569694017792929262935468523885015800189654587486840924264938850831634608822276634243540751513422564624480504913053627547131178532364227445774134486406456808350349326348506703808889880548639962386572688707610446846554863574609687332482773672897387032777887150318198676461480298107439748018456567439041400415648233095432464091170553970805468649660297376897663948020538663821881257666576329385184455838188136910946667207820521606281117704482857616791536073583092891171361112109113550068228392630317020209660480944306243914177241128236016631120164948635621162067170989762334828880979901769725605524854015737534628346234818400056914176481822122404734828123567042078647518534351562912493325480119543861599216298940694993445602788328442571900810570836536480415511519522607806297703776065878688218146080294539284086362529013182166315494212205875870255946124786038985790330818065148630192787125333664456366919718978954678500045930185199458885480401123452882912873125930861652534437590484530612600954155407701161366164623404382020596251949882134624342679734478178939820439229034571488260818769754707058951244071618062819140691424658993016422493713266194063653850395687866873177440736063611496867557282767886318834123097698372556589404778263388656171899399051315326857761780021187274874050707435567702657784625477307526838437690467999479097872528272948514915265963236052109072113347659379763180689689437545584946172971860749537456599562527116818146655711534338233780990035111142002666234421591932880937781234416955316350400663175774630260634378874543781270358883495937295945332569405998335660309883255512731128194206588998035060428296559466068933404277108286867904949472542648032450511496933181126158888251463995375617773356227616219851225109420215712276258108476347977129798015432759606501798042196145699893952920725792010542880473639952215708960647515723945173069675094913951633345738912206979422088887991963771343203022000889959392582237497049838707443277353359376572168905382711834662441686287705872159099497704098651864007983421070473156536181959908031016867309823358894814807912169106498131453)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [28272990831202523395654981103584041674145266833758105001921088013759595065,37635699906023689306683,22717160465124173262914251029004872,275160580959274942571667651546674283106,3367337155829680722567013483253,33207904783986798936824,5709671412660369945128371881421107092804715258,1897368296674845040563071145049500919656870336228163253026812232651355296658539442,231612340633076765765249803324757224051433468466105881739903667934731117708226,8544987156377316073220478596551518775627756492821582291721392408755468879894733151513306907198436,5174273840196303125204644886426800130582266853,170161873994446093842898617708957189096,38483200973347375286083296875953347193714108809351382298939251063992686636939451342087146191166199343010239923199]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1824230028087621088950287979414200028491824081973334953036633024478037926995580018770066252188196543898686161318179749620007029153506943071609981949153210911753484065331933832474607839617292338898354744615967066595985596091581058310754412978511449794196892350543481355466740086846998275211081833563955565671055637653216260733530115655841330388151456978243018461776372127007638942211000108469192313155569927314778671500562663923969628966520687669445790904364793567184702410642835136288089426988752800013323547329803403447710755792235232534944546039567558204721259391058282920480668378193145299236076630480664225693695195492392487221407367137896697071092406532721018947088534336471141115598098056049428828264274456838263514480990479498810717566166445061449411108310643481537675824478541039454629906334508797281012772810442588246451646314387320187993038332363862859551273358290834217463455433753256190182607847248215106742393853007419542231308730047356382828337969678256327490183486921271843902826035337108965497280311370117621827123037131964446620603936836257552181655351374161918881425916565385451110532193577401680278676921392803874299562852785378295432073041561459800608345824711799993949637421788930721807563818221725044336895521664156677073113910833557146256073193616278281170121398096115488020710322822141331308519151805681932321627919287287866373959651540115851500850467099283270461570717690671356907846100122077580285471062305235944476965863047876570617406019417505639258232278078975638536429618894147094026023853110687828614108723481801972995723454984332331756778188827109369512397616930354858596039798408905795235854188854512205376159358624409233445483971136363946954477771954031775509366524817856690848600743427293617889126144586679806044074990050539190943577587268979488501085643515802653889050896632176819683998762504343175733264144773605686334518083913155250858659859069059181116131396532812354287399391240647372096075464705045075154677569132706526162003478167503532574906822971922819122665560241302811294788411982863231881056865807429362103763274367448177290520970736485583412845238762721595081553730324513795284671206543356008800052732228209542161739651829227959771222306502060939121381148604692077224512295241938532712687426672782399198357241134773198132536820297188280920099519017734749176797761356291251607681221887337292778120300781034709328041796800445875642622933305906361462080369186408383379131029251959130836936600601089335242846385619638291116213874568834765161529025115593870790303978607203578128190287520895921482176187669872567527691944479077168141057086142826977055142399567145559260161560685910658982082481912537633836616845099857026921829768181420497939995442820395511424597117560219950914174059100204729966717415955830469729744324087688112456931049970223969104959169404)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3451292822257828175384888909549938851716857130507464231007841717503049,203565078921636998369325572502449998206088431527942299327540799661699710239839,2525669720331399946787579741283,45200429436983025708340142688024247996882814741519479486202981,28883389355891336869634971273413751,308309292032646025866495119,3621195402294609050,14273865442630990773737380889439085324204426449,261151591571659518334747858,419648862546281667510978411426125491302644422270953426579605603625,3050424501049752422387882280237,299847991454552811915330862,265987294813891301225678127,2047343430893508856515712272018072604034355,3405101791461590324,13738544065498457930364320006780606677332411705,332092512814394,3437763482783197010497228544597920486167993194385260915171733266679104,85080409565402373451433240510618977602,1889930460990169692459743544116396609857160318252127392893094136349043045312152979,3437763481979654338751666085059231752665803606371178482511839152752023,35569466310229545764248,230704402070703829260969802793257226913969710378682737150252700214268805957058,6253159555510959643032348954434311786437409603081640265155,696981373615767782922593417164850371118534,230704401976339073787080207627137638600837866335295691599351024023693857048061,93181702658759106945141979157019665926672901785087]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 53960240352353347663588832983346872067689677986858663927006430782318891401160593944928052532285600233928581773771819360522030214385141863003119490180956989432235498689605692740681613468836093224866103367852172455187679628950340648339883158790619422401735435984498269987645612109722265650877981135779373581684212519930933548408485479106670300794974839585445570573726857169268742309264418555077349537453943172206893401752348110797722451061944258313249427218924887919011865254083679671608220608919231116479814189306062876307903124677387621859708806688575221392624580037515843340415594118052705016333982773296537964887555368746303291794995493555238433417355934437891603273718511761946246581417060256648420709120533013508375638946052110659574786172140973999128541272695007887541297675589331627211851929613207229079470946812060864767763191718714717333004294807221788390442273966184979663497067683744649594526923912474642690330499058048154522995635680562702018378859219495300298938794915401423042976180001432210778957066204735485721596592012428869460507078508831374249720474020320265852173302997867822122125999940962684340704131550843818110835572276515280909106225362325866835043029001185171910878382737581937285709376784737536054707439738371811087190071460594147188965548283375437468622624294005524090866742795191126030743637712837388553402613071199695815349406617670004233102434411347243118293033949922715494951583518079673710825654512017174880033209351703794107151010034421358985282039545346763387298238056127036024393968346288149873802898743562834425263026506893632928567275603333487557260389715839722957923685027384107214728150857021440656841937424059250948749051142127985912965362951937968328455710490116802648127130851958283615771924341555925576824943892234365592027427566551492621822264429010240318875464068411838458016027312497392286797818348307573934121807166417949324713840691258635401011872457279242068069239875688265613673974707119838793760684000607101622307630186439277402383808961576933924799684309647282554296969331946284066011817958529667594115287863240449459482811662474758962491525897120181882807637769294220991242879736499503958507900883245765993831161228403223282951943190988581093840847986666186686387795615961093183902672783879910610866027629333686825522703255910692803315335515467766151074371705422094593384175047137093828041744108225678092952292233806870995470088082262545930086650534915211464998827212082290552063568871091985962837953502413917767063867826710140551633701261745274967807596442144712941971332560334090311187303745537885567616378155553454191229058454908118044091767837163018447243877930164653667855416764013941845350900213483510283954244404562583584939201138978701356262938421903050312565887517620345699554484676365334971594067519912886247339959101192504971178055260744140762177747963460831984759606723782160748766127757747928764321)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3437763481979654338753493631307925079264493214397838971785938844698271,3119749143249679667988829718176,1388480343036021192785715721248767862261413,253323357365080137438922435254948784091156488853123729552692764164904116995774,236971303337042981392008895,30506893262560675186564740404758209,35434120898,464029343237827,464016995141316,3801475731665143493,36011575443127452583624,295006827147071980487460554,3909313615108523725,3909335605877950160,3909313611885725395,295010368921859365391845078,3909388382436476633,3909388382434510556,3909388385120896735,481642735683296,3909335605878343395,4017487970317321957,4017421996933465832,2720464469087766251,543190959212269,3909313615106950895,3909335605876377330,3549128999011895028,3693384937729836789,30108635386924524422904,553776128404623008636263273548982413503438922503866106,327677014591228,4536584933013066451912166444018519212648509962393869534975,538792912635649,464029343172354,538793987557123,4197618765567117062,3909388381899212551,3909388382436083465,3909388378676414219,295010370038993982719674124,295010370147111172987045645,261158675986180504375543566,309521317409705596817262351,253900693057180352771147536,3404994012745975571,3404994012746499862,551988125058840,309521021829217316309452571,309521021829358071515531036,20284846005062992234076530401068831,393660598142752,2792522055609632546,2792522055609698085,3404848873453012775,3404862071351166762,26861179837974454257453,26861179837989486642993,26861179837989486839604,340889142708021,393665700841270,2792563859868567351,464034445018936,2720464469087962938,2720363298985625405,297428516934245598341318462,3188794843964262208,3404994014356588355,4629973125887444806,4629964329794422601,4629973128034928459,2900529283439937358,2900529283439544145,2900529283440002900,4630107279459370837,2900458905568954200,2900458905568560986,1584749446703605406305039697758,2900458905031952225,3332927624225507171,3404862067592546149,3188689285478369127,19960307789452598288942206801692521,3333066177724303211,3333066162690606957,3441027209422129006,4629977526081439601,20284846014734398791044142944175988,3404862071350642551,3404994014357571450,2900529274313131901,2900384138241263488,2900458905568823170,2900529274313000837,4017487970315487112,2792522048093439883,3441091004450424716,2720464454055380879,2792359320372529042,1862040760768021310176846825366,3441027207811516311,3440890868369672090,4629977527156754333,4629977527157016479,4629977526083012514,4629977526082488229,4629977527155181480,4629977527156230059,4629977523933956013,4629977523935004591,4017487967631132593,543192569825202,543192570939315,551988661929909,543220756858806,3441027209423046585,309517479982482315373725626,309521907705524752689809339,309521907705524744099874748,309517775202462693835425725,309517775202445088764479422,309517775130387494726551487,37783219778036588038080,309521907741557939702286273,20771663611648759644268030440982467,309521907741557948292220868,309513052259431098070616005,20771366387544971171058219896588231,3404994008987879370,3404994008987879372,3405128185109563341,3405128180814596046,265987294922175630145374159,265991427100947726281361360,212794558642941571084339153,265991427100947728428845010,251482546378114711788472275,268409573888082164520536020,268409573888073368427513813,17525487604537522976166258582243287,30108635455098540705753,267204780931709796950394844,267204780931648221076178911,30108635455098540312545,552017923557346,552013628590051,552013628655588,4630252431102330853,552017923622886,552017921394663,285334240503034159461451752,4269929250501969897,4269929247278516203,4269929250499741677,4305958048057804783,4233759698275682288,4630221644776753137,4269863279804303347,4269685155697149941,4269863279802075127,4269863276580849657,4269788517574789114,4269828108046452731,4269828109657065468,4269801711714322429,3188928997266835455]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 277849247755843439130249786807121602554559502464309523830565915725502103208048072548446698677173884517402921233160664095646085663574059581575923208311548508646946944970172315386949734694033546897938521339010154803139637160325044855083405338933517785240317480341949426869001978151691975984429764155986647283824645412580773583150869237919960552393560057031418188489995694466824812164620542911107421257945931300808532721060637750856577657299061105482451946954508160198572939832595116107346652796785719077313115891051831709944022319753959188778152443430929028981232168647291951963885189908811948885991943534526228499521236961785196860150311946488100348763247750116613896052236154130054730843178867750471495644630006721676544518834094775893121959804210125117484431411915940676716631428447265922591903716133441231600834632200780079353222066146451807232264389712264319417346114644239539022157703890794851318393430076529883119536622467858421221384084795976603798108260261551081776247850864417795332838460101540155928498220969568133332814312239585810047329051898586383457466074953845095771657038068985141330592767372178924529970340396016494551070183954900536369765357224258257710981464803143320175937622847977417045229011424897813027092958932789339439215938544171370172509189105314639280674334760925794734169650169889281229963411377146249791851041789187248981812397141841963367404162034600124694844404886677537908972021622124131827972635956224522013342528457105585936843837723490783546474312653208652934695830612790337476131204015404778888621667739107597721404063971806234780675536608505055291753302232031450951333845506963885563180068016715289297178307866066976212377934060130177732785542535637460657815473208519997531526644686519972689948650616412745969737208531362412402286336620684998550534624968598661208482305021516539842384541178566776589828647916443465310504250101118600730490393187254163218798872908786145535497993586900648231497501583196229311136244003085642088341135462350222035880529706728731294909380416100565150966738871083456456125951250695608367413074789080054409857119740240932616154955021912979590742579910165178663506409877409550348225491870802923221670279806777702889703147413434346914483881646554361197882728126066197356290375968368433344171293656074125740704397317379666759745620617279584420310190770255712048266208907499643503399302586389764573170440655389861463892546547577088677421924837768043662503504210386125819934459431687955304874001107638689890013877166450083771264182184363347878136435101808277183776297817550780312853436737426041836116998320454800104513916721158244365710876825243449629713868029882009681925943466436569430789015768534432980779502621694879348286736372305455645905473375941892682938377889027375248422888189702879138022600443394325953027324736203350383188543518655704001560369339718393023735242341749352447675787082634094731413596084784383109611381940131937516270035078293051914210356778126767448909814543811640329203189778664175101605299570135013037002416516727598066308497366161472162092472892298810184440310635149105858978090670451295445490993701087393116616466721004393584028245622377077371734807164233217870208245310205376143989126107628099625180384060301271849834294303433964039870721879748225452100543260194692855084434686694008725078405506058670453457347653074832164345283651121070239343958013362012495246365543727422055073559333816534342717)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3188794838594635776,2540322667446683649,2540322671741650947,3693261792425297924,3188794843963344902,2468265085219915784,3765255598414252043,3765220414042163213,1584734938414475596268090968080,2900529273775867922,2900529274312738837,3765255604856703000,2139341748600321390945778550812,2900384138241001503,2900458905031690274,24794892297952102762532,24794892297939217598502,24795396701117885368360,223678138114639618760296491,223678138114762767284750382,281713661005989285024942129,280502669871779273676965938,309520136601859309996361779,251482546053851139497543732,251482546378114710714730549,280502669871783671723477046,2540322671742044215,3693261768534935609,3981522957050464314,3981509762910931003,2540126954376939582,135596509685301224903184765609305327682,223678138114762764062607429,27303361114260523239497,280502669871783687829604426,280502669691635288582146123,280501489100014571170842700,268413411711666180753934413,297427631382417280946882638,297428516934219210062252111,297428516826132819005360208,481642737190993,3981663682461059155,3981663689977645141,3981663682459224151,3981663689977251929,3981663689975416923,3945494130235164765,3945494157615581279,481642735618144,3945494137751357538,3945494137751423076,4017692487531317350,4017692479480088680,4017692487533480042,4017692479478253676,4017692487533152366,4017692476793899120,268409573888082166668019825,302259497161586142177216626,285334240503047360043436147,285332469507516692287604852,227304030166014491901708405,281713661005971689616754808,4143764709392566393,4215875087505737850,4143764709393025147,288967807336567047101925501,33945342142012089976959,230931693140550125918079106,3711348761387059331,288967807336567059718850692,4215751927169665157,269622632606906276981491848,269622632606972250363512971,269622632606972247679158414,309520136673969689182357647,309520136673916904034289808,302267762383909433500453009,3134819809297483923,3711348761386600596,3441091002302941333,3152834207538497687,3729294959841921176,4017542958513342617,208706645443425197485101806759327975579,3188924607005870236,2416695927988831702742238644381,32173914188796843182240,267204780931709796948560035,538793986377892,3981454772028721318,3981632903649839272,4629973128036501675,4630239236962797740,3981454775249946797,3981454775251781808,262354760872077488655485109,4414040056906139830,327677014460600,327661982075066,30830738376838321070445464707156155,393665163970748,340888605837501,464033908148414,3981632903651674304,3981393199377565890,267204779508510738827102406,3981632892912421064,3981646117386995913,3981659301863246026,4630186457182521547,3981632903652067533,3981632896133646543,4017696910007617744,4630190858450258129,4017696894975232210,3981632896135481556,4630186444297619669,3909309213839214808,3909335605341079771,3909388385120831710,3909388385120438497,3909388381897640164,464035518761189,233961733657485314798940380381366470887,3981659314748147944,4629946733313411307,4629973121592477933,4629977519638989040,4629964329795471603,4629964325499455734,4629973125888493817,4629973128035977466,3909335605339506940,3909335602118281470,3909388385118865665,4630177661089499394,3765255604858538245,3765464512067815687,3765460114021304585,3765460118317058315,3765460114019469581,32173914188804359440656,26861684241140236863763,4197726519855434005,4197862859297278231,4197832090420267288,4197832094176790809,4197792495115192602,4197862857148483868,4197862859295967518,4197726519854123296,4630212839019923745,4269924875272472866,4305962474826909987,4197814501453875492,4305953663701502245,4450068853925103910,543207871760679,4450033669553015080,543220755548457,4630243625345501482,543220756662571,194651372802360576362465584,194651372802360576362203445,393666774583606,310712679785004512639502651,310712679712929322119514432,310712679784986916157442373,4630177654647834950,3909531339078781255,3332995813542218056,3333017807532869961,3333035391397415243,3333035376365029709,3333035391398725967,4630116081994844496,3909531336394426705,4630107283754338642,265991427100934532141828435,265991426992848141084936532,285334240503047353600985429,285334240394947768404560214,2476107382894164710101504379226,3333017803774773595,2900529273776130396,2900529283439806813,3333052994590624094,2900379739120748897,2900384137167260004,2900458903957948775,4017564951967123816,3296967002833045866,2468265085220178283,2468130931916425582,3333066177722993008,3693384924576106866,309520136673969680592423283,287759176700890805498825076,309519841453954130643536245,302267467199971058545215862,37783183744840985626999,3044796222642997624,2337513710559445538330243385722,288967807336567059718392187,252695900208876776013220222,252695900208876782455671169,252695900208841591641131396,3044734633616624006,3188920201175386504,3044734620731459978,3188920182920202636,3188920188289829262,3765464516362783120,3765464505623529874,3765464516363569556,3765464512065980822,4630226039601645975,4305953672291436952,4017666091199187354,4017666091201022364,4017648513778928029,4017666099254086047,4017666099254413729,4017666088514832803,4017666099252251045,4017630919443564966,4017630924275403175,4522139652303309224,3585298547746294185,144901349133823219849134191889670359469,3441156982128527790,3188924613448321455,3188933382429362609,3441152570391808435,3441152553748613557,3441152553747696055,3729418120178452921,4161781306925271482,4161763684406020540,4161781306925730237,35274102256442300451262,3441134978205764032,3441134978204649922,3441134961561651652,3441126189897173445,3441134978205567431,3441134961562569161,3441134959951038923,4233768524702370252,4305949251964783054,4305949273708513743,4305958076243986896,4305958076243528145,4305958061211142610,4305826106662472147,4305896488559987156,4305896475406649814,4305949273708054999,2436561007091750084027724614107,278081128469113808173681118,288960574339203587943451106,309521021829217316309977573,309521021829217317921049064,2139411874859382312565744093674,2535586537648440792181857602029,279293744088092273029695983,20284826289905448847676945359849969,1881862307326966142293371603450,253896560878381844193495549,253897889080019152537471487]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1158045081928955514734070380016856820863530821512269444063758345793329960030943941866512421217933131534827567248585043609549273771734837192851939992547820444019192668549774488760927939006884170391324477684769652993069396203136304148683924627175298568412620726644457697155936301601853282666447359553495091449044106836504914551942683400579023282900978447410526789143260517598041710489927392885330092158943926080549176891210672172208368636977801274519760611692436586485669245199726997943399210053069569761187269583324771508890947669300760478880603776692918690573600624364956931476809436914283155282796052080292897513058482727642729046236894555052484034285640206712370581087631705365805731367126959907438900674454179893530040392642742966792479587637025230860701747766594456113020516384352801441233346264626715914775089820301443506011868442607878192700220296713420796668679809630705640650101846249246504438765966965214701232008025765629700269269181365265746301638153579501939044101693084928839113088829618102027658654982865419034124397117399272022485210739294118398162138044464944846316594470558848563070360702370868854735606997385046367411258533314773897091930428722092024686164551990993857677897248322020066043526245620681238352052292438451054109225461353872346941599399117598169571316521067681213872694335143424912965976214139581729119319386298453341934922312432746055582304362460228861610538598024325977362034922428416217448957555814656141547716585292009581052163000413367271151967117635503179182293345216259768581928052393713960620208592151312032149326522956815198420067764314740414830465840309943987812403689952966709477281587116918564124194025285548336210863135628413066404625449563601056561771906193538986677937521604739682459582443241808409676255707101914347027423217236665336878431286077067342201497383557223591572088370964520619731010702049912061563115456149993818550596568140126304434286501811289949964442783756961632482339600440507992405323261827644543730910571801546479074903362925712314802487105763076922215616477159191317527707219924041836583758924528671227809222328344844493470343418790206447311518063944152076134308787797639884115458248257877394297252749526165427556248493592937446319966938125543929292372385785825008945239072852599044651401811125162296935719060133396403275715025568294458074334172530884233427428537719962009499106146171472722133326622807872951215668914611290623080569149837962619166191648957650637311333787381072135860316409554281622638599767312796059646231017940152799508928895124888993752704842371824535628720754386563903423662089366479712800356651962174782280685629951701346658474276386781082791525116249075644626912510530505675294441126390966967353507680916143593005358332787773316156956411141992823992894365791269710538071850180772491066162858117327360984466434575883503965990834352529441766557317715779644058965559410071422599491220688279929991535218855140417586894578204039020475050635705398728914266903548167262847887231512161268013916210232519113236915922480801939204094912213536463701221470013003588591692131693383441255907490817974530280081232328802955134240055005867991448779622556779662622029189232022793522196247311183288414172835136694188198174541090497519256439565734681795627386667080099269615825089946896463762804736746616218850318561945252662938962781415647130266275487372115344898513254405951528960442181723791478573605371782794881078858544727143178396604519726298718158695074285576140602749589363667244632155593719648344166747972635046466750404968870204771892729302097660488687648083219433080007194875108169340989324581848504778310365239410047256885878463884704631531912532431271833026618525296318028218314306084602058760343484801933733840876557124416519718378361199610628021047816583477301206299318941806098986978395521207507613360578320825646106209810484747914338288478117906518806145796605)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [253896560878381844193561088,295012731402221048802200067,2139384064841867621343999052295,2139384058200967646636986354186,309521022027578026697705996,297429992673582371053259279,19960169120815644304629995424500243,223668986602012023586572821,1176138826650601287772380999688698064325145,166828499292906827820227497280958908954,261150115507762287208286747,170160981231656687144048347234068351518,2060181287704068120257170524704,261158971134057100184603169,261158970233207414619785764,2139414284445511014554293717544,2139414284445529079530338077225,2535569613867719950874770688556,6007936296322689013118205856074601666519181737596723579438,295009779653006064391703088,355466147913536198293083403059286067351429974672811063759308507699,390028976285156481211976624558209564833996568121574927194816694837,267204928253599367701547576,51427118040398589715041561140555049897755846350331437547932227,1214212565989171578701219768366209109215813,571738715348881167390413556215884902451212966296996422,295010370038774063212284489,19797810808792143845019493331159628,28041321078955369515600,287757109908769475543452243,20771623968550035493797628031814229,2535598631334360073257549318743,2535603468218824695829374126680,20771663611648611601989458031823450,3332927624225507933,295010368723722972020099680,170161468177813165923924059079623658084,288967954964510066754931301,15165900695090572202071140444275536405828618856,35273904049691459275369,25476598186909184560250470242634347,295010370146974803480037997,20771544684762912596447036462615154,3723985993964836054261940636276,19229913211965446164157943740516984,1039988658739599455427158204294830685637244,309517774391616823043771007,2079954477524385385892320922242,231611788749496740769418348606403374931788377000359966565269749102722700200580,20771663609228546569633141534509702,2535603468218752640433017277063,34536322565486465272457,34536232504485276043915,11419342826653051267887532238575831983011678868,297429992673586770173774487,2347304792507642404501835008669,4269685155697150623,18733469952116583471795121380267018381922290336,2178967919116730649118830906020,148219307371725046228176305033757543078,126955472542069346786373882226288511655,2535552680641041085551484881579,2179035627816958242905461050031,309520136169463166354868912,227316080436573298571631918611824429746,265991427100947724402313907,12982049528298380028404998834244283,19960030464274294592935722260122305,186104982232517322365671068917446625987,208701371739604289151116393565360376517,1916577303738237712725997696316850756930246,1465838286044301806773513767633,2535567196014765604528758213333,4449939106989624022,20771663582629964478425108410551000,12489457272583550074175723276909843560140524249,2535603467923100116571523140316,2535603467923172352289665993438,35124870803259837336290,2198842661361722366229431208678,163513948826649093879038051512514005737,1245246168678792310394186637842891698375806917010049771,9946829340583293572720397065254828850918607597,1415609874028403744794543694605738968373351018428196588622641220787368213103430407,295012729672812405223934734,284125609867331494414273297,309517479982480116350470930,3765442532842064659,553776128404535888374720110059888402108843028180814612,30993413601521029019040276230556437,35273453658931121900311,30844685631846404901657,3333035391397415707,3451228639543195405964947334212167234971664274351015126954875250199326,43391863729036628646624729788226422417982150941949528199580449,14273816436651943170311017570728058301887466274,281707020430324315832634149,13738544065495780246155582180547462574132316967,355466147913512247569403073654508746109788265821849373613138299690,33945288105411483814700,1039986664816476081606465686439533661014830,355466147913512247569403160768788519863712286255104586736220949467,5174258722091645408826415826932992786310366715414344813532,332092513111005,340888606002142,19148427029901353967754076120042463,4697645168999148232093852991092767296438416927570352286320489703878178217229998468692735742941287271927270382,1157153816381318477618891798338801422059857083678987613612529292856909024804450925333139049463,6988841228589146242553101102097308918067444690464224332799]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 3176618910246782858940808184426072110378447905900835986815455005199087411070997073311988950343202505469396774412540642031224575476189358647869868770386326485106714653949835596513919032321996397777107119441274326387777141239951430460343416721925558858770605954777954827642904255788402511304157738872259363361719246745231149541376633599658211457836939033864926180107678898374289396429636009917463233866875673261515711371769673786804691731618085002718054603421340820735895795453612954826791633949127129003434131956307511978028458944904405275695139418837825478651969395494200895111561444667208809144560348201340360186401680918006756205512108787988450654894970268243282646000843572498263593994939924545208806304522890644317687367636687256203411717001107497146676392684339667425058389698466717669487445268056870919992787423023178147420932293938313942292975620779870237911514332268601141768621991104902733774522067830886726795099720516286728830831901901982076022557968158471606436528254604754716048210767189758724223794562335571273391252983226007114358533435049241726689763156909381895711129291318243212688166319605640248789415794338660067746326914077667579195467250685309828904832989543557727428626247766544204673078118044157668665219022764122919732802317874529102966819023903045970366120729650528839607518687391434689255675235335480977269024802648744140023629410032951293331341653840536377122525511446472037221030298902580006991170677306077783263952012450019294107293006588604967265825756849699973200330620231540244091277367954140033204201092112095576873708451968319107951895937687979415990102541197993312441583301683498487183905786039433961426861955402305468709535093539633310779338645274843218528417512562447056051041113880533187085699904263083352991601058204023782214331772097091027954738598419309397639117813443329870879736397437756603932845329604512035781047772598598933829643625337149016841432330262837093647842991315497382314155242991186432214211091821925473826698803503876829151712911253241893741752072836142098050534712798681865533031814828877474857754646744306567654304418223617216914795628593409738238540938706015987484265855085467272186284529030945779663404734064601043178772903312191735108919463870414986698314231447449110882398350204043503510175041937680204124757815922007303079313184526944221895297560360500833674579797144835525554228401548898393445002047475673328221237936238445104438611361455291736889717987305287925010342790071640357507606579722556075669430826247636125805586486401003317361881615544780602249715715144455483143188676124720559624977405203460396679875472832016027682980387794340189983178353221527679522076401614703322535241119766176247389091634891892449237437522151119447795174401624960793832729680395654951660735750530291178676128906225852981168814580654018460221334225619298176185158317219585257090698459297119685641340945792841424885561474082954171816737339805704169223601954351645240775648308051838401692623357114558638678503613929311609305566154169586172168085028379314605097988049728288956311536120696761645099939779307760837508337792533333176370197991146894165258314631036470717416407630859747069)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2337443590205144230533671570512,297428516934113639766051998,2060145016977928338897092758687,26611640623529107078737551063010564,13738544073474069125600190647202798552849468678,233958488471912458624851263858265607434,85080734083956028188793194526219586920,3141197484412541467738419556925189257234302930378789768387716010397136,20771524916416913422198791711772113,19148654818123022965204587353263572,3181657153682395568257587914217606176279963644711879747852797534293503]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 895874111858004855296296298766194767545914723495904876254927805087572919595171422609421121816810564951210011081705696802924536549840110094553446882432366496122631143470080917693273143269632874375040510520264994014429816392107373908136045680623237162130297585652173415441797784518676646087961377534630410531528026890050387272277433166881644791186711784959388616328292386305507579002759662643578779901285316692126564022560262406649656029161895004326980070577782857199807252786072215960696361987042654009614805691506007270981068916216582538732120093670328600085207112248320417674821226999559744483216589281797821656543471927386413804967475186417321897091331453636401786235795080608704645830534106538425518818244522424213755541468512197619446014090252423792119263098149184371523757801752204692325552694216583576359082482179014859764032613206575963506721224291058448272450891900111328218435309336610796999996229785723852418589166448608395052112419423806341765700299192884507617334582007111146015513801435225070555898736473786189660325261824613655662209553260950437149250324250364759951309353884055058047644703866667781273095295789138055773226019631640701955966994475636234316075104236944367778347851912105544364097972598813389228269561476844554962968602268924972151104870462982450857387025565874878985945229373357806677005812537511017216908410920633785104218271716443939084330638322457711026701668353025106149146983261839126244701975186557368462860174818326943819568573509911380105987828511059032526838159361007915082540863033923307678290457342263182786800422179693972753122992637525848097850077680021557667364333924108370554373371619279995429700468327937273227101276572195719185823195666325096511344195283195284619461263739092603869918497213629472011053102975750584375571987870670378567407181803760451187444244781559588529516840039562485056591241292508772723347132116102708877479042034842540891741193037879101920244679207577001075319127527923101533119000099571656239723252972113371300299122171860515278853032037193552963284893329151576215977404424173724737743057286915503068670040564090331199402846382332158278543934853298182909418016546328777183689916807199695189025867002146639807882487913962064215886491217272745299660170388337240740490501532813007697324249196413109549190779898709995337928784729207072843082654364731290724292132060705220487849959418385310970287058456697888143086464504495838186706299943754402201260580341946513746458409939302069778876337113739204954620089991278192805411710044924074567605147828377814219616858745227322602104099057517003817532665571467667626968861121506928668756973874137848962097085592987893985646989251948180055837567970000600380252184037334126145048979449601440740362531249944691729066869086653783344433313043895683584540580883928790306205661)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [28558900509164714169729300489096728,35274372424055123103344,3723878399419406515654096605038,383446958546452815886037543569969391752234244431004610397280325585,2297877871589615669211180847058,37548951388099744313554163100426309938510812866760174685888945534905634779,92968836785616458774276342278924868122997311683419285873715915351717695805881934387346778060887969779,10151956932135388734620216264717615020105854949083726925818,28558900509164714133691718383456251,5709682307679584557030875531381823664355430399]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 297070410368213707055171436840717759567567880238114616903844984185011613141485807096198707064177066923645476094733761406695613550247166432713108402308770222437613460116797169900577952762613271284170370228438515838623897142362116272411391305295898783898151845071524875163815061902367294585073089578529656621098789895189704736052718332134200022526649958815418503163519199415814259734473549590203590782729661940953612237323491260414107814831243126593665431532876511663912916010141500445901270538459179773389431302397837647780927984222651785815110558393876021901441584126774139932615408147432815489346035356523163202873477683793115029257935438167821246644482438436113673944327649895800046251984333740671045961168230521580470248676618495870572177677309230727621435722155231278287507382994184441384791118388445447191139874402447812496359624818765664246207200843867620093179312704057024821365073284910425912192790152020042521985432157261214697176058911898597063581592523682815681698430754196416824530709115422626917494194791728904083351347677992525139798933440613972677954405225554410982188948732806207140909554881743107364538214278222112335844920197446554750777231609615719528908824360714994043327282984041399052097573891333485657100265480916134846331299556160737679744264286846200818412015350786374070871303104219759921787683049922941993493352019462336059682799727680282670186580093442647141253943255397819474759553148868271515497917422876583175191134546694793719276696982131713238145078914354418822745088115480392764256615980871079119474481944074605714895773968571234710795159017236911338502069300207072196866095081840785984675111087394072648909686402132400203101476220191236617436220089725760815213424234464155460535697516843653422201496960136106790463877868655765601517724852167483815646161978131766951666321097260550445347352696884775494145594602885754140699764792446419679569932635549750186198866831612274213939168984528252971528761090998998308455466602201704608324623773958556754977345339991978276747236082608709815010961270878417076588060695606400331020062545692557275639760340571034138954447759376497883439578512670517260540871284914567187727548131806883622122094777883130910607187076738979344948045604642513528236698774851116192172192351548319260999544607210843972552934940087471518219640807510733860334054865857317429206018205365883501752032284127967126993383636632592755216883413066768877345922710875108813846287016249537517941930573152129511716934392414819472165649216900214744666457698594689011071372084167039173617184905391852623790915640016991340397539085225156156045433242356129491274949357824206596902937710252137145625277299029578079178345087140970138024798851133892934860993030159914487857742442776630905998315239099257089987251754694321684238619507651697206725693269898473638358498683738943132358967906344372)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [199944919295826933116353040411498205128112049779969435893732941794413547802736,3367337155829680722555200917618,2060145021258005555851467182195,355470166705394472074649428805666858956381519611663666905793089652,41182323918180517017754531911257323839514121825489391958020214,28558900489821163078004112544551035,2254113484646101083546334440602290145611903,1203363411144443282389293368076417704153223,3723878398829110705291095986312,2535530924107241687664913043594,10304702164991478653268008168607889,3783299521305050677263134085268,19148912316904749350100104012779669,1214212565583473854519653259819621440049302,295012730825764712262684824,253228318989209752806616308317693300894,227304325025605711818477728,139582773647307166123072249124260756808947792236709,215211524946524076824809638,35758000829346584402576734897570919363310357845173461744144558,2535528504486444589916928037039,2535528504485831964019036934320,309520136601788924071301297,267203747914057069894881459,178940502614072778361295029,18743006656268116523824427928146104,67265336472958155883577662543145406840627269281911014179669375353464012491650127105225410127805731013,3763492480381300654491941327049,4305947072536498378,4169488446050004713983294329036,2750219008124060478790391238940939563601927371589997409367465142964434,1556404910146114137159389244032913163880005355311487558371889527837766574899742400306315972821,20771524945431133092949891904721110,128623563351684304423847698988058668094094846775514,2535586537500866839592181190875,2416686253778423729694073835741,5709649634590590866137211279969311724025729246,93547078084425386124579238983620977641053162787042,85080896402660028639841881043818795237,28883300220580992939543570423107814,1366659066207492733503746379583384257024232,2436519902286258062873483038954,297427631382437072156184812,2079918205322091903617055215854,30505962323187913631267886192152815,1214212565989171578701367990889923564490993,696978715159895100069745281147934830776562,1176138828435552370517083667885555387748596,2476107376105762890976389386510,166173459780890634394043350048433983764,288967364398536516628861308,278081128271184132114960765,900478330391287749348793201354117475499198857112209872643025493063795474958621902603937239551]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 4531873813840638183415236485449593283197955094757765137455432904998319296697979977129488304780282080185366644297870289431516969544498723188063080255142292056605469067744017504100043245961518548448351517125091604041744315555202246283006901011026044046289062129627896961781475629973577251113427306776858334784822248017962601884691378471727235485867903558616961089769008145028974736330010841953915764763867879822229255572513685571348547862387144263858358397743668226913917547381864002992185800960838175511636403121588835275562814642307088210926276307248791532909337316301022782027342348003527168095032437003295438227529752183369986711437445893371559900402533900499674308808452305814036705847787516048748919580334796279570239758465627750804322080718484500390625561562264395880643222308262122274423663886021220671023915130805694945942820398642581577978644464486589272539343592478410622657298294845403329796171191771370738077816488618437411401547703156598539087788329866634868328022746521843765478388230607048261464950433872526358840817503681979062794709129623605895350724545368940083907188115010157440855509765444189459211835610737382403023916721560967253427587985568435987381668194144554089080741594347746529421540806121558827281141258860801364066376633666167016800782550153758465584171761810459964146582074038603734987796671265289341355316130051685449516391325940734345665120413756116713431233164066593226321474516465863475121533667223884454535147113770175587076527115200343206896035086007788515656589142775147663108868750903679586792163000228746767355232486036966322989297326345890612923435252409807954518080333329207327936875512620059942447362067317468913509534434466591511495754316056588222057192474883339224111584198171744055657764324698268254939299173624653952164309898193399409397305880530255333514876233996501564754257787534368304702833098845511848225111016146078571907800813420944888895165204327353632943601828045656232990904580683785225740470347402639365584649774745067819510818110019108684227084119355976282936243571551881691044265824787906505825439103317074881006632810680286532969515402145939466185022420327845302436110580594316918975659187148302797352660592793446419429507224858615439041157770461881048093557928410041018725555995916514395376634590359439677543844645472628385189873414722718005725834032658872885068638214790357315255979959069328595262667515926479045174763934181375801167997686931597465335323272515172824954161752327106013043915181514418691740026799102232482172148241305158379295047868423429621044387578890229099983800652141994762599008495780119303965644178438751376070624003961389085280064496136166201548036810345368275408862109918926141511102995464302981432543121632674450805941161679871851408311293820562154626230383568908162804160358767093932736179733066061922551506658470605102099979811260789419381646787205601864441155541473084243416859766070755009965931514186820275285583150091875019947042956382334286309024530613487073447888707783830697)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [20365975771641299059039754670264871,2535598632218290407782499504686,5419458011553860015738316908873920054412603579804575978187,5419458011554038503389606450400111055936033265925474603898,14280401093487353615476236424336257,250273620558495683493516252,5419458011553860015738316908873920054412567542210121716730,20771524928510009045533165497111548,269621304405304169116259325,1399323514732472818483389867640602407982078,170160332353015367759166417839377110015]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 341583815561164455705627012425938126225179893103487379166775933650509451990413428734880199430596334423941514325069382557058571161518290194068447271212629083442711108920815930955236228617694120264806115978544781114749767540416706211482221867375869676113002207095522733076511756493761863529875680511267501001865420831361787602790979197514305771705845817104387002202079652820166886062282923381049009561097499781632324504979200868194898105208426266258078732199165058243869529309372044846956484425648559119421814505604801263531408875345039830379140949811053489420522292947348639925025932497923028086047611677340473141892436531183826892115494940142377376647383364259707346626289403097727688229988280782832343760883081855429860774804412652440640256129204972619895198521847787713476322194530334757175243172302929351014075947874582343957438642955612146031120180157687141047509664465789621458151791611339903629800008034019975639643990936396274870338401292723956543120647129819523969595484485818156825896619062907065721886464196966932613841999308712146785184314426589817109528388568024991024839278396856846095766245134639651255116414973485192133963063767873934901946397905627281149493591879812083908309812104921557830650421118481411022291041828945835431105181945399478671951830977060309476534182822413720009734419574283349354813377385412184670765655658290448487117813294413248969499730670183590804604881692499994181596896657868995397480242624752226284903936407452417153766954513085134657969066762634243421397109498467848392571916926280182735193789662353437781212876624583827297723919886494177735845811574246783243156786567913947840056175917156984201652090197775546112999044797320113366944894578305252275348741866332499320784220909130583165472338033408277740002285960084058499487880349777695988038916231943832527292928252334156435710256195625709272467582537932348488552066515910269129490562990714830691000043799526490888461783858865417960939230728933756960089386315307018362389309888007036557362666558160686264194187792190832951316627521606142930965271357070310993152176472353630773378842235182589002419251697281757502827157021988130510545783024829206315657607344945056725747413420977041352727022608812979936606116802814204423048491938569428776412315834688480944041691269821850852471484657847382438701981581783666615573697575495797964732228947491695724855605421514622127051813359911023089201747456892567635755092765663639546545459267958422499285103304190165851468788614100309047097443966187523318347661117581011310371952934344884192145684259970488234640718042860845887469284562981482791130346833694755946477677702256233279162049818056584228208553859486155717131897148984416998112717900258736389004644357585492373753554300263567999429247714513229179318274836569726233410406624227296299516511010514805270659840035265723261332554671623569618848594596011816)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [26122913731888301888574,2179001770810855476200010044484,2416724941175538743136236754081,4536557994614887081589316570536193492108497074947984119003,227297536119247087384548639,11419239371506314866722038736651288166771086776,20430867862269454109675899258625420573472908628226987064243053546862728702,282921259344760264836666879]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1046649272597850446921643527113587049426545390429439016789534440702330945859958416688281906764783177414733614894511169424594409452964152396339011250867597795455691110552900787366161115214099699125550366289523207770787855214826460742913003256642246808128639565231894734926044247140940724781493226666923186863561393635988933380601050537025998965534400920195521394159815141694401526213454372308189612373580625332737682530651498313001818660035608023336529816070320000852324866113730619808756663990852258747561136299803250887761529754131250003312175898046423376986944480633199899273096720428303575268288371198946314491868559807311808999334235184612597607747697156805881504294578443607227127023904009649000729934943892800078799589932216117107894036918340303920298035128864156413494600636880990791001177818396700201532694849921144288161765628240430899008511268742349839801471600195666126040893019858959696559740494441130069079720590088549133836918630468569162239626705171622975586907287558890181765831644637941967545838014591383974724483168686221656766694143856347365463640580629343359151354282144358647857613238241751456598942696510423825347463649582888298856873526585037825871972477418966506075280782103985508075399354069619196811815418075255961013739898947433046365296564523978154631903032353378136824417721094968581402767155856815970571141681415977187658642601346041708984456273057546579714481902989938736897488487911655667889177466945053652125366496085625828658882241781267233304606352233771017352826755770337236705602437461782445685684540550563495671611097540068982098702317993165715509309386143340718506240141438199472986693806090637877226127316181125557260151082746293324622951836179283811547193179484360874066450565689131154710256958432604294640137522733079830833799122517832421657094139502194785296985436786198761178807883683771796638441780326124190801847903402579489890185403201667068998709730339156342462175523287308538874667195171767611881532572493395882294960890675401644535703032457802547170075293174106689787518454823149248007514996847364440262552961832792866957622960901487546749077826852942984936209588843618804321001962111286838762228966119914363748361043460107737344044810694433821305000131598612360126872717623474947649231916232573639782513914478591919742528809221838083853613706387592737272006575319773946588401780900714042824113890414263902625704959900747251869066260144690942040370824002435460612233513820047841020489176568425188911875382741739425273578346633091300916794005936492290614063468870621867829062408253635345472043003174264668582775768293780187422288217694202379470882059385675675850791704520674784061296363037565907796504988926547062228798241763483428486941981208443967780627081638687910275021565393863068219670661905085133733227574319530064291781216090210326014402516)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [103025880053405860488183296983315666529,297431911243254758980146786,2535530924109241540995827783290,15416493375809273989673173392971387,37163286887546536272886532292875658254579205918936611894515459,553776128404623008636263273548982413503438922503870212,37163286887556767676442992763143371838833539597295524233271053,37163409532099193409714480145175193872513765297995687794235277,2494002424392571930920481395690688919754343801755486568643687367497614,304441646182856055492908671420558773386542104078546622282262304666,696982703574168036743981425088598362347456,1862074615857860480610784925633,2494005714597849725324633617723641450624891847841792762816805491628031]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1029468447646705627601240237427834366159131744225312577366657527215186708380791680282293924716656074223180966455597200381206669345327932588109402847230063845903858749703412706885302352577628682191337688066920485274169964988823918252491271075705457734784651669009860651537585153886100231047214322526424671873235663945653558182213930760857711303117771104159221139183557402328943919419065366786099816874876782505392276188643929156467923135436102695629921334148055379502579381218007824855042570820107688201768569622353356211574454814830621595794846576783695971924278572032236374025183685933943474888115048546725366158835616605661802005490967451830039067469715989131371233991304124300082716132504363369912023481862180593791587029300445304961525940557473341473179343273243369049126580788021521892828318818655441836546940661914136991543273038384795446170752265663836114017369978034591724849462022334252600557740228237866369993892639363279482691129077618788008150997066194861308929823255137920938393405247834367147119980999546597262879565312306917738454687603964743850172353781880965473556972894572975060969129840690764131319905070781217730454281117527989344295274724405919665021998081524816352921050192075433091808141827889502314666833461624056833004328830987232420372298765932651316032083696844546625114164735443604745827633680021138600795802185690158426666721557303799546511874192482473609181523942325438577459637914767459022004314399932981153473217391963125087663446519051249104231267150723660760117927744175230831445075155503520530108586507881194813720992781070200897804304392801742185176012844560659274434359993693455543863124341658981743440736199253180156598985370468104111173352831843977102287994998744052445809615018845212065859636059493587702046756997337511202015496848073098219229843940142557105244229155446822416511566949964254583088616915287348605443149367594368446150156123993117026836634563347406200227432603353315815992493929227227241480813740858076524126794298775766312619321070830350560710371900548596361595169329326597355938114315127421297397403216869006455868002884401148659522666584567831964049257839150733791502362707827029411315809289049905481041015402312575138354789484285503947401561196418147121361617395778305620938858181278196359987415219140476221920238808402386429942644217870502879570059214382410525115095177432180258824388215067666388717765374073104590037579509378623350312496312167754577714573289671171100049811525681990788952381182239127090498979962381718419406445177719351227770076841460617492843631248064541495353490166004623962357387324590357374341176386747552988402845705572854216696259942192984106998484096215303002572902631379353638851247241225024781967773087163526538001910566759205766561452518867282030916538756808350417938724700414675766741095056825532194138170172)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2494007361910678296814249375550899109593775663412321657406160321828868,3783299521305122719465619838984,28558900489821163060016111441401959,28558900489821163078034907997395048,696981373615817339210677008224256149936235,233955243335930953367348563525986179185,4536534043889957997565707141610605791846655629719486519443,696981373615767816776353793599939138967730,233957190397734095791747765663678093491,28558900526089675608296515554826423,2060145019929407421476946598072,20430894828798139195349410396543229381788841242475872404377312109936433601,1881862310573683169057360009667,81488440516912331826547758967668107009205654575560,282921554708838226303343049,309521907597407550073166282,3387273556539072474077889092045,20771505126306263556753721259874768,309521317247553995839920594,3060294170850303987673142155731,658863765047480833564429114803056401865173,1677034467512700373543152785162905922918871,2436547709794907636436384307672,27586226269962689858565979925830108,302267613945190943207283165,28272842459339561910866330467833909541339561527445993046969154482072902111,28272923431328422670279448560947371949554058066203035995166469389774412256,2535603468218554270910697527777,2198774960039219646396269222371,85080896432399607344208680686349736421,20771663597138697861373962836728298,34536322565486463113708,170159196122080137613480484889288038895,3367337155829698736960152656369,11195671072365865904995880461569725013209111026,20771663611641675229852597520718323,2535598632220308038011507202548,3387157494051966757516339894773,144231542195280534395630971005241448957,17606389428134830858890051387447807]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 93717303044328075054619839432841366737275967203845153721686755489133699434966234975445361133878815194646609903409463403037842388623096044360761826763802120608778751890190978451192595508732322740522449909378612517666830579616259468509651934007244404973285434962471191561881648546135531205512063309622494817163998755509728393663983972105067228852150559512880958036838737673596059723224313460956693574451272154534073443173423493092751504633309602481959833436771081482361455812384261191073190535536683821890463120893547844825186637435680015772606311026133336686805486577987492125472886626707039264929232945334977528973690929543980054385541357697119888144693840188874863690334626951989836344676564917766118385969893106599621109713986899627422574182342041586024440207934922244980948403928187269246615470374131415718976678870121575289302663567785828188173276314077203932602097800369746926164638257843161706849698018182892696126665019491394727659663666100493766489661007895106939166981290707300905761186950249744074931554793735341735428276662244830104026343020038693262485532032103211766369791113381807200224460516053202317317077670451603714418369259949326183465763039528955551416461883851441378033313855096408878903169872302557470549033575528736813540226629392163105219444345700172243834328935739878870441009489559745321723380482504615110795255359186567752313804664024257407952181170815110692167406308196479353582747207499745656084438182067861415086050601815608679722671272837270290228883262314942330533198056953453877653826613886407599138656074244617134974958023516315427102284319017416087067914666413474656288496205011692287308483705820969061665183879307124140795394679658999653352196176361021431527425188812472712139151717593389783121854087344127838682164003775780968885728875033340569536170203614987396093800407047241365762675139030279501887473615810743946776923777739415399635595554997928526838839360279908142863117603875825294552383486056953316231773580613665163687628676912994793650851836167385359474078238462066551737264754235046408195100532550965211706463668851276853207518580152393519925868413539762974108127547027363549532113962665100208596824567861103128365312931562185053813119200383402463084565891901743691340106283405890607176566122925208825876084966208148656119661041937219672344643276788978501295511483883750275023150863993467603777400276435141927539376243212922470078627494495786853568493368825128969535759154404310217921350844743780002269221461645915741891451458095783238134814952766314304359822216602904474024930323192438023931456216441891019354285649706716372706048641235554081405609605043032974854118601012304742220570352385548356817646942304398461506785714045669212979974974152981934752411628747927225058154869765601660193112196349405263194294518409722141875803344460857486245563213438059355516018795933391147921159434551370094263943799879466629702057427601645005011393145373303033321296479174659778125845847656)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [36454765969963087649281,2476148492572930182280358287874,2179035620733156281831045224964,309521317301526822622419461,9679155044045136116434819746128889754409294351,2535588959632312931289871178257,83086567571731045599917705295989594642,28558900518836120690575755157494298,19482031696802539788827,1897347483657554012704685198033358532000519674472252601798736683008331490139593255,9367750238351931961673881515684724932446988650798666111532,10304702164991478365028828407683629,2535569614457565370476894116398,30992789678531565876379088396999215,2060145019929353439854069307953,114737691882038942499511123993601401563862595951157,37163385012170540804486933999496181011657650852354135016528438,3367337155829680722554127014460,2535528504486714880661361875517,34388009956585592347199,10660888785588778901054776067967741510870915652,28272478503350565766937743411041592414799375877215907328532536725613337192,28188894899585663490666,5709671415985387095433842538950714818587941483,18824235340775347997534425465772658,265995558306801545015482997,571738715348875719547525443117660445912095893777472119,696978715159776246944607985985818578573947,128620530134518711471289370543784583762366868347517,3763491271455481050865130691210,2535603468217977810164298766987,309519841453951931620285068,18596551996449538071185,2535603466890064579184571406997,28272842454390795140110898921818501383660451808820778279162284155945278104,34536232504480978459292,658865096222756308742818521451897983490717,2535567194687464722361937255071,20771663601974991489778396503759522,696978715159984231752868976417513757760164,302266581756288517379807909,58588696765509108259495,9817835193146799265425077967018665,170161468306633891232992272972762733228,102314928117172765154336683786472114406683960826542,309521021829408666232445615,20771534851374907582130056791612082,212794558606782999480818356,1128483881385618805554069287878209042692444519894801086,691534197289090753966468613810650333436614,2535528504486444453575875582663,981833884092670251245529605698174134234796659550477006,43391863752987352326801686071325089950685600723799651790543569,309521022099644417903712981,170160981271278016495393566037111691995,20771604159077386513540159051193059,34536322565478410050276,28558890605644399850649522950134510,11419342833299028947884925535744638070156745456,5575845163397378747639656463807911355879119619,3451236855214764910699055229704615604910846573932431293275273245514500,5709649634589292663162301654604304740514421509,85080896363042316620249683705732291334,1916614522040920727313632339872769125571339,30506011840789780536712618435173134,2139341745502133229442694798097,6866346351972768839476850896023021729844276401777173748502,93546720629981966760006938847089824081539987692335,85080409565402373894641550811883789105,139261738183125796359578489059333851630189963847957386708394000866510109996017520000555837,15879981794533840368576797056352653936840825666,16714448743360997212434284463807299,11749232539855908923041878005420082000839341566860276153103368865103575263975594288882475527068503,67599625049381822311367200935044970945158427630424,3404994014357117787,4305962470803561308,4305953665045814109,304444258045725118675567155456197843372163531585179397595001707358,319167042423459687065508703,14168612792238378769251,362053189270861171660033188420836081646667980938084173574174071652,28927161102461859158885,295012729708867590521510758,31878297830102413663081,34241048387993196059498,362048166412516286930419476570086998662097646034536956509557283691,36012007788691680156524,215211524550057768519097197,295006827147074182463675246,1881881654272096603468232809330,2535567196311606924750318099317,265981981647278481251654523,302267466641313578116733820,297431761831604795537120125,253904972629681872006568830,253896560373899528607062911,215211523379097668630272898,2535513989996182022297066822531,2476039666224727578467227294596,268403669200385184256383877,413471373767621662277950342,309521315283707463119887239,3723985993964836027870440348552,3486193907448782356449415977865,2436527156283483226676721900426,3109852877228238113106425731979,2812711000025158366473415711628,10385831797357913579243797868075917,3367459261470054914375728946062,3486192700884326153643471723407,28272869465360356568420183720372740146168136267605127600571267251932945296,3367459261470054914369285413777,1938379301730730291534909586351020142910354,28559781940611000341638938524408723,85080409565408418375607106258709666708,28558890586300848794992708804336533,15497494193489716553466154861616022,27748544975167638985794910595898263,22717893338930337202840706654821272,28559227342262408222011327688760217,20771604146999492466574563649805210,126951497169979990430404704166650469275,213351235726747031175855210111131638684,696981374021653698173075923343752974621597,696978715322273223978433265445834385415070,84415389731118311823644582324145380256,148219307371725046228104183661603019681,696981373615767781712782153834683137940386,658863766751341904067402171331178494745507,696982702843813124129501373055510598441892,166828499292906827820281540474875927461,85080734083962077540762162490191436710,12489457272583550074175723276909861153400478631,1176138825676867330785133067982715604196272,101465172238223140271710744014841831427095127932304704985698696070181397732331656388729777,11419310151569972006240404144317350303599647666,37163286887556767676464778810237715142942583067257921989958579,28272047094826901997717880170060838781379384373318102000097893095618042826,30830500677841897176270915826801612,34536322565486464949198,9946818448224076266951494919852163202376391636,2493994196065948420012386731899952189595474848692092330378863757941736,60212082380763015044073,4090253029095270880087980497899,111947930604,105503972333,268413411261147881364282350,186196418318654434160696303,40981456662648143233311786649714678514198846451275338946632689,211586223082941356891855859,379621450313938518376635380,303472260372298475667938294,309517478252838351339838456,2476146051696853665834601438202,286547592640418585009413116,10142403268035936211623144842877949,24407338781228270947051596009216257318495079751735333061917375199300738046,20771663595924457974329827431111679]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5814125783468884621547016728094964642993193952452090550267626941374665525215670669164964155267134898508714086025624839935598287292285893544537788683781717724606336289047646770388988406545166829601968072972518794774792596901094588652666752110719462013737632201257843948426578531071712853715018519523636748326566081715254119486132627202623462665772756526749151346662684138272887463674699992648305496790096775358448378647269658612589099380021710896931964626502502866573790511046356730422327149771728208709405728385160828485301529203545373918233449107563023116274638052406484068946637023785319967137054903474200932439753084140162280448111661043106130763050340517373125615641945701527536751110100661365861779130434347808193346071428683603970875984621533255111988674268789860486010125282820491118050834793475528329000419292877646253215982823320576360188679397105245985903548265895194688907733017068890026542733778772863864787021724394580868585913040421698133503531021133527137856083346081512214046329752070251008616521982740671785993555250194950580076228669583927364962806594268297319820818483842592851115925461918471355185265414698018690813929885236131958809782876095056959699768612156952240196550251816034001161285132999690949413894827506485125785861355349903386551303430549110999674141184147558486702114683476287653843351443367710282132392771046274782930198606054728837445734676763041620817329517200578532242993532975510763581269713458908784787890232886352430794135415928813778356486514649688874522547607026042649109064565008561498869715054928689184006200133473525148953400775402172902199280312194535093121498500169641588091556835835591089247639986397129030582394653625690117847334961620440079762442419194105607024718304132153029789702794264980574225260251739444010241840078715308832436467326869160682638738896783245977758011255202255003931865748385656343911815240193607008826779529154730963664260830773348655385184669093912108165258661749266147657791266755634168453755846637856450947901072241073277922222368322323680963848960921069742050345405039552745710702248898788734044388153340964859331696857722743349527250100204462710582957411314594546105972756148059581356130372128271638715872104648579467027974017894021827058537382808917251371323025379141602098449968834743835663921934657866214093119769088513541590197017862517545021169780970475754355358176760704482770118515076200609129538699344584013859749593603229187956266269593829458259661630795174039165091534064802885375399063514697741683639921408969947352424423688175893880312056448262736993219894517606238634223871434003861957167867054676904612952635150124982457148498774651758904802790726192560176407521432311577843424145521672675296805940828803848552193393319480149796584646885302221472588765741512663252392262699242664640079890954045535004489639026968533749710200057496225073351453616490326699129465673987341106469481571998409274309727219482656885390234264360210692660592258718289757876471811440452134430859739896264221202793637446407520665659709683708457983097798541454122208931839236314661299071343395356379359764270036547520869631466355187881956420853713807343292641464849036120597073615204880388696183716111093937248510708127579841543993727474101085872516025239469335841867625800373257267455409806024749588479334463479535270565128857357911297790152661002923416288214629305828891585140273285883994950341679935068183749134702412544023569286399597110924997579042739083100891231975527244786445066022)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535582907033158461037272194048,10385792183276656951541931841313793,9817835193146799301453874985982979,2149217459489114976323237370885,10142353727461674522191672728607751,85080409565408418080531313656492645385,696981374102783336584288512222973991607306,2535598632218290407786259176459,27666464563740175296339029747751948,1053679842546887887496870159776635170196754702405655571,2436544082131896858645331500053,10973219020360998240373470658198802275475708951,22717170333582096533880294559308824,28558900509164714133658722028543001,309521317301386068491066399,294996496538027540818058272,20771049508738785756103596741286961,2535530922338083682834225454130,51427338767647690805914857017035160892226357274117577949109310,2535528504485291532071268736165,149923331644471053466885365,2535528504485832034396907986166,170161143659307871615044882826491813122,20771604154251276929176833787714871,20430733047723563914863415180861539463909675341760575714339294245372222842,1742352731793528139339795640900105210977675,9946829341247988720058309941968798556655377807,5709682301693920647495525263167291272429624732,231604609275086565306825164166484158818705047515564604309144892743112842468824,696978715159726701533462948853080268594652,10883972486082852686502793218097122847910485481,3228128828342957177807616744955797038320592680901692493095847343955569936886727484381295100611767608192446998931013295615]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1684773255892732685318484629034386059475655173318778024055596771322461161276595772106713591037175673768831506392372056268560782212790591022076845762498633951220006164317016877826487002950083339571375134071110800895897129213205843964411727070040101598683476863806316331872154128672312805768271477290826562390738818339059502311655426532896181910815398041738482441402209326461530438826404334064881856517094877054693216653354067629668044542523925404623473829553364480698954394593076537425954045046175997211681281859577176112021440441887943401037364724420200800394319892316167472936584157591593422762767260244706070223411816541050138410513180325281090690237988203548497672562812176451808139477363565461551277521443377512370272764996486650085145945330811160105713439969798400345712729324420230790570147950266890122489985963369165964544581182641941394088339158756962529589784991494292537055316319352869045575141164977022156242509237126261290958262943876568560981202339982381443773006539918612754578750026490972131556546990294797106045154730753638724054245214077340692654111307821041271959006609682983335086165827669078019701183285861130929944107259156974121392816357731528430914981709182134957555183569992996620014127519990133240418777679425645509678364476027197565934503202983844131886367383317930646147695013480749436357152698553244685818859808420811936037200623375100324017419005869146019468968735952044822415668356979115788987977061650733107767212044056153993343918821826644346333578204964293283718109943338772484430077123613840882016539883761444782754272767310887399836426209613684838824850927175311461248073470054862433541462889045682087400454467593242702321648990909873007198025112447884135968755568971232952022216673825909728141137458924530398808216918933397266138372014246747701309402451727389175247630482239030831933946956726270850413776900233504958523801902522778505580556896371831835653622759236524137476896784837423819338556533947164270455989701404064043192155921342909131103105669694394172462170311103857702803163236236724230142260426851705411659026290534010649997195788507572564244422860938770558041515970837909692890510848631443219750430150326862062298363835359530616810617218013626334898003562970595420673284301937321798852246873005590565538169885764895424947726233083657014588563861079495499827026660086813476888201042321183248277731800360733299668919832751640224269588802774940120464958920223443690650689386606534705149640280800030292882109859182573706520839381567452148702175917153890620653931326665473444022576482385121038836863584781149281150099750359288056241561329276904681649069872948818403219093901977256693995664072217483154405139729979688191295979881682945851838188865836604778318978886227580197409321666979525341502916427490275083705203273729308615533384219529223213147164197820135354302360043973105671698670593790907324611628835730693844)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2476167837747515523350016712244,1328605932093060196829098350827722410614388,2493985967739692860701100485901454004458114473407324763050899665248051,10142403268033574217700783422234422,2535524870329567509818879336248,84416120086069619604328332739973504834,277154422952952317414041030264829402948,2494000778084447507865944181102595018265751760722271981523319774437305,3451274713670751359876818716009629095489279335833435938814230574587843,28272047030650215491555801787447922118028606081839682139392903087061917668,33945450215193973841893,70000167605203823206953791104516666355828213180054750038315571062850250347860838832162961077611978751]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1106900898749138679343817008451403223865611761121122782414031894031410884908614119166446974383185047346419764304389201341110970964614109263132585462430513709121028399030569692304559312463601490032408878966909125150068147844369186552376533785167404102836097724906668412585091073287226784321938476455583060057814028548300283395497773961457303501990208052286931182092846619893372801809512995983073848223495537015729545309084493680226672841709217666425155947342079185055747981713462691803051540169915384499265334159193387071359434369134377304969075373409385659892674739626635186651257797415420158941625880920726446258124110371714276698682334630464864304259878205928429986371532080903986262626337683607248142812592236637546812798883780427050415803646636145985801885691087832386070386891890893305469132472239929557166228296466876489712563497388161260044874740648624589287034530307181224400485734628578592154267222430031032343425346837732149282764601117700417121471841399339926118077927949035696964517206718385873675367748083642595726528646698564569541764670846938270824114573196564828430197342202993342141972924885214129349203066978158821142294148166465238628021582176105345619732954140861815056461243221958298602724080475781851200799244803788331747374043017324119120716314675202181144496803810350318101204569690628279083200456838269098991581855705936344125916961207838972021665419373239975478596334638766724644104594075238483111797780055587064782797799162550038315880079729065135575397703913123749543766475020112591016895874786788689421503784683520075647824602234366203024818916964453903676599398480216431888924074771367993953492619873063114085481230872580661901971060615413967143644514289649077903211815628268187331399668670720986727604611652308631603826062507953336686123410461682034828598643977002791652503363391930412161544637125790233884292469384237070237039000771964050521400615327607925134875128310966638054346599118079844835374946402062921381152202958397300729639660579412679839938469567094793617047185426485022600377600558718488918764727751294004504115141517901805672384098819158063497668979560885980538113259946712250621191487575855859423337230106524410971054021904674572313865203710499349260882778541367110161776686465321785015152804458252610787151528663892371866633031025254741597393784092546206535197830795875130254581313600000871477367652479829623851199221419616441193304128972638972524525582101412096191472492167674735620151355485832120020968758880561284130574981403072767299240082488946490935097726973935022342824354719826493473013646563395794857596245733226254195861167253168771120749586948648894680293875662519273488374055207253825254219585431895811240028490335297460327589650491579364499704141081917589298771205575626065276971824048535475516772546996834542655567917994367548386469569179514428)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [304441646452599221774583704232621984614865789207041813036742926432,2535378580268996095571789668451,36453955102086224306313,84416120086069619604310258960319701154,649561119685846294293668750108852666394516140780576978,128624097981519265922258109448342886109845741789454,2654280067161604426718857290000,278079799997469449261703453,304441646182829117094996997160352810545403906169218121069234676087,1339496299578436233903888876517266375565691,401547308079339019516811570182910101086563426359124225473055973765,20431164428264810701744360987579280554154603511071818419652332351876686247,20430854382296120240101898148285903098172454663980015740534480206964384172,696982702843496172789981111226475985133999,304441646182829117094640168900964008969796134913791796882449031601,85080896402647935396644543494500573619,24296641141480868709544025610233524670694686822659051891134246333993902575,12716954968080076978185460166710402999281026619285433554883384614603902096732241037415426562875903]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1535312757363554685901724688556432342091338236543210023529196082329986864181135984742953335328454533662821301165477284389639402816464632666637912018678141639101203380412469085279388713837590294598143620467588508817918588431556084369452595679658129856584737018623770186657868572776452524021085587068282747634319061668500415386415993774740803874113637886478422820188379334374149581273007949095909386938822623086828662023383428206695545012904137829435481378311459774538684832837891676562148646984776349451900886302611061212577175108482081347745448229695816606779658069731210900028545264665854468580561676692319270737240758982640188784332418620862599569842110471162825105605628339766080033900929597661056541789214999979135778433178176489682060134475774956174487740370833594515814746456699533047110476196316941300001465767356243177773725270094391054583217573026232981531319686946969405830796582904112010249908492579251326390772009929472781157100741193468228863689716241773888745015944457065426753914778146709523154667925943218027326813007596794180462039233199409685552008751634989570649656468670404378623316532319438309115854121237254543889405926945781292627142669245639342778484771227982674703657860706511487903981476979665269108198910443161374049285473311773051159498614621718513016093238364063478060009433896761663979352849416559825914574684513858456676025403100540086869591958219696014541717001307362650209945678535945675032802946362113663603920663994395363422371208876111209717298547271119071960621914108995280213609287724589320859292151647651278381911650644513809150233199531915699546659222146377870446102123504075225899066345635336732086762537519785976919840989418856863476567520464059121082066304102498463544211923570153922087243502471431502384743311790152587636968336625555357777865926751246164713736926169970184590333885878028212961706368140256882401583203456520793676345951268598632550810550665272830841429342579683927444527348309920142175328672776847477911254572675279552079716498491538252828074142335561449088827585148312095420235053963158746347120287683533659629288748707360626005214171047512538959233306370609756912284269259619602932446849336784647611175836611683459870553611811919868780237173082310369208647080561590330095893891323263607244419434832311983012924947502859241148204539192262280413814371559445906307250944496231783448379791461319604029617780346135050051216544919846138015359711739347247994508637673965107950652984064485223664555961065242923208324214928025935762719738477797907037955464668376957895878465928496297841141270171474196592235041552066981383059551791952881107308416856005963617232287786572045514691934522995441653408372738309483657558303387712708333322184952082011973415988564696611883495897503808859210814675772337262056549162810069834432034029721864058094160317009986391144795088)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [525619979149929,285334240503034133690639176,18600106526753744732702789841948696146155594571,4129908215306549972300877915039,37163286887552382457841817492793458126195817250218725205271510,84416120135610190175966308761322054615,822207278890552744608516969918603631158232,20430881348825810324118068591059313779437773011439274569636608674969871322,2060145016977928413664420324315,212782898895321977332229087,46773226782769946902737407996117850486037537252321,6277850093652031636208301582387114881649997761065719063525,234619127048220928224491502469831615465,5709682305021128614987110346628032149041341422,295010369642523277441131504,309521022099574049157309426,766337658404108711575215001379344108096072749186442229,1176146139433056715809516945456660907844601,20771604154251276929176823050298362,421298583158014765242971845761084686827961002798551688305969849343]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 67637442753483828594650133009313706494753169531689863017258897538521467521119496730588318941151508637992795873419436530727549042873281410867886326515594121106610285642986956687033178641509081758365283985242928247351833920107453867181183608942460656257241996559040437225030291201936469969273021908776436188447525302772601815764016659118501389985443484062133231473933333348796200907652507650966500710705797818064555421805237273977754391178544788516126531302178627822619790831357167925929406328419972384703029557358012573561538923618243859839548566540777252375289021614367230055198604485652848543496971347582058378210143859836335216283109351055837881046016873891797506128451965945340884855354945307518551751309346711713152644642641067723350357134068917716685328841432609830061834471502602354312146358271369657916744425700691160155158176138792083996861002199593586263918649126159799900782582655362760124680013623331534425816045131624532367133752813510571958870934745856541306107675411669227393971323610540060275374802905436260264785962577885177874113007439170554015441866264632320428012182741102912949571557170890126994397287390138647582235172756796461205995436768196811967947472325281719981763996756104512033418182528480486775188768804807874511845968038155965592234959631123412630222932296577268729232867061286159214457826953323356765711446505867578981396805711080899825043716705619322704126218449377396510697937493330956625202101638693655299026272901003865121885395010831876072776300071604892882421094194914775069519673845169092339268115695653209780484184896126359165687160665808227331293707624104618161861893509705832820281716076180727036996780843928324744743703174496781351186119437967455526884895917631223930740788689298151533530051882960635244826735607248222497174836121159217720791895516983149669380332697628573174014122335101734905032569590201722295217734760236401501769949942972537811037717896073660349961204740995778047591134677501838127750427697751168177987527684803627851649379335535483818696811586848467468507242125949190495294941285721111310136200302983265387537717244075338432692653417543276639876851038647547780837947483986493930723230630935138760903550139125887237803087773451938275085596813640435946011779634312286868625506790106626536818098525692813320129394298097895850821565328796750776429527869582221094002600565120205105899728036420467389913495723861657734126322803321125062834667526616190354937216957781993669091631835757314224257380886690443595072496777498043082616616766519203931301704148194107507707348020671841518923344324865287681888322453972250627744579534864034569636395146680590272752923074112728507610576127286210532051966591221279917877953336899363586778529638707193943924847830147413372501440566816496516267590398279019786703300365301517643075074294520833265229199192823856411568265152351807871832572697188056602744)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [268400128506448524370338994,37163581171599770389266616280042234707142330614793969890419981,412262447948007033103246606,2494000778084177773679128878041283263926687030746042194192273454327067,2416614926417142660428587230493,308497794275655196226989125820014521309819307588060000364202687701535645164875,307599683948351565016547476054869994273958803247169318127296941678903859537236,20771524877722284030362638076634560,1017766366024558415000062848292608636744288310999541188,304441646182865034959236041430470584303852741540709185267410855415,8544942334621550446017572202469292048269080862926247219844170798960928517685617498188318725563902,37547994128965059575575992372182709150253787152408658346652766668742649343]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1324850281364566752739784524981967749326170985740952374343874987564619205802285987946469577519229606296306897207824058390508828250640430526839117803937519841234404774479371225537526334307741051815423043298711891615143348150048948703521755771060625835178086949808436233930037877208966856917729337598531854221106318868084704612107802963897961803947710167838530621875904349210860590839573801860415390091321000989814897170414474589884952203636953424375206853351267315784325414339864853680598931453632900386967331999702808381535177317123467698547913624279750502197098976647719200725808257238015098945144294159655957258373951337227413029804729558711498737634288911339275732294702243292295925233954324923962682587124546855155298532251462245693008520029914324637409045083586326576717261660513060506102304962412041839131115281696066149696962511126594373581596248630491864051101298407900982584763948237777268913594488192071512085165174457738085198117375206677980177752401358842904112745609619569941273833177345250890670954388377744919949593462469708212933728740251751203955747411672013208598034700270048742504742908286020593501497891080333481356682351453713940665795733362730704054624573378675405779600435015808151352420126521582984662309840846753395644053690737489615840986263798862948340857606767907308994848274536026008254146667605204291980395008719612305766906817585319120297961431225154929475567656004902089458406363288509242742284014805064860589813979809821969838126048367644602302521032646849881025971895101706912386335717886288985503009545466038842256690798846448008396423718898575393893110440127813493488068379836537620105083188136285639032171795288014585388436694276866817015495855008860800768602269790687573114043891597600479353856686097016902493433240966289638651274337581206264967182304910695270940902458329837190222147761470641095897683935574729511542436238544577746246351836940005911126833253571225458201730471112796447047683447017963633682491892647325974136263934968581436928364376522988963101321035824108555010377881196884261329097316580805033389949872745760560931161009398544908517338013160938454966545719622575553458193751434895820633865997872759874423527645074879670884544517820853957327928333754717617714258994518256734301168293500692467423280617109093771576034883547180140751252885240956211763271423441589019646991849386640562988605621830626913641114422908717535445206540736737256133738114585207242539813797896312867551061604039232007189994548429250240084118151305457168952495818969151530741962592309132002772872802840184341208101650992060052187973038642814516229122148184403899155705842456846222356409326616043597513181492730136527153852524204069750451723040532483377711094872109987978316573241870959288545241726451487875425862889953150819643200235046360750563682948558207455446246360)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [4536534043889957997565707141610605791846673646317019260655,15255103678543313638742456420062008920461076208,696981373615817341632513648576593222723314,28272842459339561959930138500471426141386187309868744735756153842787870452,5709622410006097034021933951089678672754009845,304443655223234264513063619795441970719451367434946594928679380752,3451182565415541372338459286718702441826409871873334842244730324444983,37163286887556766962797368338680491248028899113856100106430404,2548019403500214083870597938215450798251028374997402188958756826965972,28272047038879546304185884788651555893892966310114639578608483832720451572,345605890404295619017527853227739976782417036947321170130166346148095332214780,1176155444515913987891991585744166442526719]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 3354975694949289748626395546871591406463842022766324591733158844807784579864756675487337512597264232967339806032762291201841334930605780058861788563099980115692901569421797542300149009633069781375004059882701299038840522439276771153472716318037522500471968356403447252130197510543782012892118430966511721788869213202345402149042492876540096618699803463741245234033833675843129493750125455810318426560731476838313958460320622206788124647449310289736893260444884766367012660540033364691141408666473076625938429243803979194919889447352401921906544596896717628893747649938173076140282688541105040335810447229791464817882888854061545498785062162709073747732942643415400387546976912659868782543101702811319075658770280966493044449187011497015142069307272205777879411665741125676098481166259225525632030137072413505261688557817564950518096107927341995306378365333697030966338011671621127837446332087767100284635620444001923620608667266661953727670187206361340020086120573628412941223728696550695891372666885670914776403517002382130148884862346389722508591520161129148329253852607975626148528791148739276763385917844565107136522238639031380942228317339634627236346956111612961340896844103888573110138747855433090568274921491716873334429496160756729826490954835075476893886458968266099763572627706367693711977223443386706009798065174264546898024027776027075563377865042429064068541040610972422296458414052681207581165598641752741872986402433338592526322810894346824619402859610274703581156829504118032632440913613312325295781348832207845660266623140493848127358400885912250732397398840770079618248365880962364020369568773560978534183472633695151921585762592901316261387188386237064470206339150361313404103585462311918263187755924573752689949183428984396324728848236491375211539704393179758612305096603210698329691726734795319220111780166233666676685049322125022176050350633172130825642689050857341665258646804015075849969007627107449643242330064335047466440970235841352506754341281768803676943468921498413142466509310905509176760372754251894816009283964588145544778178509773265812381535615472751733257315840310360350968862884341249581850241154907911198743810202495813568976432225653807430784241059534656801246443180025582324251804275436104323098959478099304484585863057751439567306710631736763184881914771236894398573093873873121962280516726335296235012826738609163048703337498120532916381139738899529865285768023269109768388841160789360610756933920188407340764850184683184753640715211246026546756795721359802294922202100359990674220762592136725510050634700416767891114648611740795254365889439465653196663485094248895181806366112734426592346479443738689688654862488793051333934961738086267780364594941438768558770674114347837852969138358823326131790439659324754271681298343038516970817584401708424938)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2198811229291168968606778943526,36012007784290412423287,4536534043889958041123844274032673126779688224724122790173,2297877871588480788506247719204,261158969836807070031833382,295012731402225464567687464,2198845085706867772596064839980,253896265442083553451731245,295010368489570968790264110,363681819483016981676807927927116458653450110097783036774135654704,2198847497065253061516075755825,11231914265027849997507784803567959513311051942753166077897192577567927249473580230979,178940502578043981342206276,3289417935038560922986625796442957676450735396467107930990053819869511,18823541949264540235793133170354509,148226447592084869775325148184008681806,294996200885657632695413071,17039175239502735727575826860632400,3289417935038560922986625172022092117593287433466996296835931652417875,696982703574168036743981461117401287387481,2476175084216883637907594045788,304443655345878806940045798350150332799540044472706901192263264608,1645369423465702704741306073745478184134110597307412240719531357529650411837253990,304443454478623274566261355604888790154214729197332678343158852037,2494000779088881865247179248018235447451919490146611721847044324125126,304443454478623274565235521325756381489704086156790853713883752931,1808376635199511338993474763049767366262434710259909840393110391415556769877256686,753777918714998806958830373456306058149033577967650116249176800630261073875953464492486486527]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 88602808461956154178674632593492291259018725601036854167921091222900484466139628579961292604018906749698816424608128502742002368927526888079383338496836623089908304402837457804067286028294843215179090843324044928069333020038886037087793730212851201908727935968315168623587370787381639448090053315667378730641444103190034892712631009282053765314476244188789529208154977022019005608620003498545877280480927293296355123772137970479273579460305859529396053589934803866032340893521149137863107485310283704565700259001922748056164347813531957957749367205691558248354628515460987621086587975231682542065452038903986219761624852565237329091020150689819646752173524975936309004270649331829810117342226087645649419726277109013450544859302855771295131641977263032864388155691660340686714358348191193744543822720442027600623105184319106133329232825411451883796295764083465212305526380246555876273501632156583732741657527995975456301296997994028498868576657163335820310875984394930728086208696969638804672703938600803151616717497798532685033303193946287807112423008185835444450354487156110962595099838448713371134492562507242475343755134351045697147882409442338680705467648165591033712365518471423514582003778482915919662505716350116928175074433421636405598735453930167498076941809381126717498022686742809287179541601999379356210093523933359560689836769578501928219483981674221492066795662678082309101193138621625085532161151160091687239418459499316770709218728657812837011194178583634129615999076731444971191632699508778763743001424356148755745822126909733267370903502101772377582406840061789663778301572878767911012528007606033995802978287333880355675960509122193361548943391840479449979052445867686277750891178769410261324699167523847950034054445592510262523442946859586714285946966969666001084874211855586334115539384872988267383296618372501109182580193021851476052481248412184654616166433133711527444472996408620812796858975850204176956412759205671682532875630693891640093006340091872087244677204631619733311250371021983853132559122608384558181447025292912448319054962763555799119662725878950226417666568506865123187007613759152745905662040696527084394521382742992870003979692510236234771663192399072486576602407666925675566177618723112196568582618647100495388128259245212917873059822987536756637219622540759669828610471056170031301075586240615169640396828568945327385566220728654402486517869640831369560078615559816859969046859667757753017213897702930726349337572854121087704607552258510956872798436272917428221354226785190946262060171506032471185104366144984117649494509609778748193307776080070133124529145866305950021485495250301311877072102027382410097341222701744401228209046753492580518801059989746327452721748711047308662264559898319154550542450274618710729407516636546935456139060621964621047732657258146865783149833741851984429297283860399949356207519002743885348573060665)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [2198842661361938574202359802482,4536549015148827320521787127096581283265840492675670141628,1214271058674002740981753396306890189204193,2493999132579620452478932863425895509432735636555351346604397474278233,2476095290095274576570725329787,5709682301695705549059457107399422056659053477,2535603467923658562910819871704,2494004069093292332279574516762607119726813767219231593752041712184284,304441646182865041901770297502041612350032336460950653180467145713,5122694310213124704189952491494674082659936946173042005650030912269300,170160169955086836293912920838688500726,170161143768246595071960188640453225464,67266104142203472538063207341477073165250865854955132360466756116514776138453066793564675926043061247]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 68041426292662245438095195737959433138338237281175652136979040722446478568268404517451836816418172142871826099362625326339267086418416994840519673495967061222244821822790575795267889480853683090997281275544837651657198143027084480845373922220984219865522332905925908294959928458838463055872930009290467740298620454348345942121721936891845905702727268525166926445127519085244516843659431546853052974912793492164015639379706595380935218146690137421640140974873235301339021144947572860406798610338022374500824816399030677469031529091648362080557866611494339943043144045170996416387182194287351551952347976435857247824411079463262327921487300607403145835658787667736271288547400925428317917804015576271135457304956513359815584762264888404277615237018218807614293724983623453666101466186383468805462789702106124579267525374312736458635118778295321856656815194629766987024623795356383504150607171073374417637313065195613860679192286152496234163030840591616160933035848858624013136784958460238650811705635459916130958195488502947726196703626848981138931820650656399688407524680352999776708030523875166037763009480398573475506163796929190340534557643030758560761460749298114166298419785190070191304746589814641448424091954886488455834941814284255787059397321823262917596024233819511995735921802346108604968548452444800857356302151705291810832266515014769525155031995645409305356362425062117451999482399530448144253771692835590309145158570773774736507370567210236659855739592537155631210769940227879436542859501357988658301753405112790791344403935179349731257906939708102475872560150656932076225055057167646701014896157506214811747742164613717893755301379744070534194654831935246234648030736349961769543886256531438271694831702994281981970521175829240943401240611761350704399524169262538488828285380648366255561056813242417891487520018109522957615463457023876649080459752946052400771929558529968968743624829630290349257481610280390775977975970663466489224188274679938711472592722975459410654572231629972586196104011153281135261200611686049402278216035861321871485786466853950017786976302134184140508303411946818606904823298664070696068099022912191368018764050715977794307208135344229744069091976244002816024017092155460123304721124465274522003622992057895886351744815593947371350052486822474660381458957092305931758561161757809321913344834467809193639306338268785085676211438212364345645778180904868026700158798750398741552744114008477889577772543807519869160497229509655947975357996161523207198036068921912322217351932365455282769637514998346901764924689411883328704104588528012985468999834746227711870179029108175626690008748731657567013526921576871483646974555600042057567747125164061389581708886465041210209824728591729811415507088624646911683417077508533408097736119349877571111608773466253796614254936765716436467750832716913713701672526560)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [220749100989982822331802186752395438516986181947440568792999068435379711831062,309521020099808671120649242,4536534043891206904633033471868660788658931408601623227786,383166273804451405027224727446235853621009623535971726,231611125386356226737977850226213674593960095416824124824850320201528973389289,304443454355978729216320503878771652913039458163551640485838122480,231611125386371039292345862046819854823121833888570130642745106092454347992563,4536534043889958024790290661827626880537707067999248641525,4583495375061791606189321159656073966373606990171348044558674566770168,28272923434618827736467500325582632115965590970443245151996048605165940223]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 32425823092206162412433435004470841377978728011737020612492578104693480559753708257475921177804288795123472162005906455308546983453053380236582339491713589456216621324672735622185232433315289270481033493207566299960718658207328711408271551924039283042870335099160297506227379911623488997110225353510884819466946385123913014589757555756630865431336561745499261521139622810765090692817169248354679202497833658977641700340828744835628944249220527587301294794440567434971529592086465653865402922954370567455176670642050277309018406874304569635585056830464195339305381077363272178147437726593314868651617807043351259080562275722193653157768592940883648166294188029182700266041030899111222081800038280961146957826493429095781886872237959040928875724992864949992801371744031259498871307560056966365936137650894338409715568620053778642427904043249428621243809343857470837814637545352781497670786254246909461085257063455087270170567058913107299522835991312181655188715412549290082126006715201040308234871830439245490923502044844374678306101637126029722625309722586013173662189710800342245292939886134941118243340690675009813189840601895546206038978262715546005475160137237520622875881671860452548016180680524461652599809157317321284801297049638946409613868246202212804649904935997959662676169865798057297888992448830411336055900197684166072589187034309972610915104081797881127854712887496072466633136490428558926211914203689097362278986928740386323057946550054828363691006818887876470756308338885323645627190580735876996417071098696922267022105499784808439133089724362927181644514256647267284644592610530968116232074480352226315749633334352048134163741534830923820242527191657982154368603239931604781236441297423013099011971759903181704701972898208618093504816332703960981563738282143788818544702522657110472523944398550191434674548870049696543441690459253202698760052497718065686529910659511262437725367668248106825434199349375954862961828870506275025548636986463402455175764718115159465392124540825327821806134375836632326082665783548473291576027434718388204745984869632328941537810362997683090301620305998503581584448298532153444645693955146866368821656669378438828525869856335959905826906199692364671149968960921557952793362141820229492134508235340490360371403169240709380530609721340748430415516311932742049863548517704253034393217595590550343571676310844191663850044873092108149742064083506659488707148544872233114371656282051257764070946614864978321632672443758227609599579695277568149296109630954162766183410974888012870604224050344600212405762483807382894325555532563401756746264193740728559218320918248463513922583482214511867089535752694221693474129848847562264675620933425250291469880588921259152023134048107037501844545529707958988917778887971003263523739422640383701165394031884730767520)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [363700300766253580571497043090683809964834251392939244979866758692,112546777481653502963762653357622844628381003836967,20431528405648782477108725470523740375086646510732570143042581186021355054,37163286887553478584069815669982110889820354480506661757185770,37163286887556767765733093818809027894070424082478267510484715,2476109800747425235229465276141,2911978683707590456706343173571968759407631770473080318227616130068207,696981373615767816776353883671931686547188,27585225980556892053241351174418217,19797810741079603956450006169186148,696975389574500567317724646947443633352551,2179001769923538232430102605737,2493985965530054886315080881029481485899146984856754244300479389954046,362878834700287]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 11654841053053860471338662586946185521322668055591925859166437974579597355335027273904066086533998131839520655024675573163895172700158864787301396525966364657875593106881906389282165200806951225082593823672101229191185681278708983461532652086089017613198769882798179085094737171106396983474547175035630864454058919665137111388455070471762510672851467629046781228746615107064471600488707724050303579262549796072004117579826024761185964480946111254603954970482427718069387760455718386601887986411216630669002526338565510254199954111566600923682749468160003152199871810050417921108459244718673243174262516648528491462182522731173956343512156643400949808262554924714925406442589478610420778143696631374714745913811018755610100056791408881056894428588510332002157734493100860748083049704930709122537482272871799578297491148779496204055438580144316079896391976712216803729668979188691330532923712199126444614143101091003317780215680704541867545301277717243843269156917053024089733579092571216416942678250593447105384877272237085584383347039073899391643590497451380983278981347060802454216092669226326505724878118360418989158087844674888693878138454648050791216819797475118644403542993001342211817131850015098098473654378393988763515023417141670391902969643882476593788911588713666285526711988884780047256597208147248554281183167715002080921106813922358806373852569137182381871576718541413680756805406326659272724553954616787056247460188903791082194069801822796904265307574135239326631075499091027429506799206733641393825105832432658510226020276081909034011280154463277938211476418947908828725113883597160400152652638288007744420876804264772766307131934822461256518123701735587845498147177008174859249119359178416122509651178092402627964298259804588033070604368879445764309595815494412297019490755304375314199394189868310540817961777006293083196087749066667398486368484704492345437466203726690395238246075833677465407795359124493807529309262796365237113498387889142867847935139337563895336367451136470993169567258649018311631040430851207815456333085071352040947132390279077932787862679903955382960171447230686746700553268298051561765345779613088134514403070786940593301745139554761712917336267321474297184589335366353229297794682978250247312414286505891763195856715466455528144858552483795704703119243743251726103485349116928348037801452273919828214424657351396530985567500032030489788241756040437336969198720640915123019875423437698180920259003401807047116419537932740758151091271071778372623250771787301908297664976244920882596420112101530766764434539393343758572113568516115378075116324425796086980618194740457816781593609885073644109457242032424451412997379758369591961700995726806148825071031985142748683795878409559446100282061646370617527522111520856858641890092008017885780550146223880275963496894222759646856268825209554401278361985303432330416340179900)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [30587022593430725945529293236465809,2047282951019700642847627868058064464408729,3050424501787622185336264356063,304441646182781225512861881875963121972434063362219455522812653850,2494005716406022850994800761493783371551523173472437028882385740427617,3050435389646270299072333771182,2494004070901465529778161426129057832340931794431514104411785479516620,2494005716406022850984203581098240389691436777167379737991648828125677,766317200146805183870095101817429141490717779211121151]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1148429331618099869314232052659625971441499524523756761331966820420795955564949266314000664904973462311375203041319856132301432379457661491397431536578414774022448664303041780156937873831919404315601786710652664322109280693140312670278677943878472881325738621201631185970801508905651285556721869305029433186181688334218272483636604011874966165762438608185162772818243754756750977355931941808184576145228977588140472427763205546859960099783948837138942157539663157993288614641885688052007729012323597852267430003625371682326150603039130218191648414490001302116994899963386837221300235141747993458676198163921629731209319905740723373487455226606268734924018859462074909936991441995780887042292648145646116307007297810647112567835848645829638512867462981650460391278873495336145607364641980831506349461422360888998362790198150403219689568268490237602463468923315676254650894726160361902782679034290957312690851854886092003287943983688511310994243944855569896735537663821542251442450126465276973530619222500294183149810313397551086673646914872144884716739277489726608335106977035741656034258448291419519572382321324439541638350190201095555857173832016015767836203662084641926449895832787513541416025975661290782076219550845452259562239102432563923854166220153213093310615566852758732090204891713855170190016562428178219371106439874429975642289469519886060524289617967243080558007826129497604469218343043742796504118034573207431954816243881388952730073231786898116835661238926024559169755708589200733738352176538752774580567635011644568135264960554127336681931043501308504284792897734318783669513663019884073189111575974967206161102091466237989819443152350398531588895053114815309680128140822293235781044829690131000378042534040495767109445380905145681603678900368523032039874088379226303196110638254045749267060708119384141232446570514058417419189560979683931260817661095742209900634484428314965936072933519007075110251979386145413342695319095618649896009765961856551455079820765196588944389184405292376205412116985351286953195384429084575309462835959680993772933575437413282556813617822693166884435160080138994066995172140620068805387127471202309374816808628727408160606527100347485339549057852657330254302304336504971731571141712228113762881124540511796461038050473260375403341675647264438468626540177909697722353386880596673617297285961401174797649728101727829531432512925725883673746011496357281715629480763692944255226471811377652631650048983040971489914731077582421351940529693839938152972492962183937505036219183143436765797240109432482741554661587991381779648720724428793359540045228212370381497583999059174400088512868098983579829435908015424458208381977168186628947070617471765448750750337829642558071841719043041566069573034691920760242490619343592787556517025119735587281)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [5040518369665387975192694248401049290629771807,27304334014925337588377,1881862310573575060661037986676,921959448427185648178829048990098428853898325497672566,4536534043889957997565707141610605791846691667312598512503,309517479982376745077568376,696982703574168036743981353024407523554216,2494004069093292389159026524459573318883482669344598735827350866817974,461828554846790351815930809,2494005715401686573328546576126394051430293633937248057508156343251928,146230577040490960002082851671205901278,11232003216876296936156991664366439109783386439649813821174613947898056495518043272188,2535528504338870500986199634941,153543359595014648491129821264591254526,10304120437164933341476483296303090866502562815]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 48133594598231381220859014113000392214183756270450961593459875387457205533425195864980836400325525253627349037622678297876343206311795831071992922909446744799010088809232281763744989123909619323918535646789269367045527027515972593622405494098421735748953677342689307295268879772135382802954785766142774978751631839381240911041405734611522131801974975006118427543664759118883269863211871686798318046641586083594869770994749843539265991167013060546906364045875865693240383179526903273927930953143703630205719054929621028411665755059170165933443446370357337417218734091679960609720984463236854660657911849279007058164023540718411969666993814110051393281300610030493848077906643042398038613086149764246718361121372413150052187296412040792081141040247576341447180207642370594370522163689747696411600747653962374650415933882666233091327308496583267857903854667232381109526958645831852194668518481300179467418700478151383031358320058190377480374828903300298263604242264033636154451652460922802179429704608636736593458764448792673288324239743531989538973354048122770270140545629891061258700464036061213487960760824790209287427317823535885394728610714126041096356142326345436619934380080364869770495371778194744488108709299518124906736586327606917016841196003508039217506966906647967850216502181277565858923207232707729647488756275529219765202392484913432392540748641632777385820239167253940349726051760169330040368754272899594531035854176274908953172931513840762365640051955834783060652615356840650967573850654284462622325638399086607565034532553367434045816906067905903915279303004489401018292961500924918405509204473985795675285958776831469004684320291565866414784370273938350387537868895146956711170492298439266442779282843918032472069685833706791631880420492535847529276228035134237195291468821387053171835807276179769731173814162958233587120250222643793338400987067329568419455187883552890496978015176326073814588552880327482269027611398323963370658852919445222828966256791611413213286173061110639590748525882985113465988371067616739780096381592421960103536790244469047473952802788649446713518564623018680797970975411268386009490413772108916927310964957808844739482639651336739722420116422391786008636183963206180163404208944027012034440939760469863149792287494608942035397521287353199329929676909676777236755756687000389352905545343470870692240326821105980163434326774188743989813705275929383849050954100528013399193004948177226826752594243560392900387227631021830874847111203308253020525411445213513699003040368917630793147592684102955156478907728760378693368680853697721622996267719236269018749770116636299679667447438300175508815162500191383828687174207723593406404156795196080704155386957887591885632930072903911900058806177231182958648993426485127244043341772116692481200755826218240075301223478344845071761649255667260426962104227496137858476)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [880091557625452693604242938242240111055520541287780271494602871829804562983283216989806851109,28272936899792465096494473698638448577264892920033845334600890126120416346,167369669514231392322360031682674117161965767678983391478025161057583845799219,20642754316529943873135194372454660845858341204166944025756294752518214782287520134457,28272087575884516852924029715180501849451228425723599089450121945227392314,304444057055869943033269845712572191946671942283557254783379633504,44394802400705186160362691484779271205574912490157507592484269,304444056957745325240789362446075438804393318789210841076101215688,2494005716807978086316224818817546046744125214502359522611582040733169,3451136479838551880026987522353588952868469723894209262293937738511871]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1706678215056153033413498530424412777439359646992992364627757167588437861079879044295286941083976359439491502317888799574036579362474569768960282112164113826172753898876310710843380637220712416427988088208772774514285072178817798078191384367372605152446696623632303032805852557489756076999057983303891832246564909178320995773206971845981306475207146717347291288922656902857806462538810849781819652351089420743815474447666223511810277117510414866664856772646623780024826057345636772430046883237743297199255077726555881101958744260469158992402135948649045349309176693349794420284187573330028783218175004871367211961947849846696778232453069889160301904468842526568553835831114604054607485632035830437180496618407276783727353026576810848866772809044768538446436656829660685556055970406881668351115066125434188206420201777026500065132647097811589075584147076777374916979257228974503474647441955219214474491363112405529437753717016850101470740094310622971129947456992518965195164901434263153340131355524439749712616624424525374893786233384384299909637600408484931427110177533405393959191684295881179103936866488383521030292689380067304965929874638592827004089000175576006898362734522586672667046203217087793017804263491396003515784023631885919982332798380174736074616114468768681754407521831631281483465972970246515840521116709416132823384802864574621917612917156216245063128708016784951264422354531621395036218939157959422233751249962352480543660785669561266859886005264924061692138628721560073901961933032353438286077679345814321507767149812944855144791811596417129491006446857286971531165995615166441700271195888778305648063815828988814092062529187572208450198677121442919011970521200826139796494276114769956378673917341911015020473866763017597415656354506644484281944911578893912933334134469633884086408013745715076545791090530261885797544044406883350337523874562702126283340449967137835500608911478042847745233017649103822627424564074300021567714818468905301991120536862592388346082923602302490182836925073168537658736610494382919723622976983890368386961788491111267991336081802969012399169356941297518999751090189159964060389044805775672809557600512064997305585032224437589215779873569547446281676877582180906881338979328243328257809887622004848888355086292939170823525722185644822918648743603306998853985120820890230321918296114124954362055398178134864712203627924062373996029743659255951598441141399564105743211127744559687028187685265389860094500112790058550560756382798155388421446572318578289324805191569154244963657068696120134544874995131784059215378558286128730391823940166636139909954717417969509844658403191214395943546356811285973535253977363462862757788463715216166246381485831559911256922176829428996340852210355745595237981362036195364034912765)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [4288379048182891887777912223386,4536569967236300096346022495122343103899210277925582993051,2493985965529809737913279871798943661384515715962429460240215918966493,37163507623791912342670681982889270930389988457904914857129976,1386648813879280195709520738299,25556707715576081855773343144802303]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 430863788506658838669988007164884270178268447735891178783738294688725817508047276482076523284088553309995274418040487009844769628986184502812689171098461742850048193337219158305874782598196611032001919862507030061910191435250094754789983154524277943231858094147971373380230927513838166712894443327109961661549515245377945348526103066194068380745086114802550468499434178211113092395735309990297114469412283676877625292047755436548733718412570757896098781517697233694520958974277740728411636906631033822869645105005455962488929415198651851467352598226262002612789167683047578077490300250180985018291920461789866841427994701264971086774279179730302389424392723488092413579213467418699130394792032098765905172159372667700412118334094272544638270408066620656779423252922892265798656242016049711922446468689893250112400838199343739030854936104073225168218705429953035448142549814018697031924761964586140560346728401833664050341795895265188235056084806756230521715735207090185656349782950246163683720274044266923524124482425039360907820276156420388856253142558810554795769162866082702651842500235561196529865585351085638296026193590702704026518606705387927998043827388318851098195612033644361316407529849112815118103321781043554888283019825777431122206071083144933670801326066850223717139775801988747810419591380215613174196513350674817449755479029457109066566006463794002054326298365211854160552823323297158560123172857930058799457629859942402744818467283731863114674694953481874864120965347826573831198550611982233989023408292211621335429140243073485364437075489773036757903627201598725210815608261949225925205591752027170314719687572405649088573490564675504238025414257859795859861373981714393654172398670171986910628327018134920175019986135289339522782838989871361058988787567735624326454254012379520016592790367587845196309132516426334884241678377312255941782346948444671300526703381602124968094911094118838032660010644637355861814593168818309627170314833621143660972909864928266288864047968798958460111649637325677022271204838343909954596249697099262967921103394421839425687069834888517495988940643179646439064867471971100522479192917521284245062937198437913302788949978395249360402457547741993957632182196981015598119027033935442830231396535747204168184078684614710386369060606562151378872104652866434269558101297904458351038081471144678134680663122513660972015538164547098360933300085282027581087361686095327672813619607430959846630847052102968093969927750249289119100234477961354450008221456821990955577812109405104839705442762612282726844737071922086590938296774939709209320402957630738121743131366448223684191531444750566461269062958120736892730201380759510524326808800304770329674105550001396657742797532189668316322774439549238626765734264505740461665896331462038913)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [553776128404535888374720110059888402325031203457399090,553776128404535888374720110059888402325024606387632435,553776128404535893691875521732504043796348657560123700,553777955950784585024632217663156894929912166831552821,553776128404688342850712093733967381428092210279545142,553776128404535891698033528055130234440638067139606839,553776128404535888374720110059888402325042198573676858,421286330206360489255155826046850384436701912503816384330766678443,4536560987770240427843272465581235404481509664891655879107,4536566977369994728684398844287093802160473923195041675745,304443454356014651829860050099162114631784071187873665564686088703]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 43231602647449383892270926201773119216813863960682050696414901855083975083144031418677593249120576756013563823566616453766194678173084372371829189282952437554454017013119398950445788504462987788986669099831865492883179469289154937676786859792659142384220587316969226369423819541267345078888738355695006125013469666298887536942196989459269433809061397892128265852316124927227869990602109389792163407723066019864360932143453057628695450655530916738741341992267115094267400632761268057639160345900593117545533034277491967176192515766830735155522414992735081754326480930967762510158876687812871071068850473270385607419668696209675609917083797644567459063553439765399022257437790322198252104700169971480711877678393991992163313150222040700501609289210059517934576196951214890133158869462120573118047842474656817595465925320967832147473074500906009441135296375043589826837117834887909732258100326425072408787370645559573070638335852966226285188822864754405685542266872926547017301430514302846351914715830233778828707662275774509780857473925102921021613694600929979160648703539542992841650377205416061856162135231090127290268186429888771219266031294425978096122501097775652001422630938242173854880065466923478341922666703603695022007429078638070257961446000986442992216715432793056630565686897844790240204236256169745061199885419522856276846691166046348604336095950792092316408330917347441291371717129917663432899091077451626095639226726815479296823703071447102991044361722319677835985667864249603623178271744993864542359473908405177766894908392623214018114225659065882569748829557876025574559880003244910846101631488690049736601859089158030256474683874282456437260815904220740242571320511757778987886282843068932946038007880359052422953616183684900940344235420443148060090831272933677394765021325711489676738172508991356608380129725123601380989302389077113060359787873566699549132572371210335558524760727710827930266141392428280710135687777079073677282258394461642329044958799025779673012670852480028251177624588367574781101726252922511231991856419037515317914212523988249324005185065226611531490055848789291980111849182237595643958114069245491378276669034968943072460230315422024478696588311704068141020164563118042292938079251704753865045008526267762311236445179003409505939509915436440320839205843304010142308075341942788749380907572899823885466178858537350346358959729876225128471089243745638208887641960442802907929311536253562854597864576767320848830953656904960883921828668603426369335532284311438294256646547240065588041374719280281049887305420067714462654036658156626921228080379388604027374262092292415886640124003408932286526502816423122806470498676295909643172323669827206721250461754431218938109127303955512749505855114619792826912823552853705053319195093205)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [553779417452421915927550421347989611212931822764096067,733390661172203230060192268864657212913547652633131589,553776128404639342189875478595228655484622035657095882,553776128939933450204800724207901689940247427879992284,5149738805861224219318116800419417051046945255209245801448,173312516363256841539313374895667692608478715650818421762283504722403456954192123785878520774833671708317765848156850842864385023]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 1069799651188455510032805390071073352898203462327180146891249307105295632251749718699840617887872613610179120120791686253764821210903941784172919319398494646733207124381096186902014033608487571522029418262663143705243906057032038896493976919927027800851565744303405498724906775455624105417122480935174713654058542140227233317047004617113041937168442529875783914158212773129539092743084616421794658270485974955314896860813958355863571521140693266400981286536951588025661017243758009554514055187337494282342960592595067305028257701008679278601098995115533960274116051188097661063139808771152691041152605311880285815105113797709379266332728200535151246806534651804355855635391043157432510574651456438532147597506325901248534505828303400846097661432427728878787336625488101398438781071145275405073914367290096682017857190198714824473451946989516199867076223780259689978845576181178596611723549958088726159000986031518550809078084869635265098240352822612214971377254721369642533601355288357240935762114728074829059549766486528688825122424701711537420827240335686157628394817782160925970457129927309901510352565482378935836786424828246358668871712654706071691849670269785184788996802758721227301655573680907634656253710579676694517233533438748557320704146303054013119029829748279452787815239312540791604084115218456705088678116374802272059889341262113997435950612096001313021458078516218628855553587587466145459451101774786511522448825474348653984051426194645184169953512736490639666991924636785741741985020587398005701591253782849037252888098591628495202311040627619327584699039642106123470701409793580448689288147809483796387696332088063796099018858936101026575709395678961384898222698100127713831381862922917273335637778833701946016602596187125463075022331650245257992732841131770495724316051611198087830384940546012508053279554395396279112712542437043230530024355517815429246312659949782627885833211736111837679864149040243301941000229649224631471596273517612419012729578344314414603553912037757569343751151951732904088348600887069690629324878603572462086664836671402917760011581224807885187164531341787345746084386046817785486618982813062866728179642037029182615291904840268232935575065937817046547046756203229298369423293103121243224026865682316002183711954510277423917610174342121443883427752475506325090366902214542789721466155731771690581472718219553035041725120275691464722461526680195544589469099070360358349047124598934774640584848793989522093786593569345926656815150032369029247894732725388498805400159228356970707307538573558952572202914534466052446095129996236942507354039088577699518772461200947386659479298807500567867926589318993024359837324130336173586202031123019309535298519051585288377576736580715375879726039292669954)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [67599625049381822311367200935044970986939869494316]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 45 s54 31744 (Replay.Compact.unpack 45 31744 197313700878231785997626686653458639975049556093871039260568347659495725774835548667956461949138863489241353866384287064187270463153454910487989424636132408349831893923460011322010828254746189079350143922618493240373181635356807793540165561)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 49039857307708443467550184153847651869544564827590500352 := by
  have h := step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))))) 31788
  rw [show get s55 31788 = 49039857307708443467550184153847651869544564827590500352 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H4 := by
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
  have bit11 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (49039857307708443467550184153847651869544564827590500352 : Nat).testBit i → i=13 ∨ i=19 ∨ i=40 ∨ i=44 ∨ i=46 ∨ i=49 ∨ i=53 ∨ i=56 ∨ i=68 ∨ i=101 ∨ i=116 ∨ i=185 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (49039857307708443467550184153847651869544564827590500352 : Nat) < 2^k := lt_of_lt_of_le (show (49039857307708443467550184153847651869544564827590500352 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (49039857307708443467550184153847651869544564827590500352 : Nat).testBit i.val → i.val=13 ∨ i.val=19 ∨ i.val=40 ∨ i.val=44 ∨ i.val=46 ∨ i.val=49 ∨ i.val=53 ∨ i.val=56 ∨ i.val=68 ∨ i.val=101 ∨ i.val=116 ∨ i.val=185 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
