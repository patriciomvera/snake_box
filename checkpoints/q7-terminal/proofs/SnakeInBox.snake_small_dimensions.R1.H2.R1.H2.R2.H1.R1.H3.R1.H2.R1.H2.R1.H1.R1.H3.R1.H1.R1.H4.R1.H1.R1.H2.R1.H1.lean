import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,107763146592285,90169885888542,230908448903199,107763145674784,389272487235617,406864673280034,371679226531875,512417789546532,406866820894757,389272486318118,512419937161255,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,389274097127469,525614076891182,420060423622703,384874976874544,525613539889201,420060422705202,525617834987571,525613538971700,125359090274357,138553229807670,406868431835191,420063108370488,406868430917689,543208410681402,402469310664763,420062570451004,55572860989,58794086462,63089053759,58794152000,63089119297,63089512514,282920816622902522117689411,204529834561604,459650896138309,486040249208902,521224621297735,459650894303304,486039175204937,521223547293770,450852653797451,521227842523212,521223545458765,208928418009166,244112790097999,244117085327440,459651433074769,490438295785554,525622667874387,459651431239764,490437758652501,525622130741334,455251237245015,525626425970776,490437756817497,525622128906330,208932176760923,490441517404252,486042931925085,490440980271198,552014705430623,490440978436192,226525972762721,512434434576482,525629111111779,512434433658980,508035313406053,525628573192294,244120844341351,239722258862184,235322064867433,525630184984682,521231601340523,521231599505516,525629647851629,525629646016622,516831405510767,31947657328,31409672306,31408623731,33021464692,31947067509,31946543222,31945494647,33020809336,33020285049,33019236474,26577834107,26576785532,22281818237,3664450022650534889795930886270,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,279308438048916,266113760596117,279307900129430,261707123101847,560817778692248,547623101763737,547623101239450,547623100190875,560817241297052,560817240772765,560817239724190,543220759761055,279309511921824,274910926442657,279308972953762,560818852565155,556420268658852,556420268134565,556420267085990,560818315169959,560818314645672,560818313597097,552017925607594,3723878398533908750322635641004,295011697808224143180173493,398064284766395,398065358508225,19797929666750622442888318721102021,468440545136843,249912470448792993679520171247594639566,2416735833167861125340178550992,454574999821002989960433874,468433028944088,3723878398533656493758255763673,3763492480381300689685440237786,16950504684325989337030410764894259761806741725,36011917996005155180769,345287726633192,111413072105,102286266602,36750057930947762262254,113023029487,102285611248,112484978929,86176993522,696956778759917285346620280948422588240116,99063206134,468434102685948,111950074109,102285480190,109798592767,295011403236843491831714048,102286004481,3773395998924552176819246731527,696981374102783361978077160749058582122760,101212262760,3733781917667420008022474756457,236619865813851644096680911161841193327,401545901346539164221193086333634723779156696042527376667793428960,162183098089586603520508360257533546989,295005647095979992025797102,295009779797226819542749679,3343434936444797941018731293215020628053248191319693068579883151299071]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 992690291821465771326284291478565262284891292653467241876241424892144713643417245859570286832235583406876936378244302618969478779181011541918697752437275338219625014841375155763148847478708903912594665905765676622852930898223778343483142103801998687215708501655952068816327423273663214027954807657919628704248245427878270550524979605916543235655733310877666619571853655584282453457112071684689605601902512509250163077883683360855963870090398094124024281396675011558458300418450042950542601700759792699822853889164353470525956873778821951509329764017744343803024412654700160232036815370063754489914751489625252966063617900171688670322358390274399001089575298641531368978885287961116970139252950440114497506516078927889099197093974435895209928319501535956429044599176839471105218099263780956426079413391219173664770128893615400395651438800858145472948165186661989502220330171782994576475075421285504874547897056660491786744403513304648077236992513397442040660668796742565838584164357123520710236166545663936474381049507373232353774537413380820122390452490538994798681311260091273951036612947430111970902626559054613133517444783737450696613810661216000143663921104259114010682065083367676961699028369091818986562960540916586473375598925070686090591901306803490844800951235322725767824310619949199061789737916639776857009355825091834265270498451042252821814201715606962990858262512580654221455262085397312527561550026780185284284565484767746521339539759770703367075123706494998633201140158598126847991289177051186773131061823392516946925038314413705220877348086765518884013109992961012057078511215691089405446688102447319108949261759333952459975044959587985741841935119356926415895278279058211656533400312137601819803827048865454446706152003239388442946574175935720073926718799863390101169778719837449739806701077393154868519267758218803080890310103891121111681809458501867012185012602083077470052916465706315544337356923175504860996679790933082470444863696939226572261410713870020791314059171193365967553420428821404646786553017070172868671078628448753607579004468549421762186162385300076871094859801613097261258007426876211479400253273184774050459021075525057849715626633667173162084761897243676968370772623605249942305047590291764938561050387065836310440287714292057292835778788435181909878723611871825999852486283124732335821315297510848582314904825054061171568802858346505279315486580207819023711908147197746719851073258152713300443058135139928753814470979698648107325367946052070090129121377107318673127277410882412609627243466865095890332981505512907032874952880524050789851908547712066308419130119231179614367914302610872013207144678572889295905516297222838098991258082972528204749294319221034307946521138584027972552800159497480912913475805088220433137717640281692139418318076364979071104390994064722535355349227878919423319829449694718095640261221862587819057956351919998456458253293630298124466095409591285229353218332303408002978219381906966204953053596853678735918719242470768443205741532952094414131134304538875233104978831290544970080398767077764556890743261292688898787056477951660028306969695108322845245465393822444027170003631502632964475725099983436635030492347731699275724673295622458566220752929700211025113157228272776670363852063915920607075209237320912147935331327535446192219428289146498682381616980309806270906551273535818342611101286396265490219126132378437272061644832267444255374945337578474647534896597820130159963084232753966988632954686757422794760891932690790648761534212457444090794243043721324484282711830083074026720386588922797927033751605823185786536269447170)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [250568889313218673551303019961871634960,297431763849446150641553964,236971304111765484544889389,3723878398533872666546276143662,30506576413988409151515737287529009,2416739461273719718727813075506,101210690110,3733781910583005487027845075519,3289464026242212281678129894213767844688272318068568696119498841559623,295011107962811134633742922,2828570663971066443,295009779797226821958668877,112486027854,101211738703,3477198968457204304,20284875877634163164006128634532438,110875087447,94768960088,137392037854363714295257772968731517990459585335912,27747505070471363116819264557585002,27747901236672704834013159349850731,3763492480381300689674971222636,30831174205481346995383677681537649,89161101089118021156007385456974057397320636437191,295010370093037186571702984,3723878398533872701730917683913,30506011840789485334709264214954698,249913119525528898899851203316887622350,3909597323735077583,2047282957915789238776467919671210595226325,180787746176536820089159649889864159965,162183666115897748210511163863797764837,3909592900726428391,1911606726309908463647973577449,401545901346611003969737374177040179882677400426275091441253356377,3723878398533818623346989601626,162183665868291610893845926274540933980,5983500205251345859899302499760570185357454904778044740518,49016833693405166970291935339601763777337930645399025228944350,2228558062140731386156382589920,5983536129328617286757814337915421857201217213573215785972,309521907741522755330184181,3763492480381354750475570648054,70912124724091497759089589267201516828194527957630891468723199]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 111644634161081303015143624662875969521812273269441451921928092161968160887951426303854703833051324384915005767184203807616495969108992541532675955384821033131435558490604703030159021163085322786324901583744377257777539586036762832096816738203073691551957913405232199881802993345974421213185134078557423461380955915417239236424507679932199747048654907033183402122981549808322327130676022577521190618760340516662605068498697390628400877051556882781819478779215531955833384249726553585928597139442746386823525738463214457380554609806353744139161309716407683678577904517241266114017539199496683102090904025562420115017754976595036695026710014022865523097902224722553069196121314357260092643584139375789151889889964703165312806895771832575991619851171844100281315167167839596907237248392219399475728062335450037665397035318602112882024470694408679297803626469453237630638598367374990324541940424039026515421365197855985314033191807024235803006624513218382565874305116761766267629417720562011301512618794786348802066613238540315115520470030430003986988922990171639723492902683725001248942716216413703798953847662956941403996498294659606274759869634878078327543606070969451789339788937342852472719912576949866655793852108826621495879009943150840502705201693028468161950663784414308290942595259838603644836529804659886491541570066312866106392805041955111323012981018838657636976455112609333937761986577497765056166066020658791043895892721830766196225527770611386385100805629732128607611623576032183132700234405955070063231978810382051931401978768611122622574681753919817679739270105989910459893624904592611647606779728743578798321784832745512204090403440101770438552483123073572112293662529482567845199590906049903847182004246443765551189085661770967167099687996755916495743303194631974724354183108723134328256386404644508775881425810465230976706275879081151179008531314705553112249371217675223596697213430319215682037908936117840098710078507501059628060542493516246133455755790689527255840737917706210530920485654496019860006513303106844666047683795360711288511596035402612714942949854755824368778974940300619544799055330459971664730809118845085323061279554282323355969516129853340750642524170146978695327417396168282528351454028707815823573978184246247024023400091862569686339380194423498720057858131634732613553671959267505028441786748779752764016015161565722878819076602355093668542325798652848508350313182410061942154565246425423718526823551472959392605271240076559827293340132090822148624079846405641943104971438150097273924330825537779731491907453613134970695379429617432985077116336327989569117423661037906046287945226127653873061354266102373940892487948997974844161966232617977323253916975234780909951421944737995052385295948079871220867527824169334082057394109426535678575153361799638630245301301205775883780349371861675369192908482423711343032604251213889227543653622221821)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2466237714718169757560147809337,2972668251002508347,2468265072335000640,3855294611787322488,28558900489820572764194748761085049,2466271569364440307728103642235,3098725050708694141,114097165438,2828570663970149503,25963990111823803076141878122157191,379621450422038109478524044,2179001770663443881926211048695,295012731510465797989471480,2179001770368223919152820294907,4149729770867307780388580496637,89161101061869510963661625100021814828993484953042,20528215269236653302680787537270230,3603145811899356631,4107722697297139160,236611995357473429665866564333782472153,25962752096817538851023880478266842,295005647204097169408267739,1377629194593450802139480865798587681314271,127330109599730532397135932024938836938699322116618427417794663364805884223649790445786623]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 303652269665275615783273631289798770285366164059191698000833067035032712263374614924188290207305997453626899259142689834676780513578125572638056926422304132335034779452375864975922240760550573567463588252910428188093006913899227289795273428354228433108421294769710866605261057451145293783158836721786375588021984646515972924975549985933859948276311536124172866677011287679629905837533692458332925951597524571725335285618421094841560445799586410534069347105768567367748341229304427834908954127887176690474208621550407290042448592485669681478592876891829635003079087108084495600620941921543119147992366608600823230187988210526931242817084256976746188822474439955286295244255069370543349524814522101066969111058689868732043030803399388092649572289800986464698128127398286848747891926477541758241368434657202388808841743619480476362415949815569587302593988415964815278703014155558991482148070289028440537121109471487623447884118522096667367911611777880998443967459041394488223795680826594195217115937548369812432669632658756607161924943143558544738327610550090754423275609204629151214779112330843002479608995001869354616881721412225278766298162665833919305506755376523751714323551129244032412865921633904963593925416829247158991163036864645808835441710486028019367361383808909707663943127373699317829286092856450171074381906125783780942255766017047312906975132986847988514124544501234636321799294786752342729172492188927817737004847003504309476870231169315416350973807704247681048722744486774961142455819572705949487703590429013834678633559846431288202340530733309781200541036095482519467292569144264724807487562535821755405679565972855222913826767085210410047783210691923724897396823604132008980178553817717215493987860635644040692967996385414433050715995309358791918777199467178934820780992576883148135723192550412763240026327598921601563738672573731858723433425124702185536179224208925901368987202451592904666160629565953679622584897299533335660027210505360344491880685580786567394272358564387151332691837835113175060091118854450351294840066238083305311694737607968947617557906075746337724950967175602438110937448385217058943644024414125494211339578969940051130577659870840247164893378692267847207784349600809937732840313345787734036134624588162279577788736701836300437181760301224943151403460451528051506557680948878019888701126487786817700434964212790461559900532428840751923986326243036439467958158178907809503028352989716420158594785956028072531664726251357505252869160227695582152988619840750668821456823078890348484443139662547478851242494319512533341586189126306348169416768309251101951947776552301058869588749938801620996467479747003381972417887002400861826206914860578587289751958928786730009631553185392662637497972516679844645460033659304286672181829950513248989493083099576089542414982408751638168314320510899134333458405)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [168167139485570947821779613340262209083,295011107962800129048352318,1137488195337463774521217262076307330117806600304334413,249912470448734965240088564069313517139,30992789678531565498054730271528534,567352831907440,39195907700,24795162540335207421557,29517817253581004346998,29517817271173190391415,29517817271175069603448,324003335781555780356019833,30108185121534821668474,3134852824983639676,3711313577287063166,3711348761659152000,3711348765417248386,336089347386791491111818883,26861305980577678694020,31584104822205959607941,31584104822205691008646,340930363327552033328273031,32173968282603196323464,32174472690159508330121,26566410312165588342410,33650104160455031428747,33649960036470056162956,4143711926126646926,43978947499132458473104,3351060798986622610,4215751927441757844,4215778315720824470,4215778316257695384,129756600833689,402469848454810,411265941477019,398071264024220,411266478347933,402469310535326,411265403557535,27452034198080779261600,391706724319651455163307681,31289353326164871091874,33650536567599693698723,33650680691583862576804,3855534333513406118,4143764709665117864,4143782301851162282,4143782303461775020,4215848693592889006,191337842972335,472847183615664,481643276637873,468448598136498,481643813508787,472846644647604,481642737669813,32174977212080062011062,52243088967314674128568,508035851196089,516831944218298,516832481089211,4215875087778289341,308310029451976447770990284,20771713134087215073809799312283342,2047375332365407694500056957029581749098192,3109936301521524854325854934737,3109936306392582184694204405458,4486062474086586075,30992789678531565876379095108884188,2436561010782828160068721874784,93547479530522019664624067250888598668719336363878,295012731618618168333965167,2416739460830457272853517997937,2535609513438380711120368277363,2476177509891185314930331719545,2535609505025602480425011156861,730407739898835033812693390523813447502810260849039327,2416732202847744546635873949665,899405343496162,27747505066844585657975389919942627,27747505070471363116819277444061156,19797870205724148533510801257306089,10883923469466493106899130201784020672255367163,101211412476,649592545583834970401273473495686997084267676030507007]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 61888079089324196583914583017886277078070279931655500682560007833628003984887843869049909078964077644342301990031862881679877982583779829663773432499445117406153654400166579084740883450581151926365007116722502489294395927877965710558160375786510346978096189562195782897764046501825691791037662045722836739966517799706128409774142063899134995450587596734997401252816204179427329500054991119634824852278534848470665298560175579519008188300078545924933047768187805117419358418926725918693119397226641310269949032494381507071500778403312474987544056894427780034144673661198541322432146055852434145791120506615855904654143820407071007860971190808926494705759530661747408169285599354390072780300861919359069808904681574421353327511738932879089621401342831677849829935047748033255818538309614013645749462242464395761367816728955713352763063974125878872595238440188155348860938614594935464870096597879972645553730921859429945974847025666506050347172344127745127181380189089740238530376917619596590155921220881104423424137370620974831488200457898201080111541380739113478563803686791819212067534670764671949596045432067457666724541269198094881821586207741908369806679620900568377002459889109536985709434740154890789688037125858310920583270132690565586425728980907912598419836698253742305744971984563364679888720324935278552323072821516359338384651982456678289312530766748998146886274756553574498188997218349781700168335700893825963655259719081687879957790917978759355187439038228299612832504273316857238849117294155546545158255315806148026913428864871873171617000021183755968466500431185101494775982719715617100243730641522775588438486089166176169503178928953815357170767894663215516205659602011553476882663259068089266980315143289372454356391614350328576177387833972707307302108728709610364949539070744739993702610229067241706399827381754146011157215173892512537746423438837234596170437671580646140026879498840893841552743233623959802063491214402227621626958142988061446747914699525630095685344582281891980746638604349248415423728801109762652257749737792129056696015795405591254176614565788508940923543049771807823322884721167214773904900701630649808436067237889123532712559028073733519867948634555313977744080993781106402383402422979280370340670047517027196298103457954319075606395547320481031793368802248442250808488082204966759664694385198743661550767606339654473271947986759097873968985135522426574763277800319521511088317194733078541927056725557789495205108734704252476290609782654460233421952091352205173585212944766289604296394077786710965992674037940394535127882929078274110369740213757350626904064926451284441456757744810625436573433671511898304389293119783681853333950615575700003295828479863191474982685763307556607375262340392430824159508890755258926344084439811822942024391650761386365977019930456391860294092779761455215243429808672921516401116059762322044914732449727188674805924248652059608593600866867553128684121736816900765821026832905415531491160153130962750111972312577102493971413838095873308076704054885738195381949079200973865714769188510966090029)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1862132127383825342005737649078592110106645,111411238934,102284433431,3773395991840137655824617052184,362048769553844053538640732493340192177827450278452229743215384607,5709469936918560072515004448829761915332368431,5709469946223156043013043959928746906203985971,609134273763382,101557443197612856434628663,25962752021863400093065536457971901,19798018802064361204413032713820353,5983521163551850893088021960002269580568968481370205591799,37635699906033354152185,92082575611,49016833681418294042571442218361485395329533119798007975516658,20203696715578226576055978371226101,32027385062549857802743,2416692306082340262381890443768,2466271571725911845520245135865,93547479530524013912374888726013986581617123039743]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 167310324082954559174046074991667726182090024915699092724973548353180625624705435266608429223215771075022315524099882887489838976598900119980768628819340978864421649954854575418118492099729373572994100633418397987042416212280974672603551002123838862376851687122798194038590397628463847004720199741241444878354651518546695022937658174848496778831386949400042250276334578847370885652427918519786290793284352283599407569547003314282993485671537106613323117026390653358214469061287678892752196174302001946162030500091636863229164580353031296045742160669893930048647771499786424283907080691483558605276821068535345187110459148550675093234150914451306394471485906880764991654804229224862033734513529834081923534442352821870258410696597430772497282487308383315573895953006962501858871444478579638602044568085248327667799595486146738037547444461888538635640727530271564787396865665434511320414713568511600994643767289124744183535878722521126344451691709209964996691411029649826172469521992756358679821946068942547944384094245613587433945697407135668107600703539364673089755661382251415316783407980253126735839083988598722865303920693384844127769875079392507367277056496509738090415759336540099117238084968125342229149218795767058934071542569835148387532065479009804942062600231768393666067329078321107715269726960804809555320905699056234077516316719889293822229778374895724454499203551439032990964748505397223193722767476967294018765878525648575985535247876280869001144558900539388635406426882979116236693933792279024175982745381544642510537783594375939435555270861956017233724727517733167319539728152705969015839884190684424056476486616513750189056634251426852289670750126147312683068481021936822849274988124842470790547527883580538466486809454705026185775899997293178837336449419532694636306365260406766927532096221618742353350020916227017704597317033814987253819832859836410667156629336351883650549347790536046493354077369369612730658685625046667121786928615909570349669976305890418037133018451145044327836286361138462675518274599864200065546142652044237382517386620271994308807776060081073648361193229422181928999717481688207768543075550512070840707733336192931135120442793000856510304626743188739589419976136306160847786912747574875208519222822955216889551300810069673503350155454091540652385948102669216758753142345135237806848078451650289215314631617507172299594135187835453355313145862967033050341533581697877469180734575061189806573691463308744937504863041677446689712311629051588739838945541467966350456569060050099781774252576416436617046592604966206471595552274933276913137915714500582303725700448017445129082449166863984424546520629182286410750207961780619490756042042454366971585623728895053635335766473696173670813349190094300819310126545834557664872806722093875090848563957549636605)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [1393966071681323238699775541481266995042817,2466271564641497293737410828803,4169522296563682141103287572997,3050424501049752422387882793478,2466271564641623431916009691655,301058541002038669656857098,393640733710860,249912470448704741061580530212209957390,36011990053599193242133,547623098325526,3981650504696470039,295005647258146966304594456,295005647150023187554441753,2416686258943944477469627554332,2476113429001218344078231378462,251482546378110312668207647,272039746142385536235870754,113023687203,468448596138532,2416686261453242209024809802277,301058541182182654751971878,278080538119499985328544295,2846466286233033256,94766930473,70524635696044376831553563708565876050483240278587,36750256177291491482189,110337497678,46773717312046046712997605638513705534516770937427,309522645467146318597036688,102821304983,3793203032468739777818262510232,696982703330798930958641585321491863444122,25476885445823421776092824539732643,22717170354137377332263135847422628,138859159774919820159443671214320273509940840897199,23762234893601007639219,27894593875670116113086,162183098040041196655242003989086902977,4610216566396859947559195796145846072134875081630353758922,308312834257907733994904270,2416681425749873643331191478991,4467905097188940497,2109658994280714175353414523606,1388496958548881500465190639003944322734810,20771653702083816029053481523878619,401545901518178664798306334044620779103040016665891492317678935020,2416716486811801240304585710575,10884075927268475905509814337017801111770930172,2466271567593246526307025296383]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 127324198245067739010123394041679072459579867748337052598076124229176645510309611951369188579176677303102265035508134913413339071258297392125179036531208038275624846399300200129700727040626911017006871514731427664639814485954773067108425523594709191374879505491978983248225303694167878615199415710863646775423992103339745813977904898339001823525452031877797124273172613028390647567998870456228081535274383478282148575148838033279133866410608146524838374969760606201843000959281700889160111338279382307924970240221679544713041726386331944766192225166066645753815467757490333731329906651180679080580927670644917128375504499249829331157525932065865286139835994327123355197308058214995737024529854152883716241183745651607819174142139794520822034351815177777693815574684155367807236956457164296675860740808544086886416922923428752711309357327348181591648754543568813849051631164502419062007635243288714465018567679476466599207864231793154570517752481946614218835984278735531429959010578654726915934347161020726043983924059166931365389076943438421939214047822722377653220155213673858841631505797330544808209072444254268647128628098010586102431645922773668755323673438594796029610348359787880868242631072739882759359344337278422121175416261633519289812510383061274132623686972621054173292091752283242950473327044642837806304748658039800687589329678268526664708284933716965626542458557945890857886695205016986531355337838276459930492310241600407884792661403941399989491752510944772256515145037845305609450118933335778114360491635964936834013630285348458225134599849409070519854338572923601335831341215145054669561418651496476063537059228170938827157631517367852410978123152080551236619409115699515974678009745722467289284845108247790400522384041352786925964545921832775791708094662878745847326624194142778087722105050110640045147942760229221074292295821971898256182718808322311034934966751132405367405733209494868058296836404417429686231758923772688380847089261090263147521791194944813657248383939661414164992973942304328198513375413547083728154049724086691568729897346856327225422923769748716930312915164713707012986025680036196231924026493179180978831933717269108242985820513397860050148898437091117335667101104741817958109336698966488316342366037818779559415121396786375654359689248308377896208335160380147257160173153955442561035850504423171598182021915540510040806168716428098460326128326295442442596000314806288299657344659299108757091934647359848689623144565644007589545545411408945432410242904180940137010393382882727993320433204240935506723112098277755754954055364486000234574160159324195662736763766990613157395648210286073139719971819533121916700091038301445733537135019635444945017395819082690089074371660112699209658769351368230183576376037688787124730669184548511740698660471618010131691826432065100807001381628577759182121464764435480595392893802263670713272090957511453666536327018870164082934288)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [5983500205251256596993584255171079759581604199668773952610,2109658994280588074563848150115,2069121502376488532262019579972065099390053,9679683183549491135212634941925146715546360941,101553901350693110162791534,13737890662200313272906749523541115590641065071,20284846161028591721209543445683316,4248716608564269051576838265974,3405101791461776503,22717170371062338806881139237854328,478747906763619759244778617,138856662036971860673801454674907067695233898454141,218002235469401622465695805461166824574,4233764126655847551,4630230433353636992,297428516934245611226209409,295010370129103360006691971,3733781915305984529824146791556,3289475547184324365242490024760794369440146310637184311680075470871707,20771713134087215127826616226356380,166173703189637101787670385428721015968,309521907705489559727774881,110339333419,3119755196439147967406891867437,110874172718,20690533973234595540424794495196463,3289510104186711945404285591799091696223775999136021663221044832509334,2386957563523451315283724344727,2535609509748563508814213520792,86178110873,696979375635865440794415236090391373356442,657512785386909,295005646843743204630175144,4477449137051989036062544152056804167768276692104816918037550508906606069888040378295945185771295747208257023]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 80879615411253778469078526798078714703491928970108097881576240399577246151318835384666828810912756987667409226840478299684725493801451299167252225953314087047432270793377797699375753798124837605040903079303641576500101889957157714667024050600036338562905904539710863053850828702700562346711099303777940740882141364438787130504593855823328594834329099110806962660127067257569952356044076199482415149896498155093311228975843860378304596262663134881069095613391464550002943659978483059627517308726445968107434492991169808243835877092801516289392418241415859300235178883763193316503360046943555876821311959973719770311302239461693940284621396938588285336167293763051005682187007954696019361191369913709876992613284216949269299514262658296504843118583486797443088904600874865588320334440897945181199574222128985305563419839948488364828480263077431811564405764204955138928889699918810959839730962023227382355502846210906751478935473083289830683289609646990577959638386122015958097869918966639222644795869590590065196752810292679895593672150049380410126298918807040515145859149364022302363257944808275871239106920939834669745998259389136460578636688662862163259218835858829375056571681806559751050824521365759870671655349851243287324556545062640575037543125101749693586497556216700037171023637493567838467633404271448112197229013824866484648795129776142450325311885198572053692376703976972934798655571443652920299749830722929677835070751398327123313369701675661346472064794466484991267459726875188991233744735396436294739990394482151440257948405555331696153175819698442792357806947121708617083627178110457303922620796771190307143548012539085707935396159461869939333806979712381551935802356723356668427812363263025424291243348478120152247312011447228777511039177848614302584358742550602936242578347305403845381679590172150639428004971982740428420733087153663011308537740306077914169253311901232187149969726186144545931094926013382229009191088801512207835115128730359469586540084503879707605500986531466315072136893212224912673128934562212493934156610087830536437472817211842615126983904815610955445897304259124849278438703946779630714505317905997271631485806220844431399224631926629627213268724171706274667826756793699839508109138665801272170616358397908906399263246867320937218814391245498881595880815875730079187852465977410188698005269242254497586634338781543585138009155101723669746826672010644402642805798437220815522267008553820239092646833538498919243168654637880176165575663415325587375800163158482583677391584032274288044625175847847305908874443106229309343820685456021116760040659992386781297386550781247252646308027362685542446411876672725775641110356232946818845973398602441174044127895076560490583853493808047918661268540432703500330127910793871986526965523196237981579502234835358982438095971393930041305297850220542)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2337513710559841927693408280078,730410298285214260421814811148102007528408126099103255,114634300952,165508440075380148787892417523900489251,309522350427347328759078488,112487014183,115168026408,101209382697,114632466276,309517775202462680950513510,26947666773497544256751908298768977840916632086770751780584035136810655721,994193424708631258724598454596856160480164704330752814002973841884294702520513276862892482559]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 59834986325572315425091529702583462285340674315182743040877578171610950234112457596660826372969625008103094754455355475382449331557952709618551181684431480199182637919903119514097287610367691400339561884505376571088661809704429727358551428981476000477949784212448930311715027789603884022924474224227024917761782350951777094037427722860222280185008571149641288342610248473166110952456784163472927781047480012287816824609462597419854057197276603155976205544254063664038827197509527992308426245522487772651576322109169403826071406098195207143226159567231011802467767792098562141732217768213290537427869116542519254322475686818077936413955962400446545629318960068723616769054737373000830458812051815449683213407314286019839260296973287478493795567200285328776241425935801699385157295212081492176757057981586805864512540255138526036040216480436083803533795851507394060945605522863283294118224618467539231903792035743008434955382430572118184819053086943114722703169210915380466234223820444125479277052228581894817305671213984232951417992648458851623933002708210825063190754376232605422094567815827142276007103925010651672712844435460916113855618889656641654948201995086029166626475520795424056461979112948527318627662623625834736696050573966128853027091814898677281694206685368548584231219686591339018403811418668610912895279244242363824110202526176804652461375001529993763725078358008450445572083077351430507541979967171313048426753495658427900844231464312556489054515338949483336387136482845420247645159002424464974056691148100079696878482471713708444154298017996058491017730977462068845093100771120520240129412415102452469455460379437555544079696775269701686378240112425372994017616751665367755667233486148037324935257620769890486476864627528220519737263914394507642871682028460668241241011725018987784863405922534560859899685133357302128915317466240561394385439475225139978193527196636560577507407465017231235567939946069473661509442272630523506952781654299320027048667812455761438863301621780628480586589461585787528472310719615156759984696219540508471107597287351278806010712820743711616592481678722034852525340337004935304407269300380184619005034530972672874238810747865368197782501285704026908259737756502800211808674175148934882688675098219425064929150019804570367811186877576830738894914232739723729308442147262787656864719230946609679106242254039160718276787173011727770374677139486710104331817760609277225628290925226879540603301826360162731068818359894995149873920546288564258941764968292975459145724417156712883885840031647228281817778836617547230812434351684173631044371571416984399298246134252712718740597203940546338346953452763101980313765166500922212116030189689997087919546157445269021279242185254947140223041926999671156090361664323665993417712)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535609512109710710468713062408,37783526058004213342277,114095857734,3733752899757895970849162534984,85080409446555293239122726224929235017,85080409416844732296273599627350253642,2525698738978848183778019123448,3525797111177821447951516573945,115169599738,401551526218220252885376888899368190394847876052052357700393246971,170161711675713076072135289223885758745,152738340438469467284614626496440655161901146317093,170160981320800461591939052975033721146,3289510102780150710210086163979181087315262767500383483119934535508388,3773381491076774974126438883749,220755286275891753236533315968299251482058997374978893077092958444872546787773,3451289535065289530661709171418929354116867092594924679773879107985857,218009050923596809548317448351110013382,362049773841054914220152006186645588849791385113404139846920970703,101211873744,3535711512562530955135843836369,2416692303573204730794384957907,38482999125303535594777324579466809232617491839539922584641958069528840233026783396572620598633218202381324526079]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 198731790785412123092952898416675055469498829041431271001602069592778533214392027691303910538865028030618048391274999842488150237492784848330685381081764759835033650096940367554805011280015813282209125267849007740454188172184592340792663275817821976371811096978500970609976141877463162266360955807398042939472086580844099982527532753808851118880226082508048904521516620580876100632755193107393333261974626747723464884500542052355563466086739137862162714628319650612256602271542068782347654841293923537095864571329693053457531783403957810129113086092941876424089111088189551308999447617216272858093042350223933781638594896706542158145796633098226964118511652999758443066157606838772439960051104325214711050121101362322679580959877501568553436312349634161740809913085862571353016782794111408960407479190621546255434142772289861070197614366353170755297553449076389857965936099199177185783711530078842317879282576224060762121415229654909434725508939010992960104250085819964972201802181684766759365597596167933856911486896387526359660325061013192275924706923040233141721284188849934462106581368280313116792464727473132543057076066126890472083802638993150296070799105221115251672782635755374567986772944546183790465026713895487845114244917208837943832433681581425410210301181510329609445436979697373631259518406221973791907978138722850880927546250711311807116885585220185929594027507053742108341075171127565891663775465067848653446845182397355383056500348831670607690775915115211206578983566520903420604111444444230010952824505225408041885884734369006494329231026612013852276252227208013323524443514669656014613533684566791755855353446340994429913909473052613150893963376720294115941382180650783686476271682177113253116201376972605375958837026110068215296440420742762977720333066773193996903320694179394975622689787912663547347596497274572987952411358174388626239112008861412662802936369396856049571170666193194969321768064008483823597012274086674450191172290485702902109880105896778789466745158622603548970995789392947569803252041713581675381548837454922653366850440295890021933282993480890997964702646895330768344262337993572640710124957465764163476992718838732745711223887213023599859415255667131272522803718303950575395418355516503435807841333213570861664296183020450450918892792943559457698720306447594002631194326192953845985249599881447958062559442306592281307398458359280219327121472414061708506176850471806396021925698754951581853456378267998867823916895428863430841242123316997809377072996997358500700630039653761759392927797448756082058719257322610229088473684415186091586686512256654520607036846306817399270415996888561672710039397613901101187967038450189070557541602658132101194662830148767074644162516821923118975776718095525135442291461277466907445556715156428957028328)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [401551526218280115992441962682897813325595935004537464697353544264,20771693319789193640304440762835531,49017520290304242966223374510625816753894167639543046513762905,220755286208491885564908950043126868217876543722220407505546264649429915148917,25962752021863400147132921242690177,2535592584787088904005767176849,261155133526665655663469202,95841592097,237277583079404843588110059891242181416,113021461289,102284043050,309522350427347328489661233,3783299521305122741461758976818,3783298311640982981925326922547,409779652293270608739553419159538284880572133372508266296623899586,2047375331797450693488095628601432407679940,111949292485,3410834804920774106383757424015820679885887205661627615970256551551999]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 331734623179870962658318353471943764550118894659170940349523293518847355260954846962027839960897819369433283514700924729458615144956029678018180621605231225213174282066261137492626560751520872938471797039522794916679003001150657191554482300648984072580245716023949685434875041403029922507643968963978836437227493309710837261931284124649278368569016660094063377314788749774078287537058030929130690769323356934169747213989242769025643878270646683539572257648149268648255853547786059538173306235879110591373748138283156177903255933082341519220681979331655539929512887598958138582592023335337849226850613606446743809673697636775624322763095630850864477482019011493562717672619587071321965706166565906570098289480615369161690864003937829716917326794384191030145520954195894501295253382752362620515337565339288192911911500355597056168516806207020757733050083169663404110795887918681868176935794492518898142268744222426595267565460009481755941488720780675630468194362865241699519547649831302716169148671716289176891729038859237599659401755296504962864749253446250163253686821715216022247018676411978616414317726322655983636058137735343919990554534299909834027095836006104060950946194201666600468100033367506321623254275904413286709305171061260486121018684802159698710910551837096935602057059203342862801834559633111407383760115120250909919979531019768786555624125995210302625495967598514696585011433145021394587765363525987729348237108389500772998454359193447749062978431432969604341804648096706953107188379407833768893410965247480059219126303043946255898629046548304412796677937033917528010658302232385792384902495228452972224143318069725580184282217017900592235770879252010212910840962856322927150425050744329253842534618035455548566302071490497068002919225361446612083951698846542346160519675419641212914048409153295664877596452090566968805168897539514711375272042159438617593431000868985217140900844827666054137083343865795522979145631158084911751358781780174606040165608383128625611434125931633016587065368197891936440125423572936309451786994143930978589398809769944616575158185703912654013326345563176421233578313939995166508706991672150675801050257478435613311325945265371211759231504440967058699359912625506788703841334727270001782479878520400969752679038366390777090693146945633324296512285544505390455046162875522168793452619010401049101958383816103318457859251078602412041665301591480571733154563149914919176772042703498352438217035988395145130594945296930432090398182169350823511245480594580831635612328036445689260422971185937632210608302465699134209759675733781445981619008990818214986494602513126441845181393551508513599826386270672931431505163749869906628998732235819301742441063870610193024860425797301010527304471377494436743498917079836390607870974568694232)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [49017520290304242966092702758009139870902829746880322820252729,696978713942792046971073328147257774089274,275167477691614204853775309866681640002,168167139277537778100984269539244156148,3289475547183564214517818306800658728739432930391865059669329397818715,3356914907368260460614573742138169337898075952910017431141326090544533,8609116764865172951459556796577227566078403996,26947383682534989536323180391183261937300396976849886638907894286191306178,2900663432448320967,27831130745806737515302175567759664927836267660216382431005253300729816552,183030129922756215852734598499912142797699223480903544249212939901565309145629769911379455]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 199518146579966401183116891169280162990872415049076124605203094312672206344418207212354699435720036153244970563426836149984143174646790261488337369885915898713721213402055673771878398496578111194819928260343890567157084038734363840508682378511417896250051018604455961269968474444838433396612539646229006097756281473279526582595210773968250261288007246500749118991070995188040322246143002559898476752048275937997709599764503074112848022600269844903833727128774688362208060325549834175416670828992767798762891447137979930275914165980247148065252906699608549062678004017024018862193320850851994985632556580462910277238307878536206401469427618846179761667698356974152652524954928896850603308204461094152914691726641022844384912494933271289005643045479631268010896510903528044543084361168367249529529111868729923609657032374874546990014935931041150431908590251486907772284744534265140992566200719971145723962772315208230130819937477485185789946431389355841869169383070065227587357313533314258679372912722750658229015497127980027580964123154685916808712828805649845964560511380147872340345959373690433563351789046986389922651163359243788622573295950587293882163926597464716954236238482383917907815855969934386708896487829591146073818518420696057192622245417632678031597000947191914945743669375971514279259881873958079224695496334446093126494616077161770194716091779189444545045497868487242641286750497771008441511537435664775512556638071088803183235337987037332730624273209770720292815237542517751411560705982901674737406466061555037037453664052887985439901797829008724115816608590237034578231080870745290907232758233696110309600638936630146922243244633067074612370353556699090654717667489052491847954260803117217103806930103765157131561324947019546990332856399122221214424263978711585510746648443011701940392294139725816609445856736497327048899557779756632095960116452230419453904533182840900987428725335110835616836884487768692751508931636562200704773143554466796332859707606316960488366894317816765813313979069780412325408823898550868966401563630781141708429936316249078102332604364227936159066700537061921987381861102174130215052066516557395291949711380384416564145791631185462171502888794327839652644038697407902652950028424805702212005094806893625271503744763080740286114804366035835742133431822684732140963126531076618894155787907510100128604062624031503379148184318519591910817271479613830977532601721564944630530364772492703157986317488494990275726617789030114792824652546830198604123689838141176995571663772474464355415488124937183896522193741634278204658837202658207838234036654252985372330049082000516042237862843385860177067575251283267394968004557101204363478171448794063796341967967917425906513372084442033631311817967688145)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [37339615071783410509345,1916635796991441788809743079250979902727771,5983500191001124728060142260983708816452135983006156465886,2466273990020326953752115193568,30992789678531565876407676505532129,298635670749404501880973026,268413411711560619584595685,302259202013680962824382182,308312096280054001072416489,220753850550859029701467563077493468626178860556006831029463514048508509431535,2139403405146746744934171715313,36750112053307322607347,295011697808224134318663412,2179001774795568617424694126325,401540879616119969360800788687460465295742145631724055646410254075,308312834257920928134244093,30506001942105612290022095569299198,2466271564641623431907956598527,1897362869031346143554649724826509093768603282851598784006496306959586935917651718,110876403463,92084545289,113022510858,309522645737434884141360907,110338549516,3909566521305736973,3441099793833666318,3909566521306523407,3333000191993849617,4558164037853521682,86177916692,115169994517,111948769046,101211350807,309521021829358088429119256,279293744178296237845063455,111947720480,115708045089,116243080994,3441099793833469732,543216461883173,3387150241382510804090401531688,4169536812676609565509960869674,8252261282886287276508433143917318610799798063,3783299521305050677269577541424,309522645665377284733544241,3367337155239384912206964074290,4053725690921363253,525612734588727,101210302264,3733769825604958437173826889530,3367337155239384912206964074299,2416720115655457686389712922432,2828601454055204673,2079929089491877701312470165316,26043881727981985266321210938632013,3060342529211794655077980972878,393664624469839,372358007887384040822155089,3477168178373076818,3477168178370848595,4630195248981485396,15701102248960151617407992311006613854944765783,115170387800,3981650504697390937,30505942487128933143565311627929435,4120019207563023175592673552220,4053699299419367261,110873257822,2505885644570463920013420668767,295009779797257605868332896,309521760131528172884666209,3367337155239348846021986363234,30505942512520507606339600282036068,4053730104537196393,2525703575124884535462131935082,36601799413621196597100,295009779743183624014014317,309521021829358072054556528,116241770353,4269795122701576051,308309292032646041167406965,393664624666486,516230216621349077870454647,268405146561409287078225784,327668424648570,19797969269950366480689589485348734,249915715753162148540145622156718155650,111409932163,91545708420,295005647150023187557361541,30505982130228542035220498968520584,3783299521305176830838654838665,2535602259293131199588933609354,309522350427347330101258123,658851137057002284516041366928592443418520,116242687897,2466271568036058414288235177883,113020544924,19797543371422103634332423969351597,20528274693979708235415436524562351,15659604967093457588579049094686641,2466273990020038672796010555314,2466271564641497324523736410035,2466271564641064912986123675573,229719520333741153487628214,2178993308330280545306609067960,2228553230422868340097043965894,2535602259293131225977212676039,2466273990020489103136084240328,3733733552221550857218802984905,696978715159736631650144885105955707693002,19797543367796654629274610316388302,696978713374884586528797887798597594523608,295010370147111160102135769,25963356247833783017090301526058970,2505891698350282099383929153499,35569466286038946719709,114094942174,18256347678913287934654244387071969,301054408534926234663266275,86177196004,2466248598445738116050577991654,4630248034129553383,4125695326173931497,3367303305168825683815955048426,15659842680596105442085650321680369,22717170371062338806881139238250482,4017683700299802611,2139420337929748923379275769846,2139420337929586677237475682296,3260977809439729657,309521760131561166825891835,20771693325837365143825060227131391]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 18895686020583127961214015714825899028792432111468114854318735870773252317679856391034223285275849689131568061641936165243577272030842127570777955301085834008659729571726503618406436129849277834325714077797090798206516092639685427178866544388486533031716528681346008551802269691393346523188387293296114517279910063403467451938579589955404145825975447532402179541883539494383285858553992520708902108988062983832751365359004458408242485682970228016150114411586400787581831242704126426098249207808958603382435518219693552843200924686711770158857652973417128193009970030807882419955224597747587764154461750485044152929426531725927376240190686158024437717153880295762023663839979945213759619856030534059295334285258433800405979623713124947195090708477934145907250949541565742444283549247357591157547692467601967803656731420664481538507714074186947696518963553046396332375158879547373622182985016085684971900032616564625818136986514198858094617451071300076367562480962144764635815462622336808702816182614658173147608989553139294171637652974231975352522094342506449310867712998582044284640288965415595759390226488539854932624917823172276762733402317779540724207389490602574420318516147576651620645682543385935911590254019328784635081207945885786891323525782818130921017322559774018779572645329364706894281739473208877031603767197850559164161221037604863986413196152171562364066740534748484693752845312259750792752001120639622458002127570198062449367860144538564371009125587700707289076248835400204505488028826470914018504727123165217822148452384726382675771661185570407604298937023917897340237757888597229808735991857505989277953840930382941504149137738681194134912622363304025418366444785228817617804025255693158864042934014404382278754276830128384248881427779944830077967592679738911656270401265834384113384945990132732388653906349598212059805350637594671215288925554818586520663279685779667772292262846457859972984641116992322977755334946787651569700686688177289621664251190054633052101741966486489660516442246366666994544423816039269428826020803888425248181210261143857322652826570050957613539949886735365342134113027989807054056061017039111860421230668989940437138769485750981837167578245823077918695992994153876841135328018721671045108520380842755683805428571620710302315908057645303239763084143390703816884994866948721602928543829553987810603154704013365948230089279160506760821457579772593759598187859269934417708552619099717115078216729451506602149049604546972849323529798847281912499123095320479459983325755620561114790879688400466885105397073771772115579315691320396980508798187045926546084991468895515143468895996921392922616329452144867427054157254602140196807789568342544146489111652643493382778062233057537626471931566677301237725274394140041279344360705932745001509450192433653482793522843136059482574122252697566378677922477660002831993327328309832435874391191960968974054331646752545526112598311715543652360598987519249644708879819291610500182939472859696875944121464088936145005302507908076264614223202395982919481249174622680586263427904314173770382002610119628819977855245362097300205085515831041336928945457937294584738472067879056818820368297370669529781067066893880365396092272977478683188995713694149988910693855512773136)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2505891698054629703074910251008,2060181287704392399250813888516,25962752021863252519130538968066053,25962752096817538833002884093716486,229723652836803212342011911,2228553230421985696149980948492,111947458573,1350402613336522243860871153350863326160911,2505848169197843091267099699217,4630261234711537682,3405119383649789971,14686049306118177408229581032957973,3050435380791725033106872870934,85080409288097756185361073678207035421,5983440327894149069615537360434613509784279975025764345893,1677039787589145493184710281564888775665710,27747534777405528507108571682220079,4486062470865823792,551988664084530,2505885645898683543118743742515,3405132584231774260,34399838300349620723728113476446264,4630248025539618874,3723869935315049428411557357628,111411505213,19960169131705718057456368527976513,464033369696322,461828554846755164491032644,253902021312825652406757446,464033369761863,261150115777978264850507849,227301668694507496554768458,2466271571725911823529207933004,2505885649293406934004113483856,253902021276796855387793489,2228553227175755047148752349268,2505885651211994240328923129946,2047288275071379202564536148503400390862953,212689218214041012613627259220384557163,168167139327118250309228221686038014060,110337108077,92083497070,115706931311,4630248007016654960,3109856503562993133419739555953,3377240671420984715371491240051,4485992089236023412,1355847133884812643662615743509768295295097,165506411458017094789034281427580102780,30992789678532008598214867998976126,29517763210385475905663,295005647204103766481152128,4630230441943574657,2525669720921750189614031710338,1377625204962054981138424988636404317825163,17850659854619059009275737274329228,3981527350535792781,268414002115584923433707662,94768244879,5709649634588562268607797672161985380414728340,102823143573,168167706273830821572112055185643939995,1328582668331801234330620670521471812937896,508976661703661302822217898,305894244658814945802496172,3733767402735228284338795325614,4228943418449380394298445015216,2047282288190812301547500559860902143994033,2416735832577565314980130695347,23762162853617411598519,85080409535711158126107503119316822200,3723878398533908695342758242489,309522645521213707139393723,2535607095586705494855033202894,169496367481358280808489005669898266907,309521317409670403855231260,3369037809536084253,2179001774795568617424693635358,80426488710082262333846932476880628003,295011108088938316237154597,309518217924320462598318375,208701534226686264848368706165713479979,1393964742047530683512661645053355975387437,3909592909584804142,37340479921228655143217,3733781910583041524623104551219,85080409446555291025315261403993483572,295010370147117773818079541,33208156686498232379705,4053593749522491706,4053593714894317883,1742395269847870307938294691155748502513981,20771693319789194306929554254899521,4486128434318420291,295011108088938300935809353,295011698474836061458311502,291385068013400438760286544,308309292032646041163245905,2535609509748473419240485955923,2535609509748473419229479872853,37635573774458804382039,1393966072005891313583303992896390014183772,37635663831053085714781,20771713134087215055784415351220576,227318677565578017557153854616320649571,302259497341747723753040228,37340551996411657496936,3050424500902124420003460688233,301058541002001273374517610,35274444571820121532779,82955774316,58490900147502390790198005455852808558,170161143768255052534732516515558238578,208698694095027766174269825506937121139,3723869934872273547238477408629,696975387951878086046353748768245974444406,102822357367,114096777592,864220971411836,472846642588029,4269801720039975295,4558164054496520576,20771653705711036570010122649643396,4486062439458417029,2476109802223759482598521219462,20771653708129330787032541903137161,11419337388782780924555013006094598384135022993,22717170354137377332263135310555538,301058983327531287866419604,27747594227541633876106269963266453,3387157494051966750919270115735,302259497341747719458072984,512428528085403,5709682301696516845443603174216382146270603686,2436527157022794370221465086376,163513948826715592325604758328233830829,2535609513438380744113234323889,35274372424054317787570,35274372443847674571187,1377623212498373719080254356883194757392826,30992789678531565876357098969737659,696973397598874832533676277728827463969213,696973397598874832533676277728823168510398,85080409446566175637804836508893456831,4594223630059448769,4269832506096921026,3387146614605051960202878986691,265991427100954327112657349,308311653612226236653709766,19797890041791246993900453969013193,16771489001211487547457920033072803054536632790,2228558057861086761056303720919,19554471415985302552983754734676443,30506972598331164416485735880468959,2079954478262363281442927651296,3723877190198438995841274096097,261155133526670056931207650,2139353838155034741221621410276,3733781919438559667073520118245,2535609513438380717723344644582,3477168185889270247,696981374102783347463882910898697907349995,2179007819424666690570567657964,3050428136091370625695794997741,502932032605588156948687342,85080409288097755299539044776333158895,85080409446555289696609179166680164848,2864621454982064625,696981374021653717518251031100181190552061,2535609509748563508813944891902,105019397459157779954920721022838254079]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 76591040302826516772267042201912879313423832374740687111403897395601732383712051226731516075561792173507642251939471062852833999829693181618764603538334862271262964034476770694509921236427794708223373056826417002440886587783806915989097736529416414312112708198696392950446477732653861342791975859623110002886791404933355612870336539222033174610127886166610964290309538877608503586161864361847404868125539269577221005148111517514004326820734137530039582955731879877035133912199717472853688904696128100631950445738949033990941552168320361268083833418356762312899873281110262164955570158231786938326839883347287249648856232184344916060364525807449009321273098158050634804932714563297767716341900841247593972870208779687194545773971425569699696215733280173889071926089418653406816224390883546893216825846101927789565615747302697053963039223704453469598708899374608986974500112018457319104863437887726680543916034424925699757982960106952547825165712603238682781402881338144038752757837559368496605044566481324656090425721704608045805949023395150138471513405014144955522918325585388102970460886350424231767093291780495123609261534376329910272334860971928783734988491336406800366346446844279362714175728513711399680137272884522999349856251685505893877989969465020008793515167019953313977175389132579337433057446141531714979185918399227863550873705970283805608066927027474757436063320818109608412161609675285310138723293146463897508876038332542120514723821079045275290566865091232625520059830784772190952904836698872022088187094975848658453480651426132090299980299152031079776598346693569775000730456221727485966839956796434167553652551949373123433188251496315587076053439606896231241333416427189845549405301362491705228414843503221801963345992323953362339315301286221045507227485706854484705712753144437242747455209839994564331951683371407184154730627252715685414570854350571324293289039831849478360425571816010757916201810563149485505016172718256923008839941558685811980455377855912673248738040709466571915479074175499394771899023720681801448046510046680918993268984098835730600239075299991995038431952837552324968380863329747715419349153699751901953840054424945486430017926333772786637927728215918010912315528653981939396519302258624600062377759816448266775098979450957073588972578335058066826588675190537043776245146156527005034443328052549593102855957056276366257180887132458848590356291220111823907490070982734131500899597106163811316437355719024896647609510440350465172031258742241806082957884250333187394330506901890070475025213026158772488147163366140763089455931508478758875160582180953639083745569336379022548212351500679570267038713546996255905484508100974476713123854761554351269161033997661696601772875205648549291608416186971277578557351086447024949431785713797730842866081770289965380817916600934428650203982798139518497047499793896510437979107397901182172975090275775090875508257078943903056743074701949530911499012161515001428530196862522386407459108861806842429074576855529796568765738931139590813752467952074001815569887650041986433675773790007244230997990319129968945239870008210710264938212787144554940056232093482684366459927191160509696081973575736219060213308787335913089655291619396309636910076515822728130121446220108567038998112867120788280579944849294314468651640977305138790103656433078454791177910558948790774851947992838110125234885557279726354507922117769712341411313947761721313860972)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1388501613280131897316799960209858813897218,85080734133502651802055275002784918020,379625583609616523757005317,30830530399284500837738250574932486,120903798879048162997316106,10151624649502812646947296510599351873090076685807850236432,170160981320798042707444188407236569623,3733781910583041524623105075736,2535609513438380735317409573420,2416724952245188805322018007754,295012731618618159744035589,2535607095586705459666366147336,5709649635920062280537047598425715604206922506,2535609513881156660471224085262,35274444560822589336336,560817236552465,3603145814046976786,309520579431803472500271892,37635916076618324093723,37635916048028336597790,51227354433116865446427023052419696425382224995263729199360802,3260969004756773667,37635663806857926159141,37635807867068273142566,20771713134083672740419935598291755,1393966071762383533127007692584784856623919,295005055845188785660635959,2228553225847157128276899801912,1897368296564417099015024824455505488009494250436630377981595623661678930247691109,2228553225847193157073919126375,152007589652457156501589657035448080640915859614579,11374605215990840502853080362977501757072780153,421294367250794282669137838688920636006457265076892354083245501341,25962752021863695313028309848730526,2535592584787088904004961872799,20771713135295107641551540827728803,401548312415811247080607820724237533726919933237825077419480066982,1388501613280131897320932661502874139438049,15543241085455704875124500538941556970261207650369957213982682407535195232511283309557,51427535064794223958634990074331132325006990365831586191485945,124969273980609174675450950310613976560750346087423]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 939936178471428361419984074148245063430420688073766638630710941552330499279817520245575797720904655652816987986407828134780386384996262963633827991080154351889499736356573744522701631689483997826554923013862722607666596360708833479261243062808693531652874524814272711258487207821453615314331524711653507726390779318639820225643984744314071881213655811120198384134800090400049384099454274639319083755728854412033199234879866336627650056324698489669817803820512636647972132829760326089735374692217050506924721639297861125999348994086457171891363259607428882972587800150959387964766365200351473742792314632781239230048258691784752920753237169088227509020968360649169682675897457665403945990916174862476071301731503639933180609528723982094309843813247717622095195429098316464431717247653472989189357950897017996802227967022040743326148442177813768289835770887012699965968031183367791906005524740243196439099184156479205649569862216369212042322229645912606309932049972523862875135952254265380645538130175073743171874321658408123531957216379410797598594508765836300279697715857303707238648437846785137684902394628781550478776689753291112594774822291986920765495911312398140427650642697078976623904327374284837610540090878195482626783076509927575578010550568920778462126800904190335066181434771748669077468136215745984398965257008193183896831848833344890839445008038287003828200118216313619813365104953059570129597764553111257793176406153914566906402457891601153686706271191315288862515391410517793694746139376116295183434814838678067757151526822798716238497969955416004410120721627293451594378347345267224964011137460045970253702562707324318677093747581677245977640112628129317088599846496067853570699781613106027550827465509968208111542070899964375023260663267865395994448902224284426438571171414844122722211312131329589446457601671214505897205488144788735102694166778224310954839838543539609056743565002566461704857449168530495951489270974183785894501877975166474323083086497236062383701271384009391697067816685772067741892582543412320141978671915853396534498427333765453119388266438976123954164403002409799599853491007684436556825720773459807108926550513238207482941014270565971606329829449674324029988758551531649385553402943787091418921423814557193772449133495338151067672769564625406435977361154584945431729842198881514700353206324478931264720876675396727465267984283337100837724253655035669885060072705369748843160539166514820624674596420733528842669154966419307218754979357962569603957031072375095889788824408191077226636562728312862020113611760076863244863611083451946046982897853941692086090134197461286660351303343265301584544552289289587437588131950784244727108395133295835147773276607143760169026540056964906033493616151816802023022410276013705903977685472770928272060071733070115541064658784435560795053897001872904704453722481207180209768049994781675175476180845740381444237533893500603389)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [28272990831202523395654980737182727291532042950184568918630180732557995074,20771713103860527412232169717476423,20771713129248412454085742837115977,2525686645587860659281306332236,2525686645587860679074663115853,3773395991840173693419877051470,308311358410295443220343888,170161873994446093104884662605880503381,35569538438201992588375,37635880019229707381874,1897368297337668824164875452443807270602311429713632080971265185648093417479220492,3333000207026236686,2535609513290770745133011086607,295011697790203145453448466,3763492480381300689676313406820,4100212171066924124448875195749,20771713134085296324112199046671763,51427535064794223958634990074331132325006990365770011661282708,231612340889211071657426305502128416024570766313994498026961717200219353001463,4594197233455869432,4053593748449144313,20771713134087657903736380098129403,90623985579540256363608587953769628776434680606207]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 3752576304587669106330947707499489724168156134383805796041447496368890035130091550324898433441225644244306547716410913733878688468336409736358478231226761205494462834777118188211819065939549598503831460238845899235407005025075206202190153764697110155740657563522713456061364831551770937348651823123793707346383616219982910753090682651213876972315641271773873905602064237955723495296360571364112804911952754065872054970532424695747271233258808485922681041335550686952456045242131259426256131710113826846517630018210131559054175226723709912180275954556480906960944022583723433724975352836127290662746600187634939230566510057373064966982629655502552289141371566695231584853039814094855378431629629527304041102443140641450317373639427509583169950773373575270272488857370914927607778017280597911647419289176482872185339577806723985076509808765385457216614787266490599322866890841157319488610041194599295116849191915048866793117195088559695322540432122241640183456150510193505716006621851955954275779712582975739893337026357649827367277620158652451563786869928530475567447743631864573413109969447909224693468846665447031623857551629745057546754135453727161658038305168160554409648594326915385862910626804374462938789687607821686168276492305848981358737788355783505708456971327020435786935381385941093589179236371665840187514919327018157008006653742377869972557413105213444277143768832854634715514005890416480246924836658576509469306802791006057310946030358322269905009252109467459281640306948419452987083642887441936063056854145994427897129438675939671078597931256765088827470589015740725908187479592520752767972138115771484966581183622976328387457646498355588776259465057109157841124874096915764714248872751577789766732605213757411207922199682301119765079179783556008409565583328402290587676075036443349357141340213251113043865300159267695003152494020592451295815899477900622772590210614222022488137008304757931051239177467747863140908303043853756774721426677821879157564031252306784109122254373435176192090505223964207939940402974917194283502663578557203607591359320264150076093528296167457512425404027072477735591754978804427116790328098279256259648022675743538961438587946027737106954021048348959259353420517208816906936037588736514922375614537064162058153208556308698525231319237185472840924504688246585523776206634493391162910022705278111122811243420203960650896481250870848855194702182375765300356250735579406578234884451502836545808103076118591744647951620524880886302607945705648787539940962716723184516763467968513112780508853593915005006651283178362443337292113059336961844008071828971885781942674506457260516561588676341480637571648048862214073207958083009209060144653629893357243508637230711438040851291618224539471766218797768581877700680682538708196564261912358989047879684519039474973411968)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309522645683371894986714721,3763624253738522689202814824049,162181069709958823165982806009686142620,19797810766472360037661335134023333,1524614555018073502150802130059445236608679,10299028608455465273122836698618619646478303205906263486136,28272990831202523395654947487797454227951735379893021198483843220158689176,295010370147117771401080735,2535609512847940792173610348450,28272990831202523395654947487797427004695090379327321677353730304582496166,169496610899996178076800921219934105514,28272990831202523395654969410545037977034426871627115367436778399080787885,231612340889211071657205611210254845396253959325718773204786360807732140978141,716788318031666093068224802077469201250671465977194801984434404127631302987490495928453517497121059778541,38483200971106810258085207342184841950259859518817235941153451674656216322447489714726608045596093592072465035263]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 234604228388286685044005855880128817962781457137760861110654060168858448811417799929284123038224269494423214758308534868187484451011742441138757117468416434074545623136386726865116613202091257802399438107817062118641706433165271569645707612907294877619777966458158829886298023290246944309432969891726373515572917443937119044086044560679307361156606759774150926286847720779361599710866602318417462808331311915394182569337554601965149722216099041891789883318634632548581762064139213930314278200759992698311630771114297619559464417519574702156243409954116550578233898310598753361173934781571873667932484304185611620510245215007585649995302840182253059342878225778978423902167522088862543501992081896998545023817883269856800036031633828710750592184170286418725262175323099923104622621555013675298983871052657758133900137546760624246556294090407118991422520106650157998165731795810821556596951669209860475625433937142035342073314744540185111982008385455164405599510273291840868246618563529069047539026744839213553716353203705910080508495840179160870770905198247502966856711671823000535749657011818287975210072546098185305585672811485869420058650793747091877508434876340864993995584142862686576506377106396859932756498785021326200816528253376066269195509364432300639642427290311215043351725704189602845006007556447745104558675279943882672547704103899405591250494817353369617118776599204628091849349665080970872016224774570494230391375187487735355979049423265665843283906324584099680634956165367231444340722480807362652655193518427347409179799850754605668197912553444910161583924292879129085525585050297694964810300155063429889277289201851594803642878316093172438097555383903881680702049000944259600683039580877049466287086876738042315517110843402273396654751090248917704701474300258352673735163042555470016761961875327216875681194133963570197766481017789045587927436643342833436616021913237629472284960607806994370314409596151111907263656510092647483303245907130653854101808592846341519848170724520429729148975261920376055555631334925152243640529274399422004914228011370967265887040226121642942692484515659192593379388795745232611790574093856219513829326913687844840597721046277893347579998717278738530216624763002911500056352684284043167110988285837981210479052203138128139798837745964199730933652777290216369104416856207013337661800979236325139681515095320993256883326602566606543051962409909359484929691101610003269241577437261569877894595838188161679679056346867438742931249003260747940133526694066291649498740352152452754221076878125205265320240003696430635855479811311738312696828030034690674739742641792642380050709730385913240739248182402067880126040702412820406431767336054258348744670533337936189140272676055605735318413153322987267052872443504161367000762478891007674305189674644024260694445)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [170161873717110042143558576968635265135,3451292826074526781696160582006521851159068649820229696935996155900020,37635699906023689302134,186099059679777741896910311201289580663,28883300214535773545686455465160824,29858074159640933743553715330625661,25962752079892577412450061631664254,2535602258997929222614131978368,46382768811424355523375555630470929047952501057785633139413434964053307538,162184071833438651701615330563965366425,28162414578682216722923141176904716030376613295921336396155460855261180130,49017127980445708871845057559142189705404496182970229549314275,5983536130425501222817681181747474720637336467571139031268,170825595318688083825761183481524433132,5983536130425501222817681181747474720637336467571139031277,1225164082748734938918253952888675781980412,401548312415724454345087260062239223844749944267595992132453708042,295012141214655439283826955,295012731618552189046370574,16949894967452760922329291900006122343737733396,252568654493521373645191966818897375513,26713858069393739002140,8730052476625453149865864403869385566340965877798709244196,1889947650645424732064385058526187679552958719840178479700885055592298128634687894,76337894800025359273888873720061593059943321926679964513087903,151275634147060644988587303935792708825618549748136,2179001774795802811204803113387,4206707208695697110617489069504326193396687821502054406470340399849439082813287721105379995409421871606675382804437676543]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 56249280488871969681429900467390303282692360110189750853326466002577007166530791466796392774031880681017897134935121174816194857750395103858960669776260211714932268210979106285477838107389694527925027327399330973400416813266070314963273220410962948520538717719219106150129956539396111870289645609462925685088703686413004788956576395226892045342704391195884491786893249348294561328942157972718884495578337296723124922447007663773077202417773393297201948258266834240537369385766311725550554861485294763176689382159296043579188529700173082068388512970309358245000827205683623268141391760013727563672074179529523703825049336682100027988637506017450687869479754039956019312139679219894736389540342417850758254263927641382827645227210501771429999438544387668488287153717396444959158277022615453889001797780385641099748686656140928678840983885893209346068649465198656202241725410773597593542806990523934868440369455551292617660979066310337556405032077866290949955239895699510202956079083735719442509143766232822271572850830541955621635118934331996428942943403494607085163881867848459095253316124215284307470068261092294900665340905953976729515599638992399073833145024912719606766404737329666686963217740210488379003634809620026418199761255346133759619234876134103558085316770811045783812694087213942119717823190444302317942532915923666819484141004202002282826280028956388380436957140826965471754988610272263169851755709663721825631688251780507546925185668716337754112160038062238185729229618159856213153873420691982138582197492796935514027618292993082289539268158227376796121361769665426197526465219837448616321248400452991854094047354276092337116454069153986347968873796582896605146274089359994745809769145240455975557208912052072046645871310840995384837466012002745973378556780578875718325959200387618492580126333075856473284925491913036265025642533137522727335862112991670825802090542961703005961715316793432135769674991484379795189156289192852683581700789296685531366103398171742613569823720700978457099996983958465984137795026805684491424492725321105944545277016516308738096424085051197390980502953373398974367133699181264530223087264711814737563990097756717470991456617725018505277856898007434463727106135611508825725982907590566951884385368904992892730313845098562750850093585261832905629895448813562202971560395175538118812894091214412729209203712966668992394943751081786016357391725910966949787370234962169591868585859347773961408859323430734104070456242982319293068048731771360631000978293642205446488108859034836400812138453504990556846393768793065949500664832970114106687606692469751660956355650895559070358775280018108670445448333022756301734074677213753567479252172323390373519045710716257045297567408655464833347712624980587079088190824991886893615455200758017921698082976572330115079163067147002608884649)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [308309292032646025866490387,3621195402294604308,327668424520214,2684411477176922648,261151591571659518334743065,265991279761195515935076894,17850105204286952136353837123187233,29856974738309073029393002677154347,2416724943979461872136324264688,28162414600075583994149840874533959203454171523628169111063616341416227775,769331549771783130381821641962930077073849747726021572,28162414600074177702609909318239086528288237501251315448170092073417061358,5983536130425501222817681181747474720637336467571139032047,36602664210315654476785,281711595204945775912858612,265991279526981916695606261,945276187891836555240281662808745756328416837642834960481193948854575487633364115465825407911231058359295]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1509476245371181512677661823870369404529922990039234521361087103342756479355138749607476326585132256583552259205939155862152512247432716040075547147163730161828350703207712485597061996173302333209541114932598718631453400565102438609607875582949698374042984346644572349879686649888566824867091872449317654892259657793552308776437639972203862566257675156035671806159283765304963359840060163530053913192785686775850034464980239140719392152012871282612104428773544215537307183839105247692121100878760053333897489845190824115109024713766790383392311970698411768250415390022499338553547361483033670214127677825473061842887210565205670211440558011823472438121441916598148795899254255868174961048567067906607787935005334969372182569715025249498196949469049317580426252084506889910539414931358914632189375456672339852653188556582395280683521897358444715651542163476006658798038460357662707117241300946474623346479708900180027522342160187769760541906281290610593590736677739126432715546407910735079292474825830018264640557060684946784604976857611154890993447858673426334147360512898955728792009028511478326014951386605349096094104995735162886252849510863595406142386891486469305622570143476276187811275346618153594098593658070431367925440851694856901824847250660535583777737680170911740782937629322325448598411719423592516535037039990714745642719688343411894969373010564798452022356030321734098751279763883334758814611238307778015194185206635148529159865812011751354898670977857891858640035437970548934373986530279949917511537393402007382169952327374540693010189766695289970981471428413885847832638273098086460163960460499101134804755672990376846905114243938994182520097371635037750680287767547129958204127657580447151248161874700699040187375105132965696094186215273578451008031153307305918249906289939310874003761707168289066478943853573970738939362065411050703147141955742268329801459943843422982863275795115317853109524671942757902349997882629254906239478089334935447978681248365358031905572627605331471623560739921690041106728872664737913647153321308031179156909209452425880580063303321695610715073729013679296337215182408365629421350530161402617627414676602464966234669309666972351825051797098459302388131128394480890439966637416139958597880268717513865501072418341553165832460336280661562514823142251916569859664611902182740882813551088807288933425923370949756417799479443407923209281505512189988765601911385210830608538593897972648651781761652492900565427666356955612500298564709422979429908453014297764782301275190156221369893703539917334024635655412462850768733837153864016005057313525005844860549468509446585916489388629548706899706223244713687900800417771615199385139591720174395914567480917755432651527681309648968931719951908139432186696408011037271254552214302488062278038925061162101185114830328575432061)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3050424501049752422387882276000,299847991454552811915326625,265987294813891301225673890,162181069650508682632818692891719677264,3437794750985617395338120663145532335710823315622785195979852889601441,2495989386665733905715970323888,4120019202840044132796371842481,1889947649872361741357176195694260537346323475306989139230937715601532171682199037,29857410496828498296445134916597247]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 772522320184781767501052941736653126113659723818366050631896630072638219850990403628453304038744218456663734603835734456575105416246739614877062219928176747818166387617965850148396309196931311099944701110121018668939349679497512900216468949296349064387409762730645276171342804028204404971341252106952083091561510192442469929028565625065671987028599330511100892241932940752079106342716861142607734693361364389737022986272498384392737282566260827658897280708010623208803176415161673100280487792433834394851204090567855994493486948181536071645810753524684183071739130312587748139187796036997569701474704408453957028749899416539878731316381146459778167345955567062037160090039643012948613818251208615837015943392898138703692897434540378486106450893654334022191566396507587971019353581038155357228035183299621144907058286986539949993751864512163962304431443542759863771191841804596858282823472456415963689614704216522222179172954153426932829315387453238572287927965624998392130812011680509754534979789007249178825491925876132953628181152770161097631961468832171911450018888618993080569876329203367567793680179424549850346905530478008099800483809323711509089653555449512391313225865795905161951541746771099690684271599972087443781139210910057531359637025820278540713967870223807642845673272207392770133877785346087977857787789513097945176324792089618283458126477165160992130469425628678988926909785178889497094358248238565750691566987112358081100908517683003308881105044206264575539849922177604668362789128158827926237247228417069823881305636243710331560417591407589913435393579634657158519502858538891169943340856074322923438742775472710564933839087553842941257171693971625759793674333224833280199917530258263857325638193645872052734880385294644713237574830130466737428095737094360659053484991972594614740261232259071461041395432623678555267380506838606494707957405811346462580598998348324694097111570561125498618512969774622872160078183355013244716615599286611202472751087887929469502079274839846994848543986436106946618663161316652647861727467003163610712843285722682160287013715920063936610303766623885182489591787139285596715127334267942130332482928312536286115155621801421095939091937056574341463703616068047390964229656961828818242456900244609573303027755681233391595293967459332445428591310709693400508047742553502581281402105054997106531738756132433195369325681942718510036799093384493602699384640197543657832864182869610290334454582255200609915458912614399696834358834430990100162464458474958055413693996343960994391786510887032829373706069044977183267546533599171448622122551279815446691658807472391750875328981249355044767629541704497865511769252048903714542057971063406182716745226613772050881435360770193263884850125087546028061927932540)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [16771837385879624552580345399251773600163477043,332092512810554,272040188702045547884984008,419652679244887978782650868009124933514163735036419354734044001993,3723878398533872701730917693130,1889947651639276215880077123979257471180675983304414313213651076145889439073318615,35569466310229545760472,249912469606897051128644633362182190809,249912469606897051128410437382244677339,9679220397536312097135555139133674070920836828,464029343233757,464016995137246,36011575443127452579553,295006827147071980487456483,3909313615108519654,3909335605877946089,3909313611885721324,295010368921859365391841007,3909388382436472562,3909388382434506485,3909388385120892664,481642735679225,3909335605878339324,4017487970317317886,4017421996933461761,2720464469087762180,543190959208198,3909313615106946824,3909335605876373259,4017688096197523212,3549129003306858254,30108635455094245340944,3693384928871462674,327677014587156,730378505271759191916817589802563730555312929415247639,464029343168280,309521022117658833593448217,4197618765568030492,2416732202847744535641564788511,4197618765567112994,3332927621004277539,3333035391398328101,3909388381899208486,3909388382436079400,3909388378676410154,295010369786755020191577899,295010370038993982719670060,261158675986180504375539501,309521317409705596817258286,3549056431244457777,4269685152475920180,4269863279803905846,4269929250501572408,4269685155698980667,2416724942208124122881864775487,4197601170159843138,19797929617176841428231210399315781,4197618762345887560,253900693057180352771143497,3404994012745971532,551988125054798,309521021829217316309448529,309521021829358071515526994,393660598138707,2792522055609628501,3404848873453008727,3404862071351162714,3404848875600492381,3404994012746757983,26861179837974454253410,26861179837989486638950,26861179837989486835561,340889142703978,393665700837227,464034445014892,3296967015183103854,2720464469087958896,2720363298985621363,297428516934245598341314420,3188794843964258166,3404994014356584313,4629973125887440764,3404994014357370751,4629964329794418562,4629973128034924420,227298716170479831587108744,2900529283439933323,2900529283439540110,2900529283439998865,4630107279459366802,2900458905568950165,2900458905031948184,3332927624225503130,3332804475701966747,3404862067592542109,3188689285478365087,2436561009454662877050690353057,3404862069740025764,3333066162691520422,2416674169685748197033971169193,3333066177724299179,3333066162690602925,3332927624226420656,26946952265777174262886224016192798203204850786840488757811855650556360630,218006454210583464796771263815317600184,58831150421516392849404491211227872386394138392506,3441027209422124987,4629977526081435582,3404862071350638529,3404994014357567428,3404862071351424967,2900529274313127882,2900384138241259469,2900529274312996816,2900659049165961169,4017487970315483092,2792522048093435863,3441091004450420696,4017551756753844185,2720464454055376860,3296967015181268958,2792359320372525025,3441027207811512290,3440890868369668069,4629977527156750312,4629977527157012458,4629977526083008493,4629977526082484208,4629977527155177459,4629977527156226038,4629977523933951992,4629977523935000570,4017487967631128572,543192569821181,543192570935294,552005038716927]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 342968781763899977848748304644871489215612246873394310016437666116794539117449999408707063869798573125998295230619601915341702345525387443925233354656413667047170163635080222446100822183814025138693444931464570533880811058077809287166744325552174442852944836649864174216269561454519511559333944128479000877198271401085872319251484694032722128336203414157567099214053658513448901345967829787767274182561895393961594040907839191044736083990750241117342817040747069255679626993640456618965666177424634541265328659155636293414334712607145637277067297178047078181632979214540451073033453293886890762692970791246823646095751152866746809487442759577501081921681826097295021685267855357992300884360336446038757862077801512571563198363081235687058027615956705393007962945914902615597315442729522067474140721589276745534760995785187510630120799116395788452085686263888390349596912424411675051950949332718946925688317902736507812955236904337348609522057476486835309478744267999039607383957851111395111281843244973028951991552627847271335962086347329527628022084489317243069890807285474764991126768981363703472048827097647710184232101302077924640910878845093277706167573475391434667969953294280896783613660403496416429601980957965189806699675909721946682687665981673985780934510438497070220342038672109639512880649034223762456515045490336912882991071449688407977060396101900378510777012665634001237518241120493014734569532435012157762814881856925534186822849318868465732252056319686856950384806046331405193376442149861522692976411256317765641376351656271522936298593669699165226819843113059021690825902166886806829168393636649242956183424695105612423051060314464092713842756794985571086022836148351124422248902938210459669097138300542508577729055234166738430690949010534168833920565742729250054974141299137969289960593608878974947194439400906660302411950794518767348213022435021289176835105877645495595213623328814057055343674581765298037481930416867748177611404727941390021195264109906255771602077005625077138092357261504639981140471276946369835605188732794245817889367586044408443064834310884041769286075645171770358819938775865754187678407569962436306234172727471770824543918165092697603495358746155968025292957411652042785782304089430356411668197863995908079128549514180070112546722559683329168407263186518726972075542350839701123499538654121172161433834272869276634720162654860057652752224103369732660687396080670007724358360178877128241043408011170217232420220090666071809681009218019688747634517563647342777974045177717075429394043204469333524116245829852203326910077077740414166680091763999644832274016165427908610105944779757131119697651540154510156482821573225783678849511198782517845662525528692019472349078206684721394667543041854495135184790778921556402917424554531928287076949161746594734111749471156107138841902068133903728225746043985484672871894237513093765902356085076865249179750643925547553575706524380271081203429824595882604454198101646566643849319550141436546278297433298416701954915262519842236775855604178465244677785155377642956042508959361501005141364380006682427219326555678508902292139492128656971628280821913787888326681708350841592399215602172924069558639656980809522388156943617688798879104211707451002592975882098186179606829572424945620633600274013493396092)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [551988661925888,543220756854785,3441027209423042564,222465965343991384744146949,261155133346521670568654854,261155133526670053709985799,295005647204031185825708040,295005647204097173703243785,295005647204066383082698762,295005056800169633320155147,309521022045592442388625420,309521317409705588227323917,229723652944902799149250574,20771604159083880686265386021042193,309517479982482315373721618,309521907705524752689805331,309521907705524744099870740,309517775202462693835421717,309517775202445088764475414,309517775130387494726547479,37783219778036588034072,309521317301597208548685849,309521907741557939702282266,20771663611648759644268030440978460,309521907741557948292216861,152738340422134574384338631923097239920279353964574,309513052187373504032684063,309513052259448690256656416,309513052259448694551623713,309513052259431098070612002,309512757039468324679858211,3404994008987875366,3405062204747036711,3981597729209858088,3404994011135359018,27893711073366799956012,4630116075552389165,25963356212774343754119191192188974,3405128185109559343,228505427822304283288057908,3405128180814592053,3404835679313475640,3405075402644666425,27893656907024627021883,265987294922175630145370172,265991427100947726281357373,212794558642941571084335166,265991427100947728428841023,251482546378114711788468288,268409573888082164520532033,268409573888073368427509826,262354761052225871796811847,295012731618552189046372424,19797929663126354065530604550764618,30108635455098540701772,30108635455098540308558,552017923553359,552013628586064,552013628651601,4522135253719857234,552017923618899,552017921390676,4522104459341281365,4522139643713370198,285334240503034159461447767,4269929250501965912,4269929247278512218,4269929250499737692,4269929247280347230,516831403194463,4305958048057800801,4233759698275678306,295012584026615990945003619,4269658764196853862,4630221644776749159,4269863279804299369,4269685155697145963,4269845698623715436,4269863276582680686,4269863279802071152,4269863276580845682,4269911669321382003,286545526587043738820196471,286549955228785302863788154,4630252435397294203,4269788517574785148,4269775323435251837,286549955228785302861953152,286549955228758911361661059,4269801711714318468,4305962459794520197,2540322667446679686,3188794843963340936,2179001769039697793960267757707,2468265085219911821,3765255598414248080,3765220414042159250,1584734938414475596268090964117,2900529273775863959,3765255604856699034,2139341748600321390945778546846,3693261764239571104,2900384138240997539,2900458905031686310,24794892297952102758568,24794892297939217594538,24794892297952102496428,24795396701117885102254,24795396701105000200368,24795396632935279278259,223678138114639618760292534,223678138114762767283828921,223678138114762767284746428,281713661005989281802795199,280502669871779273676961984,309520136601859309996357825,251482546053851139497539778,251482546378114710714726595,280502669871783671723473092,2540322671742040261,3693261792425687238,3693261768534931656,3981522957050460361,3981536151189993674,2540126954376935629,30107626648766975097039,2900659046481541328,223678138114762764062603475,26861179736819384498390,27303361114260523235546,280502669691635288582142171,280501489100014571170838748,297427631382417280946878685,297428516934219210062248158,297428516826132819005356255,481642737187040,3981663689977641186,3981663682459220196,3981663679237994726,3981663689975412968,3945494130235160810,3945494157615577324,3945494137751353582,4017692487531313392,4017692479480084722,4017692487533476084,4017692479478249718,4017692487533148408,4017692476793895162,268409573888082166668015867,302259497161586142177212668,285334240503047360043432189,285332469507516692287600894,227304030166014491901704447,4143749286165002497,4143764709392562434,4215875087505733891,34386910944130993797383,4143764709393021192,214005550966207418919860491,214005550966101865803593998,33945342142012089973008,3134881389465745682,230931693140413786476230933,230931693140550125918075160,230931693140550127529605403,3711348761387055388,288967807336567059718846749,4215751927169661214,3711403721937434912,269622632606906276981487907,269622632606972250363509030,269622632606972247679154473,309520136673969689182353706,309520136673916904034285867,302267762383909433500449068,3134819809297479982,3711348761386596655,2576369085911152944,4017551754606360881,3441091002302937394,3441082206209915187,25476885430105614927380589228996917,2416686261009979831313793169719,3188924607005866296,23761586234516103379257,19797870205722967851824703669188923,262351219097215336421570880,3981454772028717378,3981632903649835332,4629973128036497735,3981454775249942856,3981454775251777867,262354761052225875019610448,32174922995128408389971,262354761052221473750301016,262354760872077488655481181,2047282951019700642847627723934077074192734,327677015374176,327677014456674,327661982071140,393665163966821,340888605833574,464033908144487,3981393199377561961,3981632892912417131,3981659301863242092,4630186457182517613,3981632896133642607,4017696910007613808,3909584125302159729,3909309213839210868,32025871844267962448245,3909584115639269750,4197832093639915895,3909335605341075834,3909557720916965755,3909388385120827774,3909388385120434561,3909388381897636228,464035518757253,1916614522122119698832919668150556993534343,3981659314748144008,4629946733313407371,4629973121592473997,4629977519638985104,4629964329795467667,4629964325499451798,4629973125888489881,4629973128035973530,3909335605339503004,3909335602118277534,3909388385118861729,3765255604858534308,3765464512067811750,3765460114021300648,4017688098882206121,3765460118317054379,3765460114019465645,32173914188804359436720,26861684241140236859827,4197792511221316020,4197726519855430070,4197862859297274296,4269924863460915641,4197862857149397435,4197862859296881085,4197726517707553215,4197726519855036865,4197726514485410243,4197832090420263364,4197832096861141445,4197832094176786886,4197814485347744199,4197862857148479945,4197862859295963595,4630212839019919820,4269924875272468941,4305962474826906062,4197788104585787855,4305953663701498320,4450068853925099985,543207871756754,543207871953363,4450033669553011156,4630243625345497557,310712384565024142766684634,393666774579675,310712679785004512639498720,310712679712929322119510501,310712679785004508343482858,310712679784986916157438447,269622631183768794732411379,28188912916191249414649,3909531332636326394,4630177654647831035,3909531339078777340,30506576349909879755054851281402366,3333017807532866047]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 6128324504682975693518075246007681379869820090119335653653534015357669546905396998258009751287310185208923096937634563923113443177453822937411713338063328046574458239356816566064895008037753225919269076766830688717735816228135102133779368428751673753297476477904762110176650772038353669231240625066239047727989431408879976684395251942614637805700244304308411702186695832934841938778810965105398998433266093989312505834025487084515191029518638403137238744990167365011585160525309383125756936286129139523363523494400388862117615961530613952175015245414559973439446706972084708416288425532423788807340060129308144432495996751023731607801731309690235732121678544639526958114312282646341755858808569606926277292618774428142791571419109534853067710716559881353764244622933210798211096595582589708162791119551393700969836680783099172677914686526136068237685013773838209308257144547889228728040993886797849669372342606987695251730603440265691891946299905496405645132664769956229390147382446991864195644102989792128950823510475856243997939389512556816876600118302030234008670628682090696217385447430514672907340444239080710751335263833817260212312717565535916650519216849909398019627056589238136474749127910950920589182961313925512397232882366304068400597291548158186802327936825971878922364038503656191918314044475256883889378532709777497704507665029019992638452409024144545652979349386723648331519282008847866365021521861386920884325872136167691454055034096768542461709002564955509701859441913662508124059728209444534723334176416943400013155582591218316570032130839848239223711147481958638544074368411080577021310942041305876986835711529471103562672341507873088480237207850338758016540754652537073529385762825151292214998278475660432025345333175651621252987615404842969815722312031945778338977487155116396581257938916480126728799132024091885712950369336004107622670237007135609607892400806627840543088553282954057713505783259152632242608211728557344838533368820860490620859397020617063716157054755449106266944740141167732777747782214800041647185465777016624267189242883484796224597398759133865474051682413337480399196282979173080883309580809498489625877762817572690273329001480304231312473306893248180762697469939070697733014647708839174731166798443454415099203494637851788364452347717736656169011132137635213427583127465611063209527546328159405080500458915777807417233702671386421339328042159896271733627358723765172992129918178708762215641933640288455752182434960749711470563895495430506314941319857548993152214839182689081161395608144774320672158024014302305167688918461911344173453987480913201645234873661530716985876518006278074531999227821369267293951551938354049585143220586242273967337384195473574775039242767405448943415692717089085810135899617559797419778880457265309263473313989030859052592297411187343473253854422332370193405713348593370169020581536361468840765389324374911307931111498650006995700074981563696444846587972604348157557258822957094354479859856430697971889425286830188753133695075576051378684407186297253963589311670571150234555313635492745325503958522870968320688279927942049073121087100321428469704542177504418393106630134390139168196264465551850680588616920945600495528974744260253637698222430890615290292119178751056251227372062981653113168004994165713014383030309932534487502548273098588758866570022130760231179456929430492836965907680427114360552756004979847260482527232127609522556449854467023803203740588161355488577776252948304203664357432872753354156761278849198188820226818155751689991513992638947874423881714521420257640357861397782187448483414564814606593354810819744933689864714538478214158971135224887437844291311203094790928721428278902858133191219113284773788235936549591508116212075973929924331903845599184818557259970082908353807186142648476597975288073668595800922883130568157250924927502112576129425882019688889068515968921176930780669)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3441165780369029632,3333035391397411330,3333066177723906564,3333035376365025798,3333035391398722056,3333035376365943306,3405128181887941131,3909531336394422796,4630120480041351693,265991427100934532141824526,265991426992848141084932623,285334240503047353600981520,285334240394947768404556305,2476107382894164710101504375317,3405110588628548118,2900529273776126487,3333052994590620184,2900379739120744987,2900529272702122526,2900384137167256097,2900458903957944868,194651372802360575288457769,3441156977833556522,4017564951967119915,3441104198589954604,3909478559836289581,3044734649991182894,3296967015181072944,3296966987800656434,2468265085220174387,2468130931916421686,3333066177722989112,3909456565845637689,3693384924576102971,3693384928871070269,393660597942846,402469310052927,402469307431488,402469307628097,309520136673969680592419394,287759176700890805498821187,309519841453954130643532356,4089701713528896069,508035310172742,3765460118314433096,302267467199971058545211977,309521022117658833593449034,3188911412866333259,2972668238117616204,3080825021809441357,3044796200899721806,2972668251002780240,3044796222643255889,3044796222644828754,3044796213784885844,2972595670350182998,4215745300034665048,2337513710559445538330243381850,4215751927169202779,288967807336567059718388316,252695900208876776013216351,252695900208876782455667298,252695900208841591641127525,3044734633616620135,3188920201175382633,3044734620731456107,3188920201174727277,3188920188288907887,3188920188289825393,3765464516362779251,3765464516363565685,3765464512065976951,3765319387536964216,3765398552374164089,4197814496086473338,4305900887143365243,3765464516360944253,4269872090124401278,4017688111767108223,4305962468384455296,3765398553447905921,4017666091199183491,4017666091201018501,4017688109082425990,4017630921591044743,4017666099254082185,4017666099254409867,4017666088514828941,4017666099252247183,4017630924275399312,4017630922664786577,4522139652303305362,4450082058265377427,3188858635233540756,3188933395314915990,3188933395314260632,3441156982128523929,3188933382428441243,3188933382429358749,3441165778221546142,3441152570391607968,3441152570391804578,3441152553748609700,3441152570390690470,3441152553747692200,3441152552137079466,3729418120178449068,4161781306925726381,35274102256442300447406,3441134978205760176,3441134978204646066,3441134961561647796,4305931677227498165,4450082049675442870,3441126189897169591,3441134961562565305,3441134959951035067,4305949251964779197,4305949273708509886,4305958076243983039,4305958076243524288,4305958061211138753,4305826106662468290,3729365358919301827,4305896475406645957,2416720115655295488616225979078,12982267467400806311717228552010440,2079920626715704056644019043018,2436561007091750084027724610254,33945288105411482237648,2436561007092903031927052712658,19797394778718851619559298759965396,288960574339203587943447256,261158970269240612908382939,15701085911414311531430480362024371016589916892,309521021829217317921045215,295005646843743224226003681,279293744088092273029692131,34388009956585591945957,19797097653767791632988659221412583,20284826289905448847676945359846121,2416681425306701353005884521196,2416686256582472994663268236016,2416686261009979802729712335603,253896560878381844193491702,253896560878381844193557241,295012731402221048802196220,2416720110342200856425818766080,309521022027578026697702146,2436561009454662734114180315909,19960169120815644304629995424496393,2416637897188288872130819275533,2416674167324060552440883067665,2416681425306701353009106533140,2139341748600753815682359769880,2416720111817868307143875115804,261148049256180663871879968,1584749446704686358186202905380,143569605772624238988365413941470870312,23761730499256014093097,166828499292906827820227497280958905130,261150115507762287208282923,1328605927793189341508736762010716063972146,2139339328387931393361793923895,24352170440183073258297,212689055726960237283932125161918970683,2060181287704068120257170520893,1676988604602991792820275881153107396803392,2416720115655295504017710267203,1328608592659095868902732495505557891365702,2139414284445511014554293713738,2416724939404651450613618490188,295005647204031194415643470,2416720106505422160305064262482,14929438187508089520926071361911637,2179035627817570763241108290392,2535596211121753634608466639707,1393962747637560196879402538445858148465502,49016907031671321258895901263201036439731202341267700560575329,1214212565989171554521522730409712675339107,295010370147111142921223013,11419310150239202230341628751456386148339694445,1393958758574121378102185306403631326182256,28041321078955369511796,287757109908769475543448439,2535598631334360073257549314937,2535603468218824695829374122874,20771663611648611601989458031819644,49016220647260696834851085307703328136697549914641552958962562,20771623995127216659456479262948232,288967954964510066754927497,2367204931050850553443844569994,35273904049691459271563,295010370146974803480034189,30506893262559936956522621147298703,32910720952708175346576,2139382852079269301783479729044,162181312524403388096120390263277304728,2476109802223452991498623007643,309517774391616823043767198,2079954477524385385892320918433,2535603468218752640433017273250,34536322565486465268644,34536232504485276040102,11419342826653051267887532238575831983011675055,2436561009454662738513300831154,34977260795473318558644,1290433157317732867077861960576318361451446,34977260769088261110712,2178967919116730649118830902204,1214212565989171578701220344943517966744510,1524572014448781887893434898007230931221439,4522067079435598784,34684058707055683255236,2535552680641041085551484877768,2535552680641041085551486450636,309520136169463166354865101,2139382852079341359376980786128,9946829340583293572720397065723255990334045138,227316080436573298571631918611824425940,265991427100947724402310101,208701371739604289151116393565360372695,12008147239274920401097422868593633,2535567196014765604528758209509,2178953410826303723212551109609,401535253812540905876205079065026667397222835295120195484175711213,4449939106989620206,298632867258570470497598449,16771488997880953274722662273822327665559747571,20771623995146403237001125813042166,20771663582629964478425108410547192,309521021757291681923480569,2535603467923100116571523136508,2535603467923172352289665989630,37635916076615635844095]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 665489992551245052819148296923156559147217756297831689123411275312214014055436270316097296058997992790752312755085910345428387847355253017330718169317505481325983241475550978785879350817291685885488743596768723911242605808939890521468962750186953334917777689898290307505351137972568492060820377734272876239354663971002925793456958875883547456863480563905035933310689994749479919076934373354195714778244310348803438894777576944343405238130310134411057501585696467786865294868910797812255356213998887914983881925184989408284037565149506716143387258180220555923804584723379326125763663180771987416524933399663657687671613041162813874115422162453267501674858424204440186360546015152937216145719491866648069362047255409185944252276597026839719926669541605335868737642892451193452716937100443731125359987870570864719700289904800355652432421621985625224583442639292923336708913944184229856943823953333816921583612270784879374745507445238641757221279842377068885860233762449837817775894011552183498137804395258050934970747162434111599754896310488304434118547440395027461345273066006163970397675966667746815273976227033477550942445241806077251840476975110644296989242657049272037466866017157266742130144442200387335824325413589504837955719798508962235496865466936772891054931491713502089526210872260112139975175513595820071116248243441440026389608671816462408442514108281455527684404262995263422423983695697766765511983691630335670498378953764214533993400558129559674720208303325685948724218096853042399807294240908037969149614119616185164969021928046508178214619732810597028978536440201934759591497098536543829381211714133401199822416196574377104913084602630793298112234264649098129937474070424409486282043100190504451083271567446473688977543267297465615985989347420756705244970511048741120149426578834659908622858285212762203749408913005664876270100908532723934305724623466821884489515285025407831506426191239910866684359252753140289156058809781113138374655561489750846475067862407340682801924913511502135157401330982830120320787648354800003828939551780091403807466576311882698759277689233461282758508035202446167316431110042445556623553520204672752607549242168837115779160676265454268175882127023786586168637925354347707508703227718923467717611041753621506724284355676811918511066127567839660092675329083250036360316513869963955587395077654810171936119206448885892648786940151621473786916112077633550268616975502357490983446659529460804163516053486926640636020432268125076884328173670952518286145361515035632880465110536575782503177871849805311422556803210249413025865761182262805642115851211610974652263558128064468068579769870293206729042315119054163334559788575074191318949530514281539902194717307988705792786768032014617516319415334532343245431936282027882428282760016247696570648188539198371738227486130481562735720316441642173004685022082362937831689363872377919279082131987005090012007409103911763398783593163183041549612058060332720847765713421507971521368597104833703475690078186024884357902872174430529261087504761917498383003564560862995765427823622534894526540877705116234370151592683867645979150899065224448170443398308929482279906452590771896089826855307038453039358796844152380740487471618696293809723645272363861576592273706045113846246406541606654775695512473944749379357397949628307474253380802602157504341861907502676321695542528714556954195689462062826576648788966293569512628012099885275624349157452316697979198587290143570537580301580596104349601332581200625467675190444316714648215283366052240206899379089146173374453736366619325773248183164224571485191258508188638868185075395559093793316588971924156640388190494841526449848332722452027512750732308744367168558590)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [35124870803259837332482,20771604179638571621174652308569093,163513948826649093879038051512514001930,2436527155841175675877981109261,152007588950047889452217280987113897710596408523791,309521021829358072322964498,2535523666421370264075031690262,37044827386399963757593,309521907543375366842170394,309517479982480116350467099,11419310151569971976482688010827401681598790686,4269801719767415839,35273453658931121896481,2535588959633141468272687070246,2535596210235463229143098604585,3451274719897685261371684565979356956433388584244777579290261876522028,5983509148176920613615110146097477631419015764321077705775,16949894967448704271987055250708890649181699121,281707020430324315832630324,16949894938203172989397693819824498339688856633,162181069323673166053659118329983286331,261155133094205713235590206,401546502403367654306634840844230207834098159584301708999764622401,33945288105411483810883,730407004553687144523722561656801698074196220099836996,332092513107013,340888605998150,281706577618392367849552967,19148654818123022965204587353259083,16877005108871725987103547402501196,35274372424055123098702,2416744296533735573023362301008,3723878399419406515654096600145,17850550866327872476104103329414230,1393940811561922637386066330777558029450330,2535588955499953958034035719263,766323777662349509022188151624091960906973532580756774,30587072121916762366461199748742495,51428000937449414192390267455145660015454253694090310299958725,227310239112514594129865656067842391496,2535528504486714880682568465865,2416686259681814106274100821451,397755486299115418749255116,2535596210825668976289243872717,2535530924107241687664913038808,696982703249530646889806961069730915401177,303475654573278418782076379,49014871778805770472684194872029175073197172958509060862393825,30992789678531565876372490521918946,49015631896594039953557940612154641626552247853113663929073125,3451274714674401010689057250190859327035024796772008327982795704122860,8544942326662617971594292834487401095892662213723049709812797059673824558387066886666664142585343]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2551404777421308671448833811317455931452305145155249803161391214236102366121610597766152525437432343648341372987740137759066504019366012428385643481731804272098776235735056076272802365238238439799399087663199666303541207071327897400819606177301739829005047009138939574967296034982283125929125917522055927636319590817306445453985375404654220226506914676940844075750328022907933311964188893059012870867119450754634290277888425238710920273793496131684307374187995657392334732036314260659729559898273687107843271605470918072018058702372823961133839569711435631281751960410838026920657078542961802111265538262580301960743873567348926294779389293955433018222345837965321848903685265121337641060259757901902840782971219163866961011162758240465255133967915915002260228743949882848895463820756889773379770492295755682681721774007359205832298793328526226509058746557095615374946477416232786997915842990203098474246010288247849874024981504589346063259949131809777284683992673649150005451718762570601088466848024171047512587320891526287240068426649520756505829483814505114219263812132713661992578322831696486322859667652704569707552608013988983057931899202517245022818038234896480447742172112746165727310730858757495640088899133391895685800813535419293507677640580122621968756524166927152666827331076086173941727476322111222206730093701133042456572601039997246916933740929221703046150715831274142997751804287522289661356197368459754003229383880892308533778907751758797736236713324328248517520095455909045316770529659175846398796581532710728563601555969186439099976794263555532805734815790792873738475889301192073022628610806620765857937293755122038256281976083811860189002733594930117475377199388473521571607955528377447236243169779398758687236916251372894094283282900023978905534810458606185886194397918591280367288218508072443734334816063232728681222583404138940296170185695481892222050588385252063695376828896793128247350306720151153964147953391756987386280281015079702918037052267172784361845844225882952363214050148417519479302711173848363131389107594866001501689035809720199571797176763015847168616250871213913773104980397401577672582315855023977934377394971728541150733726496309496722970259087052919094942820399146141845451412846365896267814834819114180701811081606410393282401686670153737015481838745711380408977027246521910165428096150051862862950472837569373649878736353307884392964054907847180867984298039664475940989424531037083859543513652049097508738552269001705616622395581978803167034883180252665009680557691594536757821559063750092748777288207481996120201701030285521013207715012542083428349659842793314618234730998158401318711603177051497765271969496997384303207312321379322115605578483992560965270873058306074905097965452124645505221801408611257757389267045597362260449317398983320797091372481863481362663923757851240894611077558342686094198430083416705199472917747186277006149343136143988954506551082506495249926332552110620750266365)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1393962748367885433997987246779476648934974,3783299521305050677263134080808,3289422885213094297312516467799010912525301657809201456288572146597675,295012730825764712262680419,12488896484581893238355989401732150437699796836,20771663611646397596335467165925221,253228318989209752806616308317693296491,1862077027363117149589393522544,229723652836768020453736305,227304325025605711818473330,139582773647307166123072249124260756808947792232311,114634506104,215211524946524076824805241,2535528504486444589916928032634,2535528504485831964019036929915,2179001770810855669714056527744,2179001769039679858728206483329,49013890966690916489588571700712614953685228051476181082587045,1328609252161371889694249463030917960187865,178940502614072778361290715,3289324143086500822344523048686848647760339841678778197574514968248314,220742585660518698933857093168537318139335427756322612080060748838321690656764,18600095637717029944777688416045398409751183359]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 1204978526656549597288890023349510628535829030598861369830069611778583998912344804583068459409447045423194420906215028026960693939801575503465391598349980462933696172522640655373089613953836126903888047577996379005693418787722869440212030060081069295580476195395456644647815791532427087632667978073788996360178721413643473942739070049308161335058465361921209901317694452058038521705272432549325857770907165518166507364602470795128999583892689237334250340774496487118618923495556216796585483686066211867626588530127732421027163766493266923653922079035781831832952675266818522005687300962249378303704898557664854676401773435196861717758483256881940162665760293832083338241546535318666040183759323307643121180383703507941223570133230566984977864097213825719144896600956501312199128734170763346781484526230404118402583183883692773596843665140753350741384105516481826317941132208003955489044407442237674658440475976438104729324928624322795813942040899918660518698258122373746814398938578392093490033746588052487253383723861492482604526929935437532673521640800596380284623974808139081562471856903616983158008438327410231632186837935319233651823883600613431357667366077953842129829378466616572402679324649585920356503745816159409340961569369103809291499242342482859832317832377810414326951780445912862885056703640331167012081829790639678379525748066279198472063183764171078537032685971723660290936019967427832639186728291707700388542782331935467814100929828992036286388771970537041589038581937883838802989089754916461469780793106523999806283542912776786292463935043125976173853239195809543522534268907769819186500296812255183218605419776989559338697482266969466531746769650152491053333426791758439864441864111878253188462468980780435009684160687363177932634277452431582963120674926641776903682336538792626555374891525247078940174423848678777238509856271744642462327740436924130756530484917493569107965726875269238000709991811056169292998806249126064888499068178660467877644475610297589187640926586569853971060417387802389323270132881871594821612335775050883473725160650255211929245243083299205754619889450257934766611938337133921798996163987282396461739845653180939015488492095157800470595714960383364379181473444908872269691450461051819857886574343709912626854338804371238983421321399680875182129108845395902285578442273479949867940855513855378486454473030884179863360342325891962086056881911680493663714664236232375260660413160031949334922633216639775935987533031927794218716921766401712755112549539076346792539845273810872269534184729053075205318238298477759167742768279267518400441922983174341673478652673007422356238331999087663823994432355076155213765950756786829862065002289518081828301301294689584939187639982505665679719986722242642217882371127496292328870439577514422696230729902619706206218740854760772364958795868911715955763745946005576)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [122302606976210525231227183333777129577,215211524946524076824608880,2416686261009979758746025738362,4305947072536494203,4169488446050004713983294325017,3289449206053662332699375175461117006939848566562691923860566560620830,1556416846146680889923097647794112158959920925304458421475345236385784006107563496770562572577,401528826060351895466456032410682331285533949329167939308523504109,220745788340462573357077127809248466935181942734246019057522426971381867627007]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1472326852853255404069314079956112201626940933000389999644134370643406782659801329671631317057180446849158661121799306853961564562469685574992843785374299645672318992916553600972566589454027068495871400820929155481263538358337115178341832363976872560990874452526596750855509079028607069264220875539883186998754898432433751448590115484922087084437889993195557110389664854097232618560297097354392295232355730755032412200023148086473540784964379624726820008824297410075050991892157824457013891716500975402648181618094337317186175024264075603269780792799087044776991504345249722564806729660837165783351547364110403209744099828091668466641912713846124637028282780752519814646563821084260111656839108135251709701803576141207613038237196350633874257262269496669075471896629388439427483407201820232338994424569980302361250960952924494599890135140816792503997663442281449363056769279441589435546653954557931514492033824264746511512684084451163534273929359079434182155473892878843255366938229163445395824804131625309067043923522685528173346728566791574820958870247099013719958983731725476937811355317569702948568282546117378605763193109351201643325939382816122321205410355717329534061170310577948055570761003949348226801725388012462796237918855870780631354492613702590287516388494325002227294857781066273180470303188922852797718720372552608825741628233986687798845690719256433979474000523678461125683701207695431202696805891188670478740476041731337839784886954564835587314375651147969601766201878393413556994729552018924774911861708169438849480426974264276467465420538309546994137225297732461784805042367959388373556162606756408733516383739830804175421999332754139342121512319389716611415741173069930385102750803975557633303899682988941818669916097310297512197109302786282737610991391617414626031554293624381147434429871613562295549914972757402382279565367186319483794103741498032948250079635499893654853289498802221887138480024056286567715860008826239185924479558667016783702568713857695976303867172088353056191723251577279036181619909569219668783337465998335095306391989804380625954156233956562339146048877504110947701111571707011837647514300766457372813812104998662115720557380024431526274027758626403795412609841458779724696257043617102464796706522396091878709997659584972141902621615956503072015830944700154674205589756483892805804578127221542896277703283913902887764522155730578333220041611354320117999077273362081806802098114466791289674674379942240443319325247748129869623883450302301572772434501906873694922765340321151398598782484599357563228376241174410339485633066227812947882643273055985803071585343748511139352628903124688314677588194241270684150028065853815782868865726796947458709526695419122859231129155566657198657148596951898792007750926251016310342470126223109777703636263279145326014890717)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [295000774993570393043649057,49014675619376539638910317027754927482970057984303147574772364,2416686253778423729694073832138,49015386697307501411340595300775525226431257079255840766182104,20771663611648758941677901268861671,50222846515958803514872560232434873930546914263500627458802413,3289383384263475124064332163040060645648953371124837307140631112598334,3525789856442185996880531571520,220746892336744311763934999101951879803468768050916338824849918040674020770672,80427462394490207673849234980856185717,3289343883315940171694873928298887761360439471591945635418550151824266,1366659066207492733503746379583384257020812,3289459087116996267948504369569816231053861653611724216890389483537306,113022583710,102822036383,696982703330590948569117677810396588458917,2436519902286258062873483035559,297427631382437072156181419,49418690852008785520733807333178185123796734921901625920242605,2416686253040481942144518865840,121361076843622037734748827822511234139030639330475151376454077802437532506939810562327551]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1121310838354355153051866131304575219168070736355225098678398567575667892463015892576713550928019946091132358486964308917545553791893546387165317546920727937441240274182151936248833775343524253660390384567841828809052190352035702808875530838695018810096409528305019514927375174301164045238138748710958707947621352488615655553636256610970588030161455399139510020404164954955899675891574942924021418531589581734553558303006371518193986711618155713276016860267544410801867420913422834545746147379386203215976048438474438838252460546495613099984145165092273601346652351198984891962960552169723734831173817106148601546492314359200048303794665429563118457509409383366530885497043229983848501280338978230087883435826465152032538499095692929356891205371256085873490148960376501707431187467284494948530476177815958587197988925392524895689933470386112692374591708085834891879807535809712145942475001031969082572536101976545829132650826093029661567119829310212689348046309263628250919865238752098805680375406603578964191609254222386443044862392841286944730758412404522911963377020397631611514210311586909061959134848027318057423509326518776674336172104679219624155331842077695424782933427197344402426679283639954091880715693804533562735136177945931083470537615864802524801578272046483574663356099094835669434389282099603867500361902486499850273360924011342783242976285260526018927193228745126039525590742660051241530511564713724091045802097564368964443690200897018393412504390955168249660174950902945790435391985359637928668420732366226037669772373837136059887846963227533141379945664911240641730921927745909456420539190151928371427175542973062386653459703461893728639027338464489062796946543857657723804181039940721368824088754852263567328639113454994483853552057298116275619087656492967692503926490775483970415836977114258046286936606048376811359643540103413554766372203527077644959395215472509047710410396667965429961288427331620689137110128020583957612458528956126314810380563449781006638082173041714912935325541640556956682155961781000889377380587440937354823999265819397394312660279023078651960627980442590067245653848987999372213217133622023071768154788396784423697824913675849240907169571295588095293685556247486248770624987260795253939976098506920835930046795110222234444993339601572392788176816324518603831345604972072490147457804951633830078559810135215538327173383736879052078473860984973584393450095795660279270980803548195803071741076542370849513877667311588158173790246105175568414768637805409173709332916917702424290559727768066317442796075781700747587885434473158915569401757405598918836470020771462065538723720649372846185610144256427140851494514893069975606900581171747660387625348748419202473868291956596215692283523295429702461605257116988800643491605891455626402452581448106768424310900669107537997657592584638185893201845)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [5983140987144887266787504089162294728476753216603676624027,143571390723706983691033610798794294430,2476107376105762890976389383327,1862021415593724234675228918944,303463109778391991545775266,288967364398536516628858019,278081128271184132114957476,85080409585234804917150802399112742054,170160980676984584779034500592588047530,2535598632218290407782499501228,295012731618618142563157165,297427631166138928536863918,20771049441046023515519247469790385,20771604154242273945240761915131059,99064267957,3496097430124626995241842918582,309521021757150938795918520,261155131941134673973363899,250273620558495683493512381,2535528504485741876639500747968,20771524945436446259663870707123393,269621304405304169116255426,26122913731888301884612,2476175088940403068671198905541,2179001770810855476200010040520,2416724941175538743136236750111,49014651099447885784688579306356216725004422416138220890899906,1808408296546610668951219141062939773028188754889119404822724452331831874570831321,288967364488604090190808538,19482031767178800023008,227297536119247087384544738,1897358332649849077681150199802557026764239626870847511685880211987114807768794623]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 47202843981381503825570630956539739649402039137377016967189296166902211724855946262497529901338786099253191149604817003029516981930385905972531379026623265356133169790561675703319754460652206015509872114073611380828470338618328570388485177066319679385441230681993832769290168101538145026935730992745370445069721940126023445768924943277051987475488160895224367919452343796747070047728813219225708699235168573638992557507399367826083472335741969708778776619063762314151446521249657520420528505152556937021650219671502192462207645942200128486345208221927655583445906966687059721747117574783103408803742651657161026771219134469645713887617678128677449037301589090014197359920692138890490072290591007059459034268430888997738130681951241663639354386855107729429155991467987831318275517310349270776486982994354041474049380445618604338400663669072902429015855421297365125645129823408501709122538316522368754290676403015494864764501889778261081370555002343749988598535921344411932164185743356233894779639721917904489256779639766797668341810027920201422022143709310870690595623669683421098091270089509805893145651433033025683378710434503186835263064536551777791369463817722219989516787057245757425452990274148336337037422198057677944358708064795145507838709423030110289663818641643058912311463599642383620919810088146257873487631183147206577663577841093270540694201392609990087658505370474902305363267151107593925292499728658042737981567760142416182800051473303295953775542660491269177713220369937476472991008082495710453310320210524132310472901536900088908629995711783317756511877036084992631756864018387006565596062519790541285599230626212898829975241829587640218564500952121649644092422423908320871311775624292031176076893993646318406500318378038517421649974856495716108179982352431643050885560896496407113583178734167641740620097865427749296955293320008066345106578141039531865648669407148005974020178853175125512857561773074558527494258973546883827746705854614580371950950791525953876412822622813983630535167893441161022277013950075524982562712222803613268341834125842982868970333224084646191728958365386229880031752560946854517829840330477328943075183554918468814048749130925150367830770122633094882495382619351595410334549672328588593232855658081219724438970576251462608358505909535805882827628629119887700264867061274995251751125960912371111718795826112422006496623895647644406133437776103677509743537655128200046805216217294660594583843078250261819432872784924893537312072530517498083779887189425526473797296179071153233445993575928629556431367001522549572028184443340921690840523992049761333687432395460757758236233875598051789152149635592204553210698229519446876201671230085672613667898043442209136739697788651638026066714164904438577066371075707678938146762226522126197939716484855969902241357515994370069501857545839003018285611089912221732089)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [253228318989209753544558128860113290812,137390788555235932468236178149551065898082968028780,2139353838155034767613926065773,15416493375809273989673173392967292,49013890966690916489588567712866338600666530383137209336350423,9367031742828528622005311820449336524817581794,294991625912983355820623588,278651661167216862846753842151542070319782644539880230305144315741925886019305,5983149968438180913683039893240718171647026083023114356489,1881855053772030354344215725922,49014577539661924222023378105698913510163608716660356077995988,3289320851073025382341915962313032131775611725195040440694266738657237,49013890966690916489555900605641928508174046420823759588050910,1862077030608663110708699842528,295009779274655323624327137,3289325788591622101909603850755915716798779018705523808371020809783269,170158709047117440191325819968521390056,3783299521305122719465619834857,11419157663858006047683563402661783539265587185,34787807977338955728305936403992222597704441404144844003310535540713736191]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1228681141281554848726519730453186882508051063318938226597897230434317008212172691716972414447887493519617509484727910690554013994894957749057651231731833745213094252050721291083822564484596351070268326831134068162763020328922029966435635646159684768247052332501722206994422952781674730338815600652590335743654395819044694572332557761389631281834256622700507513503738673287949320270400116876018367000287917917616432331906200102653622126063991211060834288053436732051215513675542682181451022122933758158201235860980940820131395201126500796212902259823209472313814866351733485578749409513799145467485893344455531698202288039406818533114918404719654662034834555136761404719147697756980865131304740047701978600515540549526677415533447895984236193249026688208945863347654930964157557211282927063871425370479784768700482751564143709078820482375343378625341740367970829129975626516154058541582400877048162588421657196504440607913999258925629164854235444952144535820878034400467818603644170003568297533612379518213709590906401873963109988032617203169049421549990274992757295426079019625501581864122365958333534621434381038344377359952111150735984605804124645782160289309538244877263647722402804340338934677637885452313485146578412654020620143693285903885162977105398153739147815837079264525444049857432353531803661242931442714714232296762730731340388934692354493534799333382499972167536230317217937545134316754343864039401816670936193145613933394129090992936852191093632881058194751165082683987976225226632145853131720870526480409281568303278940185868535357539567336246933014928447528060458968250321283160241710466513928460575126183521596972072895774286416525847098213213842935498134274313677079827398713827440181511963796833862829241157325874392681192974256162920503146597811886072831680080368591115363597590925097427129378927567563451603737754663474963824465600403039710570372288590544218656631456656748445413711338291315178823157784483130465078798942291938217940651423618356134016414345522272347376932796570049484621771037907956383059944983079954251905743850853597804100274084314093186143802474290766370407544032705193807523104124383011397336799344658757744151166471392454804401853324296267032626145434618499564251494719502630442138840134080354982360043268579068400404713203941293444579426249213854402773936799950187674345222390154170962079712682731480900987446970507374169536605782470653184525605065404051518514179957455854688836185292309071441975636639355792116963203073244874588389409907751233248250166215588086746121342724907112711014907025191098677934748064826474975040211552415752030470816723222020440788382094436765560794392170606927775645324774284320611946333548801088518689402660029653061287418113610070633983603793388986805217000030096822062440897604301857410133892718154753548538524163031971011375465328335544848457298265999617508286001776367462)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [295005055863324144141748479,5983140987144887266783516242885941709779084877631930386691,1862084287411306759111644629253,1862084287410189730055487113479,22068054018656829022738511508687112,17850540996659252407963183596751114,1393958758249513658903037152668758491842836,146231631844632595875175642670782007574,11419250258548051806451735543653071702133885211,1328601277361274943375280975225508856383814,282921554708838226303338823,19229903306032594525466783772100937,162182367160177920495033859589253155161,27748544975168081707652680430438748,227316080436576925349090758087611828574,309519841453954113463634271,170160980676950726591331397030329764207,170160980914683580316710243717727799677,288959394504172196780886398,2367161405736433252528250472831,766334008129285576809480287614196562318130034286053769,766337663667699888710277699584054315069275414387902861,421298184071940378486093891000583750054846431965209088601428478368,30506011840789780536712614946064801,20771505126306263556753721259870628,309521317247553995839916454,1393963412008169172878099115097922611333546,3060294170850303987673142151595,2476148492572930182307738700209,3451284598552083508554866427602420676445776402284632950100479636687294,309521907597321788165474754,29856974733472189069195594652207555,3644784427818549221701916838340,10884043202333667063592225092636602461107964374,204716121522546432317279392719275903449,236621487644028318372981568469512669661,29075095441968912058846,162184964378315542895138662998074640863,1393958759547865181777098548338891479763429,295005647204097143637690854,2535598632220308038005600963047,309521021252756573402253800,309521907705419173802723817,51428172648778411205490684645823907545915420346637897079245311]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 54204239123510115892066807797785532945773116599234774187066397858897885564249148725589617931740695805422276869980165499938515243385407773468428348630933127783093031621384347305064710462187713933552568440462487283501512725416340790792325258760600717824896707275432665678825960530255595568682826203630085217078100388717015086338134466383592780988609192328742473785214133504835693490781417016532631169815804581315383405018339393929285298478958648599271006300741545470205809784046440077240654789391382666175794775116536596173859744279638512024469971449491748569310412586273840662774965524686349665198889203978894002240060882784343897976810041718973987390882874017739627787946976405814083054569334967486553347118354407971283594109744174035667912636804141095021773132234777890266272284337345141661843617002643358375471053058189195217028364683798804628726242575695187276435706188929689613730323435485898168129281527642558601422529498515376833627277339487075614869335058448370976019912626697700774504000859834000128447764763687722920661301266935877344617952484672622468777267395020234954000328107583356914001724010236403057007567266368618788987029419696391531358170034164478401954524837826048937752389690610883921951585676377312642333639839007098509612794141565843060615177745043592699679999608793891421201381579827155174454925747774761286336436756673089313120717137491913718465505551336413871931790416429690681503163045097202193608455232822503296191072604125638941748750378236626012553174338595729605404470117500498774787462894992324578388422798126822034540168064764030992034817857312850929389554258079449149002237913767870195888111666100199123828381390056098285524494452027865364506379998358762310782270248879883748222049896037897975104042279392728801284453740996994079800138659907830829568905043184542130051929089854645316362842913100603647470417971401878545743243608512890554274238717935954816696423315795747888468613926893084354247301985716751700922873188675877283365080033330202054483959371209315903135358041675527794861445040930210775876744396809052023147087257914911142170686504069919081265860332614692281728217407385657688912011843215457025249894241539756027736561706104462537800700915383069790253291995321656363533158699389440978223567006529061629229121420921791539831512065911007368224845950599342055277521360399216230196059901455478507874431279526586489960531081583347626006731245319364648051548636411959631378512190225380931347325991948968734332949588701368173917818775841520091401056941092006045241369916438692894656139374694356903297467068521966770827474043630740561902570820396649136669138970607123070186654334251031964170124243614212572661606250676132689688658322692600898803740156734215901670427791750990028138983994909056384686882210409694494138830606530786046468711136023060628032837600442790002166278048019511559161977620636649323123059240725055561596701668412070504638817955733)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [95842257412,2198774960039219646396269218310,20771663597138697861373962836724235,34536322565486463109645,170159196122080137613480484889288034835,15254711613433409667950555734735406646002731543,11195671072365865904995880461569725013209106968,178940502614059584221760026,28558900526089675536221329599482407,3050424500902124420003460172329,3289322491957562251550526619937427748779627292703726858794127167998796,5715875685148335869828599109972608013852505656970481755692716845321048,5709649635920062320170476981802441039664008025,3387157494051966757516339891034,17039163253214016248940709105919130666702752604,9679214949693342854379564997702850821138991999,309512756606876443808942977,1181544793663738141403755871188218114788227,26946129847533327325564675928611919658593655844109782824802782241160842119,93545918293216596827508197420268712624887538699145,680631866995914133150873128832839021382550,1897358342589550207767137685452915923643990753746381365497241155446993202446912417,2535596213187861024043818699682,220742696074960525583070437704431200803403926703569762547432084060108407065568,17850659756686621716380199540247530,265987294922151439010515947,691536856232048346562072438830242864876526,1328608592496202712364068064067434012265458,401550522200809431357981170217849690363043408898039412085855243253,30830520495764186554722439661014007,93546988821553563599005481148983547633685605436409,1897358342589550171550570645716388218042881454016445880186983240459203423878302719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 1538430659754302909548947459239900757398395448945669128388437375152544011945919473511456539270004633655423301848782404509518180566945782862639477772117816844311236475777026657983137935118920167928611858634202783031916164444543700226099255184312245224586047647431155473670098957272354053681624274981502751227546189576235159705990551740449677533248165304207331429554025293022991741102661296228103504652293100679127898344514831620874219220250904602308578923879921522571784344271250670709757210904508771023061371991913850755818380840141019201248500935314638173786645143433096399045187883052867808557761487757542266537759014948506365104175101513849389652674977009142706096165203607633464720363511571970673797935040922768061528914537283387654489425184991070073196543467696351258493898528143247356552628995631970370473151012222535744863225604545294521549735980949730341288961694556779164524234388490601000938428821000137555769518811013140387460551045920011188737457143150788827247609428159304259810469490421293912370982526237422082558610719817909527952984000179614968728177602004022562231324193717836071701765740879666671645491220424870478007858855251701331628313506057940552591954891750716293908932987891989388952176768107622479713439759804564670076283268926137764794241261495738005416731187930582772924638986776881466975228523708234237342179127937061413213806270180130751000237729480369041339160912430792851783564946454804809000683521909569575052682291469432794577359319663945083002575987085439250863079573572477463138309627920571563740997590230344236085498292825346569917633195599243756451277028329092411963515985641790714888879250657905521812736466519143959981502376896878207937808790613163015063057331154553970515453752938522651470445747415110450566657096178450443866475042257620456472141393975611193305735803486442048824661587630823381018880214032219029944858325092998055837538905323767740240647229664417431046222554667261868767893183939593668306047995560880845510023923080027140957564874869372166427978912561257137107648628534154187648827713318837593901234530768506103899058988613443294132994597754145618961028889832831438835852056027876893324364106715428119813259991600965506967570024350881359051628504080494137275426141413880738029165607094148405255914913124444023595820756075242432814269918674590138104567874752409301766544060804826827435722823057533779426910033315239748391268797153500337168503345786637728918044275332127376882967741079845457549441965132782246206230711907364590660422396643351241634012587585483605039174696443066819146431934201277104449672505330500651088249286515199280701686613093981508465076358119126703390009928310217276575119520386618928246033170453221071095598596402525597152302779743718312658255853742107820879413438814685043851083947761233877975513474134354872666687276854419299025332242057273675543005207133709859093609102986389501762600069679341709)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [36454765969963087645752,401550522421488763300791965061559031761472243465386449928664435784,295012731618341065364524105,1393958759872304449242652847511661540986010,28964152526570973050110250131803291,26946129891962954783089653040091699316821768396431855336813826620059176161,2476148492572930182280358284514,2179035620733156281831045221658,3763491271455481086040643915104,19797810745915307919499652599008609,26947612700548179969526802021006269674410271974254246127735346362063146442,3050430553942991833956418375117,29074789135630457392590,76536407926857023923490027557249861482977925999971931477921264,3724005336778040008700869660146,29074608980639240211955,3549146580727156212,4129915477421837873158001610230,2178967913803419855137935216119,2416744295646994915355721092602,628634168309064071313335537522843229756660110943838026996690505214,295011402660274974500736511]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 8413699520237124102738236406886239373549766978432563166145827334718752699700824238630315311600735145974002905542579325447494084994847598231388526768227505611874068159498705859520796601255398271245850857139562211488598899139949199894028687268755837789281223915395593821171930644636599099933742052900725221663076656659751396409768241342450640704802496585907486970015287800962190751965775089894378309130117494807801626332761044038606415910272803769733214552377804706956980256745639189252536428092339923560204932111838635951011942594787508996014175850333385690565236930115331309907348323883814152305272614979879321464495547105157384177906046872899112167926904361415625139176366452935640138971519401677496192469204305299594766632799379691906872268388464882474889177786648618039271407259611498968780023160630799032544470859630324805160737920416003811152781162506241596807245616506682040425926114828296513688047883146749531144425992839019272568219440230934587075413788939446277317566886460700727486546023764481451515533764804950798020856010845213392903332837268630732118444236697145303314934804228380275085961676834823638758656534993545998371271748724796174909102600716970822080292505414266427467687558231499859986374822797827209863104681247358951758612685255793385202988035455522491062339234745121692227463040143900058569852684040171483186965717849107576316997713209680753152859629378236480724743688437243717175648777710598529275463451408948524166974106737907707842542985818039385324918404807392125230706412331687929014187130558095866047046889254241753434593686890955718512376737667581009814454839535069678479161572593153616508538327468725485385821819305655422225755369912075282049166124320101839550185406576522156452282231195619645040880914341173817069292205202251248950734272582925573307404147195533455581403259837707640516536347845237517139082684398474185275629321137340372396944603206876368443686787932764317519671292962199838743908291760391408562009862139804985953236812919741173046189224102923110888454821051214542381122280008779685699641266843016424008266354045577451762402030370186269307323931395204661179794637976783308595612117409747025679166411235811699944334412635402019504192920121348865097565066024821837905752962294558156396351864124307607967471608542603598166312558759388633448884562703366372118712989813408336593914961866770837863014776179297194869529801533974159880844617062646931705839234472228420538743750357234591683326448131226787991928522252129309126525757811366968087855125772398719069938456607913056393318455932278632577521130892130177180802001598210673583991521243470315883057451342897556058669768116846998465873121561865714550198453778768575495753576660798150327996378292886082546532455428697153019145611390899535951866916324602279591070390112096990336414277233690990983784032249670461016)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3289322491153970620796469229566876748500276906535908384535654986567213,1393962748367875472442148667154574142262834,866419994676787,3289317554640298657178342764659329076448761958328311483796064940740152,7553036052384052405337149813215043434320528370988997299772,309521317301526822622416492,26947612800923957966120370592459389810408652778201133931383718026328297197,26946979242177279926085195917604844849087822305307204227930412091487440742,649557099485755399668599183833021793344374593699762030,26947639760870625116760165259474476830039326415345556471956199129938546620,26946952125906675420078413272572041090221977366922177828301142451525144533,3451235216540307290775844153905928098287478004866999152012099555217374,4697636209473333464882328756862258379821781008756569310535154415904754043884931717973019417499364977401188341,961588912600875061375405583585253800476433353571649653123343083383400354507184642790930305023]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 571798525580460064250258199169151205539123742164875513222107891769386726288484778121801562567061305441156148821444373392664859208336972707106741521893106046225936537099931975535176395829156737387071104644186799196373716181755141260779428604778138438680972307819708134426952271027769192195819362196073294290672986209772640664143343804981341979214450015897346766886783189623496088103802843336845671939620740735021524385089542388138691095990034614474951399848879681575391504392398131015881543712077635587678125232849587082698382607702745992424196186743608580324575596469246393939993962295290667483044165994948858949156123253762257821297607842000286629415532245478564741228262224573035745450261713251851340266150700544044721682588162824894240793151494103607502837760852346154760168102148502023202824691897850825394818655014635995068073393798767387226490386111852741329620561122952565579850606880263696104547179819649514008091602204502239033513427547337461729657445135144580869107239078097997412030012712586870579431634778007433634874868614508044323528836005874621668886838768902421397847970329065666675280354532935791313711224164332593097988029221181473293805110631413858244013172793428108478986906266868130501503995791015935393330024213403294012865970384997006941048960875477924688357846708319338687165473692626213461241335692961688500367103403795341603176771740849018998721835051168549255887776649310546890286599890636720630436979786974075057352190804346779269178836780369070163926516442055810120641497517995191874750405657263806348713117542048963248464210005396258815090017147974705054520234905527196817194797131750723867395456233665965279274734184209275233802108807237502016297998218025959790042040931592292950479526637812358290064263021857902518657118298531079041024992061721155930580136961587905572850269075258662683565389189369778718643194875878448878463930497785883974901985957937924885367969725282337969985063128539467310482668693096966868630426980802416709987672493639681152489800909000598485455845025413138187286854077282335172526219362913740143262885046701159511302727729635071064104377836699565627719533194632723963068646807284591773517685681291030414369846799840978222384150794422787883141960189339326124113491400835907315054213648729763367935912847454270999173140351661407886193969256938035434196318480545800847443229187817676531759422080711063786901593924418773837716071690849456467675133800849570243142186087021354484036903160828104834442561057317351641497178146128119858647108939037863786675790560215768434027311269405605302756127037771655885444523572021731351980888962486888814559956955569484009445819111633399953612611516136434829010014982922312599645511066187053408824325811931780761977002707453093152879811258096002955023316569112710114623643557)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [17850590534816694935412564659425338,20771544757308350255089959535923261,3289422866931967214365040682687012746881080853423712032907319251718304,680631866995914133150873128832839021547695,649558927254875429377308018475634965084109002506817716,5321198706886720177937007587571116955460396320133884694787,3289450840509441674867757317163116221839665559933427803764996178071935,284130922385447976535478663,34388009956583444468129,228504837508475124804637090,49017005344876538530114176555608986128949530604286242785612213,49017005383792308002733461284348053088473226604912459356328386,5174360963117194666684139023187884317865038276,20771623995141681014752196869378501,15543159546112981487242290013372388256007809787566708906926912308244239524533734265317,994181487979445055942472603618392812041629189903623519997633239043697319335949619495713264127]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 864409149927863692951313277403642593693206011041798734997399528976326003765516443943253742310454108894942855952325959803779070883114910928363335697206379105138030547214556301763530291938915308128020087640050955809449516464524004535020889418177108316613923673255300567374085075387512039189203828673874760559517907070479162860221859934813542851406123150862599869621186335848728376497624090397915390422087134450502011441550793702068857860328441244465266031298844558397661183049715242512377819323737869936102876594500118641181952399205250071795455822658774978331772259005155519781960280781318456954294404403689404179190197460801514159436226730602178721631736697800940543493401129715976027485569585606299822000085996483216864665689483445303893210822621999717807582776106550011065895625640788414703195812772448182619252092006398958753879782941977540651854720756016336521987684224777398385431695744198142526906694074073454836020627900663193790156211897495956323805480666109092665001868246967076354129622090998966553252660386843973052983993385422364852680926020386493482745558639004841246096909411568944272087092792170681701520302712512016830157643638976890677764174955077558656219511110072233094182021490766306025269672813068042250284762350630268035595234922175366433976219784131130068295426351927744814574305146189224646290895387398459688829878358300803126960563415472215064201512148651274201687686706794259535123909801324220413649821437522536472462178150186491633257536333051257767248027001048691615105574549908533138148695300059022807506726126415780507452077703641239750841180348797536283755160973750289810756670230150552981586812836536741986235783896475009379019991399031766262557577272966891964757088077410059693402991004232116078706240738231139783352108793263521863130697432045445044552567166240833699516034423596911911446703467769109812656478066874082475486691028516181864142237067629299724199722204514691855514823385300909382916603197687033774281151056213009976981566145660469299967093579520669641697870005456060685426729789630469957150943091075360042413923658098990274242706605099181306457552978651098312298458297061940107571358641621731173890203707315552839923173673214491817852100434448448776176532774594936838201872003788894022726877786349194724222837640524608564578516061471218620743895006752489286205795789483627706304118888589588873464821822206090993149515348449648783323691748350675851834784261072413614113265388964362865863079583797114291548253710593456963683152166564538691553880024226549705296243305379752538905179736318861923539482141267918110581327251430554870460914368649984929353807504235160904807138564628852842469922833060616446668977420154025237616576907069579217713995780263630109775005805517491783417357147871660540041186125280526448411305117619851194836821407089548981186348823274669)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [9946818448224076266955125386731879432559841843,17850679612090334842163211281519156,401521794799146954025520344841016325628267082237670685026323419810,28272869511440713118021436032840452616736865793257928312012788190249374377,1307417024586530142936145744555,730408831430733808152370316262842593427970790015521454,19482031696802539786927,49016122295167117216404031359502633344576230320923436692689584,401546501594186058736337672244383276614917804641071991290398397105,17526081796417994928203347501470388,3289376799031369750722182992144740446094558058536543265475291959677630,2416724948111604731999782228672,1366659066207492733503746379576787187258049,401547307392616379047619145624010212039517180744534437089859752643,253901430926938898808394437,2535523668783436422144662131398,46773628245196810254692401023944452720708388115148,2535586541190810320817108832975,1393953442635812761000262585382408806781648,275162771528850082796306746579377607442,86599637076337731674655655907313467708191131095828,3289310973425661003106404613423316090422934965589482818263832196174760,7181536932641046832536716177166024630223131561,3289317555443890287930573233300046319824954896532945352583285590610892,2816284356591834796780686389616471724437121813338288685650378689474244590772048845,3289279708839071900191603669008847500763340293608035780246428572603378,1699063572601454184017978330743629495090228892454376227361362361619049452160046231253024658431]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 90094943306016041403753954946484052829460077721972357931882657199966006982727587974042521008528804279041363490546845025378648445244943483097763226862533798398248966167891621563529392385839778337055621914083325162582779766433612934691059350388876340365508780116024887886324463799220714061045132690816120638679423980234277170007007107587086458151475939878278746062835546909569130921554071586812123856779615377446942586526230192252009165459480374237623726490030820411940746916484178622223906692188428545224331282192070293152182906020882847691773310558745335629198634412726628511708580322454847966747086170039871799775741314334928105134819596024169205735230829166121343601151684136135993329775188081580429181498479548626329065502341172758279586398912315365832609701395112726833787288604642800690870732597013577356488550563017248378563450551316088360105530856748247015201619640895233337067575292735040572884350365071713527593768505237389747704363909267099225555532744178557501464822006405200788572704330473579899893403163981922819903348473362097130949878352588117048624408667381514678628260066900104308913720721484082726464052272653618430163930757418911821043521774161345913517392235783579621470615219651919025889189835606135624489809375794466978353386902883058814404344406740558409941698218045302897337045826903625822210447685487890682981965059966363932345397611390764002666897306807326250789884129159119052243743366852328690717297664971960333570472304984430259522632931912778980902627570138378618225345062412734554287800215028789986442874641103784752462807344410920179902587682646876454891339241738731680156760320354343061327691537805572261571068087979663572378214365931600270528970923165053872163902255863586828327979814540090713753026510910178053476352415594923965220001596557470716077547065517353189284219119926931521759700552485386537103019501188173242674205675474698709612254781675459125663803834182589708518573361242457050421129188162873131319128761052110474456768294325108572166718032928613953067401015925968204929194083944850985613701190981809798559261943495251405117146852993027188341955695727651769973987142886128016789905362411025148396065683509271817622341543070566786371140007276943242519630380625031432562343299116535321016753809375115136802010935201692556447511713322563322923507828241288833074314276804678512276350401098555873049370467447383845279979320388650519560996860454798463465471874355313210159844455088825550249419451474898252811090297457765807783395286332772577249566822932647867544502238169303361091230212492575731225968882806045563201861376978965390032727376136476107939559177195801416797149983313658062556528254107069053431161071931113596494294125417011261842182652489186079031134980315306608168713451931335931544491376884908006656150257653186532604912875668043153462278847140324668849273198881321891021444)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [14814458559464502995848753754078783922703447503697713457937666315840024933430550746148,208698694233674632574857093867522315301,2254111490804156874202529509173364601476137,49013890966690916489588567712947468239081136956744408261350622,83086648750906403705342397664388895973,2535569614457565370476894115089,5665069925586703216749051504324589887200711968,1808328689927079618402625563644543301182615494242112668805310825870543787040855499,14813784163720369104535265966117855387131370473157275376876515133819235666998702790143]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 30600535814077272100792697012462785200288958424992438668798909795244800211597345511796803759040142411072688986648544080735751650126249479256621440670881830320325234246752292373164043231544050883942572405960399184477747099103532399142766763860206900127479278278617707156821659590520067124267094693726146760328847855422740160031363738411452178956598381359391995465151478453967081757569331763601793004360777854834896713019793790373292733700970397272699249914296364695926061128771759681856478766814115755242210532633680562711919286617146390670528349808834056880518612437736081849084335323707423704799965492053484881688169286814561531064279156057592983550494379240451582363203464559869808527931439106658275258683037406880452939080433860349113852860053728968318238928993747186092791224420838757694567182167032077585952023883980934004807591412392055921663686939007989216888739375738812703103713122059687694003807978009844830941537482592059826675080268397155673049373747692570443342524092324249814747507868899787829722489999276707967290606597150046319383912610551187072155782697549920085195656780673905529541473811735472039879119608752157909362798142919418164526077633370232310742847465300501201900971699221535975085526212099707015145386818504155667958426179306127043341354840533397641819574901172684653698140839169940649833929042413850063082570129324296246534872284271121759677470402393839933267747151720474125633567145754895032558223899103722720659102720906214306933029655681757636010854022781541895027648773729419333774506871575713028790003603708379412621519231510279104123551843854521389114255738747251993356470005431708471359140160331701397891717069556232742366753263928430179388213578946535897403280748763104375442760037772915229356931535984337017568772851084751951946521037399695501123824291228161944349270376086535479311912791994534212736202107449334212674675065880953402722566827719773482451376134158776934048206172755390010624177313028324879520438165117386378393206096745625702824380506479051193225775491185440350495988657855081189144463220912558627586426881999019272541278077819817353137381313444121700255758668636284442438962396077832961686245926481409767458331523534900034231217520997374046477454558693621782520582418614430123531626432463024964416080411075144451534632134601581454749299130113097989909800226219544733129655125029216589791973355048186371542519159619425238919885471205596304481940302151172927046556091994354396040515561543302806826470538283403826793534041900921705842012776822643504783890983096263144426854114342875295996088118497943628009999611099947764940771205432974711965546802919686054780420820100081369507677236000292968983754032526328132311899921913223886123953194181024119268735082376297621842724037130817113382839860868264377696489966781)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [26946102933661792189756098272420837793693804560803133226383369107218257532,2831105747106624997242474091381188152942403119586903064693030061292124191647225499,401528222673932612721953382429570661046932238987395485993911080944,2416744292106210750558408726513,170160981231630088857735585705618855925,3289422877980769689383188141003365487527104479187365919110783916201977,114737691882038942499511123993601401563862595950589,5983221805263008259454167956029886948447087250735668287486,114736264481891759492901639685104198718070293682175]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 9265994878628523338427678730138442647745243030434847974259264583501501187103987126920605385715768618492808748197006617270382238442368468368680183313867752599679864745817309977631211961487692827271525896117736239419393568883018620843907615503418563993187656973872349402683143892006327975075788293725043923734888125097974447379579105241671121260597156427809139514723394803684042201345496425225943822740401577532166453440049731551680570514681803517179076580554547148103046696274802507021694890563357040100265154902548697060797636445707716758930480342034510437331549411772047430954835910455205710880608920033792871986863220449160516044887563567403514699693301368163713651383024939280151474284500640248577420815534943339596249546014588974958541090456449965011628639141940029823693515004106886532186452305270299213562083283515308097740869806681239494989495790678118276080455673752700754070824069886642113045124950775953796929520014068116823289073959489092948490214185284133401202813374428006894642785326436554805325260232179050405674121060735122646552911528334208052516231528321688789229733881863312625724829387911845981747317705981195517427151989587301222479115328623773714185428822116407815568663781412513967139820759737022073091553725120570188504894504706364457245658406198283416590684300475767066238379425358128751228364592225954320358127027979669113911211789958766973379930076907815212465080956676946608938212591047335324347787397099074066759417227929623787359928936733509690294712612436614613150911132079061866321344723370800555853728254460978601605283481330129070341676842778274548731390054055954153663775427237682764722954224740025912733579470166453532617158863295821316796702710809595990256572662289046130275660712817126873485958422057643784943283228060516414995326381875359870773811031145926650464889052780886051417987394527538086418654138134616667989266091523217796308127812326447956810430362986188468215915391885962484758282411246983148627443370392805558550848735002153357375298647592651821065070736718036746406623991448743366582911808532264182078938205995293976331628971322453190603917465605348364822700430581006486508295696585077759931016627799222305481847640659376057775985695369761181982482175046606733589649290562952836752444412098306546871274569388960746138808100990855114259874808075683831527839976202087426028233842700707880692141454991811663135646654020486922479605425634623584079133382306092483204852612690798975021028230690853246129733017316643278118623444636967513213404289371921024619898073315575658958177830009662517886933633602882692949434028007674697316397699274694512639574055966156585369102453323844998975271628112595733993685580009042886548909653278529610115967103260463760221456376144178221209608507889337098994345460121012816668485583347188268650743675336551776194222243831459724248149071281662022520)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [3783443383182509027734415431719,28272869511440711744905431417004035527657929466580899789622534713741826091,281710119789571284071143485,2535528504486714880661361875087,344689337572627557592072291589446385341264687153772895077151865970124600269087,19797503751292970560923337295419778,2823695046437964191013738127487163659211967126547971010886676568225150134124698036,344689336723381004228105459923295677331804769889221894161454747342753369315778,26946102932020104232913598037233624027114513789553329745328946724659681784,48012742570125562909729593032636143550652321425821566318959103]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 28575821256318251129025362288962455379812370230316617730318169036405071271983492551722684092649295328008279983270556028709254939078901394238589698962204428329898138892473140866619080146994661108774113160475951055704282370139433803430440117486513352095303380727740704408680544321104628054618141243348321103023403597592435453375077303321152476117030625846153342339123548097381913872994458042467514438208305348911571916667448853775186440556519820514779807846783497425858415301257252334261562840465136025889237920653001201300230310479200787676692061489526107085963138481012860640877954094010799910759089780519347204772172251680282355159717224016885315096127543743437373982370781933273367512200195728247949152345491552628695558784178042201191357300584751901747203629843015857173503180222972767391817251954728544354013786012837546526876192006754926826157647703980412767188860898620150360495017903174205798102804763328901341732244604605059672564626862130980628696810473467936505877793812586557174583486434836399650841798714079179128586201374471256375084086384100842701939634714611628256190343991346394980940717156565400809038691390598169450567645361103102201175223435670809907178655978436740351824870691072795124273487767805185515995960237198401187462933607296003878700781128720859588029200448780599997208205996646252603533221355416389922197736273724527082450498030786353893228716979036766062360675771693688049449183951532333694367053012534025074858554248170241152448530595706367075431581368990945243290366423878059042202792550637061846501590866779502449144550956533586276839493418074434980044544518494108895386052046840628692177093084657396672469302893406187330838124348195635574929542529366726285322865855002861619311141456591558617731691831975790895352069715451024371425872619864245897690413183287125073997510314086481240072229073357214966509711156073622499948799015956083443637899225661593016535928243859743114999108038690402810869843182121171666969796438609387037191854268959021927952632047536910365082917279393011085597768065074925907885748469676280052719238948788872955783838628013620351972155573360240600510857562182597466417929083650240074005917770642816071897789989983578264623036167522101825684424623117419376253084056369856641173857939417399124221497210384690860067989756512074510394014709542484280467939501172665989656069885701027052449137983548637555341649689083393362105284569965382656876974883400646416045844586809630708421644737653675759868507881770771329551608923690913339055136051450144933405207329830043079652874187847622113979930908832411585228722638158783718226991653680746520297303859993380968060626347416532669652459826520226050309389092416514462588157388605825050186029695177517642469671375024539013857328698278268494718922735733686657212529807095087798984717098767922684967344278040)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1034580697397532608596266224913880321645466,3783299521305050683860203854747,49014675619376539638910325003122912095985609690187708449840030,19797929626853561205993386574240672,1822441188097977417226865105825,265995558306801545015483300,2139398573428091102713608952742,2139382853850444941256790137769,19797771156017880778713777266514858,295005647204031174551428011,295005056259517751550958508,1137492581225130849258161073989790210276900096083155889,309521021180690184077532083,5174360963117194696409209141979780315047680950,2139382853850444818098602662841,2535598632220019807642335730618,2535598632219443346886810164155,34977260815278487690173,309521021829358086281649089,3549230175824272325,23192418309241960579115051344340882189862520491003472680994853359506328515161977150418,1808405589626587320121423137769190556583385089605315028437025360028536513675549686,19797810770097366591101530279664632,49014700139305193493132058736675346500932547590013663387474941,309519841453951931620285438,277156613522527456605662457169798126591]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 5327751760346797561018870693779011832105912358916115401041387061072520177826652117787311808881204547786467505259105675975892681612299627029717405317450009559252558412154603192873492758491162369357982780474854924874409149003841432820258816937479883855514890048626111878422984515551086093396133447306266733434941951000876159500354835413693343492038172213797172106718908104048943756590362723710419821640140592419721363189511076592972859857767988416264113244979471897882717414003815090464773456152228974024517482647673535472141015327638726246788160613571988792975251688059208809473034867855698636327554737986387539797041576064548135196504032945301686638732352096492572481948131107057291777015715162756063383756435471201600163547601510035973278088286474002560930613212062244890803193426846843298793985856150249387850109376597327247730660781227407421447749309377078086702689590994979383290600167687518426294938109548565450013024978040853115432586857045907922959641306298473068162124799869896052599350558070567810479404128446859989928649662785628639519474432756713001072084015707157484251888675289330991051439025034682360257634331978025530425695934588464658855280166788766404837335439305377206204205048255705050034865219172463083675292939898991215504332105935521578146130197207800699775907061026037975591446549549399642336551519982665818568408654337259796315047910119618923709799599501818460316326428188892267300795270202112533996973701035460313473249618125093811801279075701465604780488150869524042868262632286611256999238206413768167908407101395146276414660961557360217897697369328526418641677053396325472021202793577512340226497048475099552625283387813629836850746248202231644533598139256499622845775383736419758907182390048164630597936482899059916825043973052663905098219783209925230816216436302911062177588940441047513124948092444359051907974572110539154987012411472360193279208236276693762849574801766173150675462456153049258735413921078222421364779332966699398869630502816799229239436939661067959411357932216431220134769269978388292862802011094519171184127495446832744089029243883330453400729392868496656287331494210058483443233324124665599432492673093352846896846947133713674440121661561983455293069395712922598176479693582199563838958795516119095149923012462577749479280555397541531888869172611165021930304243623920904449709317136374024686754578823453232394853269777701966939492788254796829864465273473666702952558157896522354738300228545009807924197230051961152656203532421452269272496381701557131293006204417978310648542042359828897635071600383010056915331176896464519295876482837165908458219288430767349589581099594430408789317069585622960615610861669449664143228661684419382840851759009562914348052625593102873877111102377860739441793659321372593923593476313978523621583020728463024004254464949020225699217302840391283662566345288853940281)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [294996496537965968166378526,5174322840856977451371709639765039052998990917,19797969240934523370436176683097158,17038967250566775238913589023623702496122788940,309521020099766891289861258,24795396738501280455819,1862084285050087471287615642764,3289470604843858964380020624387684263597767830514127967037929533103349,34536232504480978459909,2535567194687464722361937255687,170160981271255051037323932540065176846,696978714916436856556357355980345995975968,89161412880273073619940488206024572284804488781152,19797493838104496564069657558310241,19481311094466365250914,3289470592188535292869464472059914418210562716659463634632927531392361,287123064924724095604334960205500669337,2831105740480503648742452494281662549931652811246208320544965028413500769492426154,28884498559839123862979032716598703,3289470592188535292869464472108923054415152564893427000945463835909569,49014700139305193493132058736675346500932547590013663387475398,3289470592188608867624125848951389447600252211978331895349562514234863,1043083779927612973211714374084460947157736679738654237001500657609084906042400552217454206463]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1664969179856127224122625259826639004524296718501083776747460371406148546677785608496741515789241972734071762765347645720406741638090453406993477005610328820108216887038590985042772287070283341443750874571818148750254113244481839299017993753141771218405975037609889628317544139069234683986103489869311673686655301564352123976867764008836626043450310580260674018674481710117075185400551493692262132198458346785907735415459782711613949725266704958566059650637460798949286890614333990313404193592510619316074820602359234840834820995401822854847844215169597881768338669986772060446206331808859888958731261918245010544490011901719569931926324624148733166104437839104258300198921684175254309957225473784116879537350843539566745132913905120753324436888773119272349975682459092524688188587483543108805991727264677735726101331901835037029421375836583873940543678266543825806835151408726322801762354076986560031462286398097287172520464411962191928960719555696541874990888463564021784703928906460277176073269523811099110915034435040262835264937216519297481535125577536700450608956337311897518363746451436507808265575460057723977251671365620879270162521464967569395853437841347840066988577658047046114203316928773214320095576103247310258612552877765335937102253781416001470392994634534929974955366643965907982570573188928937434706410930569801350365696403250607986232322181511147897152717244948078812174295907587591266640164214664601511275762086353094785689168911382222436645969086771437302894891530612811367790149081280503797116451026523857750154853665680230674737246775278854399026703140790229487235385977978329671835624428129957260468094806289361449883865681373777991070420159605492853057891799790173699240006571435181943814351368701269039135960332812926170416918489658453103443590025864322164737465790983818298410561205311085191872862454795337140509929990540400266225956137633618799021925865451131100208911164804981968158297557077316066800464601680734537779878574314248474407060642884357706990360887636579469134755194158522147475403709143556964944275628938831472635209707291114927172456895380435345969378544678385234145891527665207636573494979021934996585572212069321897635956957196414878417257982728368602139051810881058158798792065331838712017547271313197566479696241576380845068935241721617915584030901240713544140581249112960583910329245496234673610552708746646650392557993441062274886057474425659372710554454229711703093853547861634314492617517435641618438778262368542587358728902425889213770032569274611214006476757985123195836904645538882300324394915545668212737454102048720488573721079275975432193251033302643663996903205417587844049069732522418064743076659716821764761245027660930841442394449280836236640971333274388860588614705229474917299271621663333618624945151833630141685920570664140329690014867961340286094893621199496)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [2476162995254988474420257283594,1862084279737208899713297309238,658865095573719212306296994030896693796408,20771534832029731627527569276624442,170161468306633891232992272972762734139,2139382853850444941243904974402,20771534851374907582130056791613004,170160413363811540364402269794306055757,2535528504486444453575875583566,309521022099644417903320657,17525824338742845138919611322621523,5983509158407432074931430573523271460432996901912605515395,20284588605422479766244762825154181,49014577539661924222023390068913174476197858090883888699301576,309521022099644417903713994,20771604159091850724716283287854795,170160981271278016495393566037111693008,2060182498991701489093278457553,162184964378315538614845519551117319903,49013890966692378035909068744121074765836142491460745272909561,401547305063208188231475443229417212352837190147946656658830286618,302264220284781501362626331,34536322565478410051356,401521794799131987882709579372237822830227802804500678607013830473,1393960089749139348447429909468759630766000,401546702461441591110122114989644819260243119916572317128092442604,170160169955086829800010488546048106477,579267023505434672583968852039792000762016844211822814099705192438,309521022117588447668396023,177062615321445538103321123675441483446791809953411443168170663590929162659908807280844799]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 113549556048018483574901714355302231091453408369297649290635571891446528004734373144969093651803997073158388959415475398262146812996472850058209690140326102637686327275807605428092476395134256521919004608798060771935782454554231175727860373141108568187970769304818856921848654076334524119220936214665779475702487223446936257744337581276167469153217466541767788683849814590857261699937868776062476332495329532096882828803999173057803433488249389566543903986549988530719474611166425958032503440785364548472629100845748444438537254269475525476398452974793471600811446144483794859432778879348278575611409415569584494560075628496401237135249218260216896412548993427941299039388608120937395024894415862199684152485081831116089665714812998763752587383681025331706247070409776061934558552355021852044840521560548096363101225730729355451175843769573083906655907599051160376248961781387020092608336000264283733459962634413155537796247700003194728714881234620948786144737700961668243247773191502274888075306200538213802111285544109658847776866437215616033124222069519821143293973180099044136703789403041054487130154184905046548572192270664974717758171439640873221186620174795088640800777509787436545446832002743346864616272688348618407810102457270245677491283980864889461188303770301860847885256761220457104943647842503738291851417418518349959742818915849501300975254107633538338257024728088907526741770296454224854664724088468986895667612290121102310647647493075682990654570911943972643942623273728887109489892417209510570614714648416883641486105929206142150170181065695690496030133665301135141980581544765410383574201614110193368183920433468972610050043641545324494323258273802820900534444702542714089403035699854618287942851028877561835296303316146584483338345783744551027897879409876995020659252932888190222614066014704623847158373924333660812589786754204395699991622352198449860183315305076438941938440022272507533504349389472102271702657610126181369663577812095176117718760192405209605138922366308370201269799848201209903017816399148163399414894674894398956548101701935521176594557614120055293555275248330241320450750351613901444368478052495683392615227162350498641238330605944368289057815244523971105705104518922859089309290978040368108616220350658634035373963353543500454819195859109287135952779549883575880326098009043832632748813423706853616259757231601703121664601095829509814374298541144585675015735491582619240003059373004845831454986382092001913625446379902063431602345685715359643121727889690293947896795836772782883923391171792837189402257939261861434166633895081975742643481650441961419455063229617629547030082762166456797678375109949015191461792508664256622619874777484726598629150148816331398140133211939286639201579127129848857877987592127411488541209113166665407920254621596211333507499488937991252356059108417964459535070986752713784344330804)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [5983140987144887266795479457146907744028459101164551692403,3723878398533368261188450541684,3783299521305050712449117708405,85080896363042316620249683705732292726,116931014958897164518814510978198365120999638196350,10593375516128690889891525117807000233590107855626758545543,28041825482103433355402,187505673925474671994757656846855187651272454871957077430669699315024394722829924688879767,309521021829217316310245538,35049202243182610560976807781359808,1808324166798324181334552119601285405096590363380592135100434725757620236153151684,3387157494051966750932156604617,6277832145681129781670264218378179479179795359123964453072,236630168396481928783017369501388398804,288960574339203587943063766,11419342834629717435670828586998769538481217755,16714448743360997212434284463808732,49013890966690916489572242799398405058164855516686366382645469,49013890966690916489572238811714417703417236805265185541611743,49013890966690916489506899944886443007849927050960783890604256,49014381380232693388249510231283730849753308113723297095639265,5983140987144887266785510247178520874981680548212449108194,49015950883148174139584897854095409663730482966530569346900195,49015950901107106259107032912982288888148168712062668434989284,5983428331886033484997715325986166307083429601365652037861,5983140987144887266795479943934641751982832318097775550694,5983140987144887266795479457107282781848582532752463782119,49015950712538319004124614794670057031762468383975628010053864,49015950655666540058440479147849461528264200496478164015538413,4305962470803562735,4305953665045815536,401529026927607427840240475164583855873739775912823381836555247857,2972677039846908146,401529026927691238017365442502152932446792459538215616728652734707,37783165745836175876340,295005056800081646619353333,295009778283799621041971448,295012141034357511824367865,3289424518864399321229779270666561933827327316697193874597138871247098,36012007788691680157947,3329954954875076582183413430416097726476430213011429839110377186681084,34682941583427567247613,401547305063208189693021763726460620763120858863446993385130451198,3723869933544035896539967447295,3723869932510856096626624880896,3723874771755909417295556698369,454574852319145377717313794,2416637897188451127073810571524,28272842512002338375235584088440620597184392812597205598416162240489218312,3387150241382510804090403119369,302267466641313578116735242,297431761831604795537121547,265991426614281858456248588,261150114426746624975331597,253904972629681872006570254,253896560373899528607064335,227304325025471571130573072,3451274711862995031095439894644437671524195028168345357322204762759442,268403669200385184256385299,41965907110984210359642606750338291859395620155007591030227376623063294228,41965907110984210237042963481067183190727857982982856340728246848375120149,309521315283707463119888662,372367009952535209028411671,222465965307826231103480088,30506893262560674916357562076782873,30506893262559936812398633757204762,25962752021863252465041163682636059,35340230619704345119592986383342981482425869308919551942013287956595499292,2535598632217677814875058528541,30506011840789780482614443030929694,3525783811222792113375952396575,19797771083476427995244874611613984,30507051718885260921359753093505313,3451278016533289924111752554187498891015920903800381472805448491098402,27586226269960476249268330095599907,2070083603224962338983527735588,2139414281789306021509197717797,249912469606897050685688579613483786534,233961733657485314798778250794781139239,148219307371725043276553138052153434408,27748544975167638985794910595899689,20771386279225018552927245278470444,28884458940920835214720812751184173,249923746626636680276862799100389777710,80427462463834197409779274455895793967,691530872677321210459296418401600739631408,126291588978356365786490441421923311921,166828499292906827820281540474875928882,79290746047453670875028258608245027209988977254707,14814362201448897092842027073485051262054146774263378536460179729443548930514671001908,49014675619376539638910325668953864468182960650570272860168502,5983149968438180913683039893498215745775720893045224399159,3289416298372751368390053046349844175037909090987792579696143076843846,3289376805057387416694858071747599989378476716947160987259666513944906,401528423614762899757382331046731041523228624031197909264376160588,295005646213179892297687377,401546503825718071328141212975984756366835365507072711568841138517,81484336727838340255549622765558473098582772834668,4278468282136083506145896522093,114094039406,111947932015,873017064448368,295010368579662763821949297,295010665294831615060238706,49016612717688360531599854289122328855342117543736072527307124,1584749439177856331954713944439,3370394880698893182521608361320687239100943619793453561610152255316345,222464193483615634893595003,286547592640418585009414525,1238086335987229891461845377407,3763566225299019050816625336707,80427462354883383366159960084698915204,144231542195280534838370856366919704966,1808405583111338781916171815369778831228716664515630051972939124087550517151162760,170160981271255042772750129798134522250,615302306143272260712157404348997725381003,249919852403992776204319985693585367437,730410297927944982457736589879859802166695298937414031,85080409585228759254800867345931854225,19229903342308632714966078421950866,220742696142398243877912730798144828879194231985328947374092355130519627915668,220752634994156697666100032305171472348342881534043763508811296485864823218582,1808300642996328469107009906316857348081495597322238797937346979960320039202218392,11419097784793466888600653375239019559299604890,295005056259649692946293148,2416681417779997295628741403044,295010369642650810051092904,309521317301386068491067817,2535528504485291532071268737450,26946089438879520322935534020559833799929961045089458650632704567218954670,2535528504485832034396907987375,20771604154251276929176833787716019,223678138060719571755393460,2535596210826101321869578101173,282920816586862700989276598,162183340676215143111669282402397381058,28272842357305222691033960389516557024444716519511249214671665315625198022,33945450215193973842375,28272842505412082479688232634717433669910685458605228443171545452824912330,406488641609074375974107542219872093960066744860872244673900601804,4129922732009881355041239884237,10883961595051727739977363527047369148730073550,696982702843496172789981111226475985134033,525619979149779,411419731203118515518074622108769375190213762094695105998269243870,20771663611648759716404789316116959,34536322565475725697505,295010369642523277441130979,309521022099574049157308901,20771623995146403237001118296859111,3377253973737683715317146903016,8337542079242281726000874719625778218821775404667811553772,15255103678543313638742456420062008920461074925,309521021252760979771417070,2139382853850444941245515850223,2198811229291168968606778941936,295005056475738919154770418,36012007784290412421620,162180744805114668380779995450946642424,2436534405707068896059181261306,3179184777706134166669339156987,1808325070098832131036715407543840565681957754158277930805197631763840802507350525,295012731402225464567685631]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 78829867317198559479691003087344031287632668343999088524790100944173032235043655536046682948581734057335955236046344686368145717270833191294634639894905380880343674818866748504919519828677489631992242985297348414231923717182431100380322784981834521326853652526785159557660262121672754170289812207940651719272812595361623193133105219050085875799403960715204126105235330131726523319839611152192948898863312309142031545675657959442328403532378996225943851312597193957030792516694342939185527304944066158139774403000614095731749568843803271921080643796675075200637632680696945696622816566656583945682538987991149637730657618966093552664687794945859015782637385580316307533961820129317558317513750598839551387143173146739481290292259771438347763976902663914262246606297975951954069673130382774435939570006249723874131019150000633392404347892318316467734197671035439796101497809728030398434768601800997555024590140293087267142975901052387022675300844109941678845246016264727302024939675238806296847665765691273747515581102258362930746774582231984825452072914439285677082458733324023332508708128018239528979383107267499467860918744151568879398496754794656588396730175643457599826677119120492977656179792295683771103524476242801007334665264139308104882693863639279027340783086094330366901789103378594766619533257915384187819648636968972888960072331656807238126695408520685581695401977525352922865646370009794881344071809556476009557030491003436924691619829717642197141727356894571086791310873224075871405734879998699000075289869968991920686964768213613605007123597110989925260698511509440596150513972839351713313184745487837803992066806553346984201889774092108203931148172389511242897345521910097020684740312676388700058595236244198935515266438840385043644733954563093499573079298057424797248567840082251413530641990166031064064592035289466308201272417940137229044638844589189464625186944759985045709134652223020166922820023821087112966755936721720520152982348826337082374265847979859105165482767533584812305004894683590011808754204565204857468528474571740668654202379310672216287316015505465621542308596529732973861350315010603483795999284874380310702643019201307778376130246460644501754517148108689146796393422962296470354420846006774593052358572442752990741167089263885540113434807294032745317815134424648799366624627925442193460357754924101627350259988937328204876321259737690460754799189472307534970807081899981135913942147099149240929666534183121377146904158407835836295117347084460437009359384307735344784947258318758838546229710759944666855605349641936090265657705105857020655478672390081627804247573929433457451398448174266556717577074992369566313747461922973125782915765113652799450914030116133198540429795171648364592283290999803281440652324795316843735605740720025716912612245855766298977300582672467879859965349266604842786160055480626423248731273323895821608408799645968958650958326056076316230496263892711183079132550056921903001492017719415266007175144766830063256717767019414336312412292537365964584164890780831966929681027838532804461881775725537952654359320583235430824597032829971644704137166093821394835099677914289206269655267558142542502549065746284413067718372164665387672799902037836660005453621513593248403995947976113218946734588392525659043854750599821654211825775538226011314917966071787664080199351359465007490170408937177195247036610403523957716568127280387479498320043155705964736775826258925908)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2198845085706867772596064838147,253896265442083553451729412,295010368489570968790262277,2198847497065253061516075753990,2139382852078620761445294957064,22728766788543378645514,1822429098544362923278727668235,3464754674750737465449720984513171910860495773669997067248641603953164,2416724938961929592845931700750,2416686261009979848927722758671,230931693194456982004687376,2139382849865011472601759638036,261155133310233358740513301,5983149968438180924574734172158779465156178936165723955742,30911590679201966299842673493467705,49013890966693108965139150270905825517860822929823686983836376,2476109800747425235229465273150,23071001470911327387224168139488812647247708725427496670425024280520683866140558123842,24990275915937265271761032919573316,49013890966692378035909074061033018280537749450083347697132451,401546502403439496977468757717707176190898191335465488740371293093,730408831430733808152370316262842593427970790015525800,649561485373487821253905292864019037242054273976034219,66716287427713362463409028285851360250218142760003874391366869840616552026866744736992656949545952195,546548028798062098380218507937368176043868360448482212424074794257537129455163315568098419734811540349913,1353211751352737221910834795120300627822603771357037171442142875813675975856076722982131006211488140789083097038836378502182534800383]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2465877755814258199235187294116659464590598672050197178567051182125657508826426616109312769421562405933521814727452559819097069880613604782327213559985539844957227775062104644134409372426185800927324728944041645899203279892424371469391985211587073066395472841905449605629814173260584825765586646155473641864149095818063693176156646921349454781183949829325018060281754130521999179362638838529784711632317060568456944610743867741882273217379135144956928114375273835069521743880429325709264289135838365370269216609568171079473749306481232372029460737962841934149526001601285255259481274531528852571226868834313445781638463997313212803397419060086247035144465004294334709702344581925671729034438995621606884659598563212189816385529199396737824760075975364752927867590071070814987053591441723273613320373015844575046587085545605739971158199126677443176959780307447092747512860941610292323161579147312093025267128280825805146805243485476415396274364171688686363115007303278804354472339020002193488226060619474287153104030681908539736491406561965408466879042928728852774189946706610692425654673209792893478272630444807211096193868379098301707275139793424694515785078259570455357841023058883686996789164393127449025175761881031732199226848394692314022753811041498755921649288708531508622816058037900773899568326680931228314051699839747900048086059181643457153727000483798665189874658610713357510897616340656631749183528983313134286645028684510639673151490384095435276294588498210136756058058225721537815003773458108991224967445641735512893346254980357372923227381752493252490085577692255349804928925134361798315457457557947195343743386893354949258579235355948827426168937899354529099148438289873027252309498044097470557454887224777290962184315585752282058988182796994115772208391807290847815896584322497173867902072990268032828869773631253202534352714990559917264163008726607257604350316362708823669917455961983266102747703942485639371256519510200532413882568711382778795542565576205050319238090482313212857090162401357650947273225386399987854992491439591648869273454291395590855503075823576028436178271209160891317174954457574723793229188525906770351433226501787285114451629593345401894253837265140391441773358245929694711611636972097551789754134050638366688714066020179618256806907586803886058781222063808088868381247181765096075093045014398965671487717991468376806737513461942082008531431410864738382316695369092546180147000708702713805287159342775066701715782501770517480435065926740978301116210919739985742592945949046081879578233424742579836059980254235193115511193686088169065960702812893275555676668677895306270152480686740631810979229108879691069845786223461000828291074063825040133302374793605634940195112737414144762012415888636610716738624864852630374036035407655408658378068367448875004922217167180990315645754631844867933956244160416589935497067731612038169700398)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [7847317132555608342754781127698286363026113341847342867491,1808325070098832131036715407543840565681946862464080469204535057968788865363895430,5983140987145065678211554782795817352350755954278296347933,49014675631350988285789123001265886893532364019023683550078247,2079890907516752658652922155052708043515243,5709606065818417434160989838867053028926088646,2416724943979443842336330507730,1808325071645133357040987600250482675970387052519898525142391545861913628800869879,85077488393303639970873769544018355707,2535603467921640882106425828861,2416747922426147178689943070207]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1417864577895671145124238367147815511517325190646500576059309327558466121535471610840691464400061921093474669081840406478089526871103781790779230592047227062227139390435363706656540319397322800618003794156461509704141164082846073674591896758412482208278458136731923055607709508947609497856426294197106115065128056711112588092746328300769573059476031929239614466715403263695124472813218460417378361694364653559371578571871317759926552445539669890973578537591087506194321109271600784333437078108705209422977197529885983778407731574502245862079419466817071895215363899959822830489381866104761954769360639833660285388994003511152783207010180748593468831491252698847108601345932699450398087681687566824716488293884141574687751030934008070065884446781754974699917601780287995531417619860443184937107378370294714192334837273358927187790679616623324047872355867039996986723933355227733759282002941303405959816581592414737564836317834680229920336234822632516812598905499704158685541391407511993167002305730153007704880370379057271069737732245100345084394127885342741179152242973982562120734364234381445772289557026352481807172139728067611507276101088916877133831671085331436924215674751987274164154500856279460891619549556480376453037809364408929967648897858527097109516359861288957719375331964252330009089823897163470873458726730684795613973128703165976305297687969977325844225493052477399377007995091472198195858838114429839882445288319883305380046546222216630653633191516254961833434496734922392128687972384382451621179868091193876118963741326669612649721623777697952296231523244623306435656594692404639108067092561462216534097786357757309017761529156709013581822643923981213291569067711809838016440270616389779266897167109830667410370588376506902803852548501155488781776139649982041225226150068113782778914670391295566025300441748722185286820087160875905116884390776556603072730470907945411758174310671722835629610613619164773619464390392839170525131752695402338829485167437520457028304090102350182474465065499868345819203087800861168308899523675818062277281225276920780173770090011589119781522381752355822768468041979822155595465151872852463184434822396474622901226410073574770865160176830904255957624099553655573114505327398596766722056975781972526327188601693481694144347533044773783529400260708497835743932142671804778818345567592374434557680393227303929535658596275476016762785006805120752685924788610089442892257146330808070877899697062960656986003211949050587326426175306402699203109447784086294419322151134007761937591835945519528807844650814194464423440189328444743324140695638288686156442323492567162041176548420431499755111824469502375029412825193244067607212836647753956647992709671659449640027073075259061992605783377698308371532804281859204852200585340134892217556320309796231505536090920)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2282714417889179326225331893034082753514719762442683338352803907063028752993904155,170161468306621801532326334147916162750,401522598390777706255988991002777247948532943178745901936747374328,294995610878112840958043964,26946102932016287632434892230310453763327199334858881106696962521335752593,26946129900195098129595092360138259059973854392088736639721399594736838558,26946129900195901108203680078377374532384924084093646939664068376627668940,251480184870600885228038093,121354641293417342676936943699918131841834434644907911812195116703681174604757555711469537,220742806570346370527425146158161248656153039822164882090118315989371241785339,85374861400480565531236355649559113250278832154209013373822975]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 638377949387534550765313343525413007778258436435736210839451214824016869283909303571371667396182157574210311891980240366189358031098005939222086728306794531460767819476032442238822080301486101870791599273257190481705194045268355976556752723621968328987130826196706447858111471495352689754760307069037697667465579643353825615780093631962475606960661044950380443534971699850019218452862973296899139503942623391587415568308159027802442394067346915226713355444513154990535033140496861710232303116188770026856346538719570603399797356586141933051886376474637540266431924387329073404161234875706248438888194875385928548718000986521077420179199153640852006397752375277681690088278260945847219083781032384004739022807101934238601064337559469426923940508469394599129904933933586235354714537854379410989853695473467802888404236740509636048813381586209291600668887723464894401124911880050380942392122102615795443395970162946728923650194261551915812076449798425225780686267406232247183976125760811902641707329966367273341889551727146605140836946653239679811888130390100465352737306125847844454446902428867550683370017445735246992931691342688234205396287701531870169895729827555740755004689084557938424616584990617677705156824210564660505235039577736953432574793779538397014760883748747714216470848829283685132155210289310663179922839159945263442077690834083434426875886170734704313984483842181475657455120579648707407870955796254757767555150329125310020367121638105385318226353236199860697982360030973863641241313145694568379872805125300517083765064422982744507967178400475420555309010943234930590638551363734602283100564787122112654901133158546754971289454155429243596054222572986281321883007409323497110796964860020463238338601878944174077327965294513571326457301559446900456492302463941100853226748178473605176825342281618189061557566167442325023689852579438800348679503030110511238260079639647899124060839330750691089345361316235784317006499617262987932531462959861082000735317924046596645707276690489704126641468924750599412104642139479631967714185893134149693068946540467034354323160098886718516724128895975727635289470776637030741475968050435715339407773222920244342870847925556253604472081957225181257139252943189254264040357726245068248018702525952960125793919806690013187242687316900818726904571660833521219945530641344614115958152489544486556822776975207166100853000182286449121525634809808071906227743870381364513676487305156313780531032049110612687625788341640805904019601346113317457942588657257245924187647926086511934078655755205194407183895926784244874364685987795003340096881552518285774471093958549437771038827840511699655127031274123422867324693784590989313178155515933141921435211307724975861080025834267657392265314369794644979672851514875152342990628)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [250566617455508897958688523288610400313,30992789678531565876339506784626749,249912469606897050685832703600873990224,14814458536848087463221897032519387948038942875789854330602965463185629880745399052410,3050424501787622185336264353992,49013890966690916489594012230493595566737444163174098035435820,3050435389646270299072333769073,49014675619376539638910313039665173080606860102282156236237269,28272842459337554120959590946271640551594836567581208569607522075036248535,5040518369665793692715454110888896775879977437,49014553019733270367801644371903001055872170603152381548063205,30992789678531565876414277333510630,1808381165175203618746494308591497323497490671200672152026571689011038202366159338,3289475529304809023084712290295701862573961370598620712856607034337771,1434194688537753463876888714941636648754679557216562080188546913887266341028597679495787473401,1127118226014706840319046642781050823928319]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 236243237381064343082697305645199134700960126983284825854727636584948326290705815434280982665145815488023737129638414821480607803009720594694077777389951925164595151843817568655453915892216306478179738256980698162242436514534220898412051402894449123984578890293460528952475779473525377672408102942435073884162333752458152419181083493244799357036160582881249593256518489340962462679042138655290602811046876325722963953490652640685203965027455568291578577798152730728179748735380697360545687198234004761202559741601274293149439154571078103089057302755526377513336448296824086772062600590850220846306120568000656981730667561927267807265255940059468764213494176204743543280863641348708295371082483310862983311112479006611970309885375741560514655263101726958460322697747346519751808841994951611806426207944022542796262316898628424305624910733152657553175876705655506176678222465532516025352540264750674828670453604260161302444630883461310211766936893912025519754761813548198533692340272168093843681919205992381273822725843233245949561068353071410676988857843213047387670838047081483743643142142894814836224724250596006533057127907885848655864920292734301996674437866870847264480734872963912059741561498829611833779363526595645089493088210039103108520697706787393077579054740804777025720641630341750076468338614885212220596921228083659180076777433430678543953379755731935066252260703754422065515880940682569827735979920261400763467597159935563840926517247338332166932178316602160997568505390044994530239453581360899116765193712604124336706272223198649381945914383707715470803230541472217645485851379506433459994943113030614702329023508761768654147203260246320939021927108767365326087934313788964580160112050998651434763564475310496770519224784273902326839490497949686522082332083134296936716753207359940763671940534110835725402371008122263617107826085263464091087723589461279533473961099062328063266576068796701991940556440912640354655485029422035072331602440239501298132448394417556038655707110975707737136186038080686612494762585042566488282587666751405020453688818539926891323957685443420339907533656730184266099921494391465457400236265372115349860013723439285816148261777683395603873789435493932908758165303867316822893277410589635643062143181588626956722848833254494848722946074155328258824041566089426690570696744304526607051463661442847496885534992393458261100880774991883589405383481629348650319679125244466006068941929101224525798775874222722819601112376251326365953915202001920162862960131842193386499064051191147450128449390201974662138864858632175906749356534736858503252921323856825453015550697454144099528766861363837399672170967919359732715286051179450463929082157976355111255014611460063647657389265630676394324412869019968616211981477186152276752365389249927579662870807791204004675364)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [5983140987144887266783515999407892365278871195612338088693,401547307392616379047440734195969968268572248553277350408249043705,1881862310573575060661037984506,49014675631350988285789123001265886893532364019023683550079739,279811905220483191107787495941193788176,1047158848166533835383906445134756871281934798725414636476120493599419085597161723154059651960,49014675700193561410623974060332257253800159376896730054421401,401528222673932612721953349763128050595107242555228470435605801968,2461438425889780403768334968455035443083544443425852153299026838432009147065137435106740956654332374056893069577664228348,2270488912510313231210575939934550055873535]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 5243722192102864615691288128901326156644775840937743615183737936120516121549423588998883757541773633843958828226178423724715198940954460744023504371236442287169576686541204323870760299195541320796845954112386910714214135795011738832668828370586207726627354500791225564836826046407602517345476016953004669876392146528378597997543615504106144351551444578781068787045325569292930496526269085618314897139836471822802064282942565045115247704687517785965798257855789027446086434646650046759569564888866787377169904788570551594242335283981237316121776470014252214946612937702944566267915700514745769444887291634197782718760384579125339906555209669232711950970506826935133433393577075865197545154132225461432322465946285129476083882885045594177959866336779588154570729457387625434419745518448273317008433876385872065315268095181787201882981852324129407463022417332125783077793759648907361195631794216098254486601816489142080821901960162882746125249533348757719627536215392434548909689891553945172631474246132380959809884109393444185012151578319868310766714662476872231651935568261223112959158206793860634245982670062579137842991501459064396720672427117130376941543411738128910749822323667767645625658358838892437607849233322332760870597307093549266070427683920167259680689119319717878656811234701706053948717586117058390118448138197690429624143471451381337805917815905907033401991202461984869692585803562555318667184055201647692756130161153365769733976090914660860981287719808306798578328025390151664444885709351652805714903623608211622131026761069283340266918518809794086375351133764118508473151559179719922336484298439806378586419716725784932336502367847602367466962120070414571453321855961475369644981580638820496461016055379717939234515159154739465567130451081131398774528182885810517420362611160549528683501601796977353822621681977636734051384714250317150312189717312702791611563217116685583625317457059692349543455187974621776809493368867793334507354654586224652522580743862964159268870129445847681131901500255110521408169936480090963900376628819632486495707028817934860224314578149028414936768640604709586161374801804110333318549842912479507020819351260888722131602220351465332011504737897901072909277272499671895995009157710530833806859981191919319487109084201085560309501178405465702759003738963450503506128473591927567357891262678463448040072265816068986967949457889449521360123459868750661319374728488777212629089048862094720160170220288786889654498495074845356089237208046131018779013258915691804367867826766561507003105336178216285434005088887590104463002580020005308945388208381158784039865338383723134882614488564207447754938756628462986953953441309298017077733378000439161119453145485021423835742816580109086764189377772124204973021329785357001917)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [162181718717335022909498356244168731746,5983236769943425248890419072224752573316267086935396347150,5983140987144887266791491773119928034525091074345013505298,3289366926607289643125405293870962198278719528237773193433714442530182,1922069673816751654424236044040560577015185,300475923684751558419251366508768780789437669141353818172424788976373311041225846747337715585239405686796749090483623,14813798974250847659622706134569954108283938812945112079302296876467918152524242251194,1419776133882465429287467774672228911939559704131864902718470977358963959953020406400378073156449989956787343047729231944161700244987,60467321753385274959361517402225878345662093383399197363334655]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1566993485293881746215534323693570034212361251585158595073463634208002796648571629090290839513755944286590068201394609217566986221458477451480645336365622119623542491981811317603003289174582096207981164904622998439031776345799351671576308993926209046660184204900942492815334554609592549093354611287812182366442931161151343112157610361913909908816801540295957236504655061361523565954420541400715780555847146678588746365869718299295890671865389580752332331913010441686714533510947964667067742033114566716060617741211057353603727841926960214841499483724537799380173026186073495693551327619602942731308343537846805336202417418396102411678738220333859074091597663139482477860532458537046145594649705963920497381150006342874110621561801030653504039273946873144888302939558022315648536594880911115800944767395659321309073546416548523827994423542990771889407465791732363826610025935369500938110697440866380319772603739530069076648004155475648515170381097285440728729192925808404053833495293132351643414436622547395234309838610499491664374321746093191777475007456081549357311587733383270896431179006838052326752374125990957030635044278437249334380716418936588548660642642969172105937232725313252786633193294862079698694826683031678258807837062225113821368660094847677675697835301249712049824774022148924449517923899827352380957280641503079956525533551865478436696077877214735781124721712987813187945439999048667040154023602588663449421522156729233188203510129318964023551098132086037631492581265514977726977972537510809304749842437008022679475275616306975247290224572158931387366833276422295012116148409732589375110101640647878018742088755078164294260660035505654202777428594704138441593108202678675348850479031958204146191893380486164277381262229507743466808813661516132736811207687054056770840317198251542156234702026291082749412679270058400827692970500859330803571035459183844170005861485349827814293474556053115731159824552225871798741642751189141382171256174778575300639180076984123709469519008788379460541114563057220529517393677237207668724528112434518120520935569392185264314832128988714353402486938038047360080957829095316712308409991951815060956302261002428811362588707844731861892940220504965052641653701292327400652244812445580968820921691744933772479469155552615759435215540365545197622202520041328179240924540670628897396331535485713695483010842336516061312313545140570174449029710557644214122418346196748750155065934431392676743649204164467882473440398079997044043787463345577038473556717879975253247105701050823261620481018868929674174463431467657814830989681361376262698871647904947726776936457055740013741560124109679988125663533950371872637579859647877035408223370137994882868751038322720975182688277943933433014922753418090123366217665446572190948290356051055997)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [309517479982376745077567075,461828406732355221535452852,5983221804166658980444536666492065558578145810186156273427,1303859203050300180961729417638305608530346771413403148869035743278364974164394444857574321943,5983242756254131756268772034517827379211515597635092377462,289507169236617995219705744453441830586476742213277469924020766463946859376503,27610301825936468842999156661926523152629025846620806917777055951085957023,5983140987144887266788168703130465744842831556694312644597,66718490327322949627154185399763753018371290856488385946967879292489506322897406466473314543112187903]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 23129874421059168797101767804235539979692608501039636846442327715375462739995223334864411382079164816326985609352102262554183086635870895141953914543906286112898536865344906416125187798895762247305030693691305086060419366919705835593684482208490338897713413127897849117438626210599613028109760520625900814925022111363161106150056624683872355155366111637248957064151233208876921429159251067282321267975267153678760798365828939483670738213350507639261947529074780409469270693668258996381408423969122959067051871906468600852656665763151923656322486431887657699742774224221305483346262459376303648764717412330372092705402763125405890662171423510640818687661682052271455594719601997795270484432225355566825158181768470302935425337461217587857555832721190458289150181744100346582715806515485840933265129482328802188441240560018744048695521305020531080430450589019560276322128842341959107403317365098873884222434899486091291814373418848736467708517839447922092489934533472460247513480507235376313917677596224753029312313900086960344785070300882745488713792859571369079213999011454137221768795627769026262349347732414745496420698255618366354950717426344408379063345057861101342980649109932789081235672677904817062529804290170612708977798049794557867907269576838710338362126433678803182829483820941680464530772160170846836264094369338246639608853039302157429556310806214141392528945549623772888042235257598614876363946233703787176452155662167567723179747230073418924445731271085325495496591409514467244068833599922538461579455212076843308926549521686950544131267491989594961113342806500209253752645717196731985874274471922534372007725268796972734762644733391989291790348948610123815158752288378173293243945734880502045979483021294874833371614367041692403403226528595671039366845839930980684659424824786345879499467465720944352915499074844193003912408883092066489150850615491224395296298632083020985672990514679861343102529419720452384411878192067466855345935397856696273973331521587962139943418915822929945344328003788726607268098546595028312063965244626889151281264846858451760134566944159286109312930960645923128217890062775600173598188580219734375950518375667968428103393419524822498903965214684451910029204668551987723112396910577676356080952416458223383908303887710448458551598936152593321803450556313348349849442191073451878423875659462917857878686786708680483748048293213830006361827230794059397372949540113373123036673014800241447070892926690929082228001228657608940943182681360534158337992852688229935380299661966880236550287554301848592372727159602874652879082723888312257983501553823527451169698059094183907167454466294509648216094596823637299605446512129539099513000877976451419619798453845524367842599413631868740182923381126603130291587866290117477174107829560947878119846502517)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [730363890032334871433534667896471235995940562527219765,696978712888096850104320545397048075120704,220742806597314544717362412935492511244115284585682975713157964560713375707259,295005056259504555800031356,220742806192864334068825837675726874456438599901924209248496954452156281417953,401528826060351895466768248305924208657905787217586604378788360443,2416681420879356674526025773344,19797493822388461071114506871927074,401528825349273964504995818027651188060162326018491651685596950876,26946143327506660949924430569604888299507428944931320122127862361265172838,14814480822302910250702568546339446250043985833133597474103377284165789018765958214031,3289376799835500825894032320344697381187798950789764709460723267432876,994147168061790209122974162910243063213671261087545658004880179430250093842659125828247515573,3289416298373315362666955932493990163544103192627455586407836756898238,3289376799834838772854236025477127173014293842856651131534830704161243,66716487676497979866574397777307657902401495256874569567190686112213858812840982568254707421570822655]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 30112346085396362279106761319046900096789815034233989506799512552599035330940040058260503192031445902127817810027721339503821279099855220705011879027392598996282653330664885075184398944022141409146725704475571601510280215789000572237689894529448897459752892440315067363546025501876331816496638548812959319720231047019175815778066613900069994326761631353147139796255492570115318047958033830783932733939369031812388008739550717571140360048478002835372570215482669910405915560933211283700754583257106915640841857308870636621678877705086265836866986940227887818681454021630511100454052671255046097665946171119096372951956386317399447470146539781919816611666589520142561845995406176330305247760085139624992396743615289856697859763017548708529355756067503055539818286375502685289615278687524751496948447700625265984621198214374340912383088285305048587749621829369181918179676571269899334088452622373486097859851277404372938535203487124668414919694389913301569982080853230877444175298894310292136677530836273377632771524916330105606198719211396182697005128491344914967877276658649479552161183033737359408637433818416354312566753496460788912889490088029664638659741709258424177783145020751787029801829535295159757278990157471646982884723655760986824828499046787794263128410013230034776489103610033168574253404143566561849910658397945239481275480200143844939313450548642979374684910795908576370661283849705195242842471216807383405087296107496621830827044313067776074248517099023667940806409790746072098134828557360405926821829120713550710029426052029938817553172740129037943927189890201782297272857667032491071435304255447597717392318285254251030557899018651263367698254063115946663344045984257102857056043230227404397647239922241510309114272628717631993622437938513060306139080413214501055471537457280720731908911976908750921565855411779542603258644397770719124833214858322313745512432545844557083148027844140706234018394726298529101720150357624915659294968727121139228840018331513345225055732301104878907507854192018608289659531201096313859981287654803339557798186680379335413596661165830448757933699895581985608879467662957868520420109742559371670754396912042623570439429933049002245852029233596932582109539896222087787948012661472764559652867771586952504900005125235097028214626035340800222935935493720490551023467196044481097242717265245240006648196121617412509652591593998709727463733412247213570890894325546003329519036293290926288445566556898034992923096948818090452569463318797740472794460006471480808064513258800167398635043399116166585305988247429410893543436244874953293618845544496172330983985816636698280717091055849960952061488123954269157374997688722931082462496894086109773197187401864150682967868340087471697266787547614034448292253386203055125635618363233796655793975178846542783308623131804082938017360877385)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [127826885556299370089302617945823967914937639221218259623082770840882817612396598153867791,5983140987145199482682745966534666566365171881673941480146,49014749274945299739557621143395293155655415977688570716648262,401528825349273964504906615046857065567596183145401058239573029765,3316474968081997424866744902856184182617097233968144616752584774022029,3289324142082066450001165817089746004698951993065254607702866171950044,696982703249649478249851419846925911847904,1808325070982255661779398605176835443190528778261470178038836652891781741592867839]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 1402041625435961631057025081274029347506077778258038615908613382518798558735896799650586168566461029718671614558816897962782572404583692340860111475882741152394421719549622398264780521142484426952921651941195033849386628559950787849050002094804736187865760010406800644444658015279120091153996471567614450784332299053810681900869400696831635066374324609783650073944728537008004443366067923734867480973937554686157314218213810755456466765314689613321869602948723899620113112155625609063728273753919985880305682177098779504690589701713687562205265186801028424672382488946999899798908445035675416747772884572638069828512719948825922227770279495153567382353072919953970646318381766953538971718080694047741330871894330532190098318128846755116620269151725889450481189099341691552297152232667063379196994565096307001494921696984229666155393262794441463244125186153343604752274373634233050860750282674395705368469804035906190349853057857260103103562207446078085485406966742027049513996940585437565976854112727901569381149175204164374671475688628797854683743981565522730673502452415965610344611459381009622895402860810101015348761510144419253053773787203623656169023192352419899802119810972422307163575375937617154562906361066424870071152273129630872961778714283915555023539224026210879662914166402536780201983819831326540914841649808473950939861456555324128354661818381801611278524950890075702038871662342504941414011611495184881719481425346126424267510557683528010742763220892129522598272727362151015395692911960613811791742168719323925843206308784580980048588816013986388833764652289087682700874389670962494077307306505438226320329047403168030466950094361638480577249443194495429323465287971449648023509636938565928294268758404155401599577270751270395000771632188133321295549554564132521015346471376361458342227057474900016102043871039352986260836798590809343777840929519269303694998845143656624989462406578141504823995093998852091743422810070531583354636555682517898485580246034847123165131041336520346940849333847845401592054699825479746628070734507871862601241329799625281620414140730075647432758164308196194666657841489257889000183116833484168235364584572459754339283271464043479803161304514741421385337264172853189533330248923153998171498602000776548209033326121793549060719640235888066403343978883672650154137417975807844218679748843304215250027465338404656393544875990887523492764679456937779434435608788259695870993356978656777780249391431513134227078800853437410448390228262244920130697773702609524578752054672712238560694424595405539752848490203745371829199760927670383536149202903158777629853465455135437740960204939199300391107348306727711726246764283136006125441702623002742663159778085779174142816910739250919170259975046800979810845377761300616531529549880468718176329709475005844188415852)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [3783299521305104727055732307073,730363890032334871433534667896470940775977789136467165,162183422202011298793354463290598520083,36011359208764097852692,3289322491153970626784606857804083542021661662064057678202086784923026,26946143371936288358409550373599248271154651342332931840126111490813097471]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 55668249936803969978985319025338595857899431457654762546111459095696161020557352377384963471566708238268491109543504226384766724931152579027565029728948352645744261602767842056788573245908012462529836687842924903545542788852618093070400837190607441700281244443886728504566823795285531063286512350349992184628540336459131460069027769556382162508184439048991702210203143250167089307962153235336044325691736688358083847103513082329695215245718558707064613803271594643669249465765226744165576716024113679610109856871718463152777493469014152162750482246297016368919768182615164915717869761052770904269923152792204484354987810039737310570324478814376210439199322627174831163288168076784238810979517587950637648563532359826538988526081270154329077234998799223344413302520060917879398269196167699081105842263680654570247776756091379203430656666381241091619008169795963471866576519251093576392176776769644144023775837862050543558531338506917984282820381762720797254704254770702745406870650452430723378904652055293292809008230941168717148731694804573116918303414416791540272202879688376374923910466866080818667380127623865001281098725744475892081796785875032596950470311363648154563011612481530502857330129116112533445449032400922035982105780577068567077985231419927816839838197523659506724360760784225991005514101775625053216822291958579494766810774262924529591309204830790704109523326933817276897996185224096098833642477647661934483392789185807679812602685125080628245155223056597707313000119702279227262000213023969203805880424858760395011781667379177625800849714955127267303715945458442095687042453609431474055804596818407596200894588059107160596739150429016006690426898132068372224218190873736487591257210797043256588412049967123236071165962778412312872414056843631794349659715377159583489202584756353028219196384259772830051635068893618707313897783253373451269148837054386052783897330852408514340963086432677976310853917828082043495171828263945529718814890056277449930619086800586553533929414534768813636152108045090901757086604445341112212151821170078710841632165819238771644504961445874399879923533744460414990180547503462364979725827866511112245733515301093882209734841121112236305997680874582858713774437128965494897957808090190587141485165364249239350351235901023265047097796166714454777535722313197491178564592414188473694395130970299811597279030261538809918646227975521520776970768194534377517932600781686836869618898315345463487678639522605222874652192399349055666029942198704340937739714830778592920479547731398495072811560179671875273590353074648639411142714114404392053779635699547858232714430116768589657810402819856056647267194323817306636565423058492192515217475675400808538721480042941438578761585889974783125426821941494632016844953897389143123471037504059582531370190059559725658760531477)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [220752966830739247967882546754515313907122396994470027028007589851071309313544,28272842459337554120959590946271640551595810172770666048727519380988130833,231611899177464626732108230429270919188512329155081386357571844677933046855208,26946116411990223932144977390190083612746141848484992204091013358048933648,139266049354286372673973107716153448083487268932527300120569304761495905876029281071691540,49014749259979522973316398517634561034340198932481541524322139,401528825349273964504906615046858607080254543166512888841951672285,401528826060351895466679045325131627677998004365607841535143081950,401528826109391752774387488792598732546807898241407493445018351593,3289324136658527942002511384541512464352576142439709607845831851014126,1808325070982471341352735810295192779534216049086174186677707756389951359183648758,2416686253335701904917910091767,2476175084216883611518509676536,383168100681519850050425332350483424367896358936016895]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 15877382107526154172480203914791485416841949528415832626724404634102136090448413482629741406068574228096730489368224916281652995520962646663577658853629348403940590458018355275152656442464389818503481665100468780342092185677361255042441119769760396595627815572626451030530566522873720252121120674514858227933539587904611778090614428374493346568557244553198374726049372699902661583993597223083984490923743099994300459702377423681720349234686260374061175583001870965161810225831210507244718209447390299500438134166422284846962531744436320728090873445601998147504450810089085999783129795479553999350021900494290569879404948115777541287488028164838028446847437182671461567065175430438995056728537678565857001541934477899904659268426653531029043342166724862305248550175796431949145550144047720441637787042082915860432966615084284133265017068269523210343390713365874646478133287592590861190867954196957261769484020425615022153326885550037131529560958396159879577916899990526086957199324801452637907824617497464500217169683909231039478092160727288649290778440578823430564170148469197436237701124565352877227022720992471045526487937572688206737519568900000457458006968634671788527670040328159709340563813188287138709116568862568858031912204155090855842070347732095293270490366341087800895282012451421409843936243494643090503158660178972007021557678903527852702489801912585997225908830880426536750217227796201638469390535915767139131474915768596760959460689846870770313072541722537946145996320807157675087389553390772457549663835767124561878689902272034605170794450961970585013989727677668479453874180079932675002695464681632095774017328624763222213193631643343039468217308391015841382896059750010842670962686809261563477972923366330426799354317246334240197690462592454826383443210768042546632993396872747209774074521286854868067122949173440139390377687729686721312158553949766425544669680139017554983195143392328266427098291793795248553892329591045798815792797365454301963569125943482316857092613975334950182556205335586202220603629177618404120860474439701114071034745556087548129585998687653646322697142099807636477289150899177949823461593260186012407563249162397743475571222467542928680352126530468610096874171862824654396290111439827105923277383533289870820296498635179791923116455897419600190989364801194610913761951589883576878517561985792411234490409288137654307595248200652759441284396768972470686859223297017908478338082097274930736711661880796787599815270461864006756251914733483127765998968751864284308588485555467273979848546290860484697467270737723194179400699159282686164959523145360048757498736147737130176274950804468719386534588211983727623642868207540975947629251810599527462568127825348877741330562131777282047034615541231630509850433389901614470098672870524436693)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [5983245749409485037181205160664930481384995959931597388038,1808405583442609146334839989689249297557277392181533789935374741235637998544124185,401528826060432712488227746067716450127963139156452400719991044495,401528826060360876759749657527480902611065468413470272323638688162,401528826060351895466768248305925750170564147238698434981167004112,220752965981416995167026228156496406030667112224779831955612179442100181563892,36678878016219931449105305860678231811095694804210938348109775473224227145014620542098939813472325553188608571903]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 40106787931138425837238723968387489116972424915530413212440551123221985374742672032660770251757270004965774592527555707719757602625649321930955211238010608929385505931379364740576989134260780823554315127684071845563341912279948378980146005772975604308793666572065505423120127946345348613993354824212028261250247233590851906156621589725753515967174150740421654933408368522600788785788571002657798594184778583881714537201076481213269220794278897474138137875289212445015221329527579550772165914954491022892952714978042384321247078166797299097725094263586590612034783134226408278992061062924381160704264438973389641521305021709555301588358256929267307728391350271864145122293953099567850419489325905971172276648111756099200655352092715479328255883701697661499845574962397752663852140455007049695297334168711770790155350063222868468564811468692018471647237162788336956114486619690688975614780994853468586327487544978030150466322449576567267410816039047288976437794996102265323766403321879230243602374017835275177595689543245005591988183105812345551292113102143124125368855155349664305966430039188593936564281532266931203747166825397200905413827099156776915331041345260708967401410080546731184419860219491926802488013601546433966266721038183858493355421057687077352472398254905817181145881850862466351048705322355131528304341866370821888897879224519291690234352471960711310691793323962475499820901025099449824196838157473704995336888988457226104683612648772037454595048268007140158614936307423924576190518445130237241146598780341002152105671134805362100805820385682629799641681607754942374612815605301310557941706450402728748124671477557925339070088335311458014521860472721657921359474539230862936399651199477435879578042231527076100767159265854807086830958359335969405325092131945039642832084441394101113679488980518658311220672084592192680192472755209642454326681841676188891430486057066316255377396953061039188533827178633696331176462453360113052672143315748425075213204294549343091217623620051206950514398255367086617342543619585114023461660661187890335143024336774204752398736972161309934902350236406058878743717332370257180202637334771434534621362062946568511028908235950199785439894372372840598318063046507283604835139156734314887910659557559310994117177620763845171612113260381193875399334865449889635638229651243684324459079030011529692166251385649257898562974431461794944009177137629140975964168956157236875408084478816334794592999388024543142040777578173633774838590143425146376546323895247879627939928710786883531879231520891077882555100455802732235473249284474968052560013985692910242140951742719857266357990014962482500100419888009043391246630659950543387259391463947654017891024707008542016704554090483581824828084043720562327298924249343941366149396616500818984513615563944)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [231611125656088984300921679331868690346227886521809030927088996298151898020593,170160980835414313440000089880857574133,730376678394712525629632387166060154036109838527921115,1808408307147854815656023465095252880231963817321465129636773820436402136789711855,26947383687474516290619696381999669925481709788241553497100993162880646128,121360227133476588217087360411752283232451258768292827657753315286142682703709259889277944,70000167592993548085332311921809207486163214891429732817081703206350460577480745252486963286826449919]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 512 s53 31232 (Replay.Compact.unpack 512 31232 24787222265624074030009401461908036500936140192021358582738724920884559949935174681290611348526493944288731769349050459702898527339760758653568692148289785725558581918334084861034743960442068699958168686730759920629386085677040622139623367581630357018006720811015181742263870151972052160417212956770493933653337307379272317844337691758014098642721922142816428135750607047827204572388070622280593356573590374835164863890105850337437322088201181512571142691725352962893812013479599979353144594345387048277339127997752269230047233278495086608965333169818004815751091450588363431586177989943982689818552989138833673948296081578293655393568591544725847924050109213489084886755430702320005566919319808985084800881262565207167340008194650279083899701232645884813098933376975154926525595063320045420520565047521579547246530526192348700783662587197589900056015656215104835878938754530142238327278749582455586699947947132050474384386871396311015370835384853573155252624433723672599439463557967752525859244496143265841502694685978938867728649700464271053072846574511081051368686076238860572149411206355107736982800512374066698317589953437998326321296622876262753725873779847784931402721898322909953606218962580692945543284341399070350217555234610018709095512002424971758993081424235331631372434795846606587356531632027259717895702805501843962957883137181751060614942276415814065170948647685074704211956490176952748606928995732512071319134133219824402097532071648079833354333599043851077193325297581492354010799533616806704513689217585810863675750326518627350896040457595941503506876968753760112820230875460134199338330255198417108164031235055635339345648439381413450383713446172242233435057900875275238256058952438508568067393713547514134362766183533634702524022767208379374407625671012351981026405731772312319777093756737917143191024336936610818179307059125648346886584949538072536373977708153907237046123748121296567241436123237613355062768831087140245812292670861049702478571352378613400063069339833013814150338003055026935639654714591565578378394608804345167556312563716132517682917480266217128228084570852228421533608217145866296439226120194883316934135807965994217646890768258417867694847916440900188995736705263477730604173248774369892698216378992548829693163688757825948485834785142507388514178258178217569231545668257094156031843313179335440878454982791368364833140540700188088446585211051880431290061716507976320788708133157282612176751536213569399051292659693456593750498631624870503312224436442537502756380375495322109278883492441832721059882792630301591467323676848404971700702894281254575165423476770136804548621069917180031125368599748126792119801517836945899880545563362837933095413393437203443568630069875205222114197307295258841915496247627020781214177492055697409969690068270426734805)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
def a54 : List Nat := [220741481003635982713656350396810221755777674027591594719145354463234108849212,730375582268484527452443734402435616823845096578514206,730373755391437863823795979796394721470070526662835711]
def s55 := carry s54 a54
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok54 : fits (run 512 s54 31744 (Replay.Compact.unpack 512 31744 44626256951586861717460990039759266650615278889851610911169430468495812171161104860825655991586958043568050143717230059526759738706576965348822709269068919984752513796996455237580740238538626593599587152879197586567424778502010912459204623399678488551064547183627374602589800342780553140107669307244715302282557295824844849800073253915333969687703695620034404986404335524481051776791705932560812970423083078867411052564970839962332998787724963474709846048078301431072971563852182409937722575384994903562019915068065927652892831996657309401406427052367040131574329086171013186269276482859056333940057416897953974301347400754361423799531856334698091930408939127945089629019037308468677379182548133917289746525206731158821408950297512606337299116148045003890130435445030585057966851291012451774471199331636352680648988614882096346724099439362814470309313468243848132359190760259910942198702688285078221473142394585175587087035468912190192604187366357744468265629542784260013350400288618623915393499823021685980302964380384104646718182627087812453864930641361160072465535286569106664470401533691728950497503769969326228225976568314281213877986564390430645100143984574295027243507829247421089486552367461553811487428393046948328684683285092928746020873615496292328330097746865970605834893392358007860553036071184659786925236827625906516814403007328280593270205114712297642058580890268271037175728951879350750201667436476640811546934712687553855163530835984034339869593911690691946034040284490531291982670794458089792644760284978584487579773448198664776924536218704315448730305842447060762356885208436105755931159534575739980956790183293596210913890423131949582649625868102823265017675157498589719877278446573281461221339330756126729803628263368272377394578635783564231305710307539334900713084755036001112536877272251357430604053368045806485955346634086176292696886768916536002699551916985784674682234826579488914721635479380595533984824492310646327657063408076883498095089000614381388156033866890208452554283242613072786349548282693665448944950699841783092968599261456156409836149316212285269138375174299797198250708578550813960484668539275463316226185830679748963994575855390448867975180574252756241365175129632236122574950991778190285708184292901158369036834446316544676390452316994584503180782286127177936832030006669708698065685722491362530392693906906873323460522837585798151906854672411368214909358098811329443355289808554599821655185521903813891531535117491309423595012981567901983322611918147645514787131906326409364127621466609561168339325763688785504885555438658405702690709154866641125205946363625773546641959802272372552938518980995919922416192037119213700326101598163689781581632242933394403818208599243452931652741934564351951857385119645480011132697763889)) a54 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step54 {f : Nat → Bool} (h : Good f s54) : Good f s55 := splice h ok54
def a55 : List Nat := [89155748294962752860538899889705925374497656045106]
def s56 := carry s55 a55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok55 : fits (run 51 s55 32256 (Replay.Compact.unpack 51 32256 36632210062912370309399501274280924650158364418233010876298191719912415875979252163396422601464888597226852124094930377829576171136504444442241132341365587968840949643669914313766876700963206064246088046694809087123868980357275103012943377281954078644233564072275857993105510682166598)) a55 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step55 {f : Nat → Bool} (h : Good f s55) : Good f s56 := splice h ok55
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149273332760011886696253239742360224722042779581004692881424 := by
  have h := step55 (step54 (step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))))) 32306
  rw [show get s56 32306 = 28269553036454149273332760011886696253239742360224722042779581004692881424 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have bit5 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 40 = false := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 44 = false := by
    have eq : assign z 44 = true ↔ Seen z 43 0 := cell (x:=43) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 122 = false := by
    have eq : assign z 122 = true ↔ Seen z 57 1 := cell (x:=57) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 14 = false := by
    have eq : assign z 14 = true ↔ Seen z 13 0 := cell (x:=13) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (28269553036454149273332760011886696253239742360224722042779581004692881424 : Nat).testBit i → i=4 ∨ i=15 ∨ i=18 ∨ i=28 ∨ i=32 ∨ i=41 ∨ i=46 ∨ i=79 ∨ i=80 ∨ i=88 ∨ i=93 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149273332760011886696253239742360224722042779581004692881424 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149273332760011886696253239742360224722042779581004692881424 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149273332760011886696253239742360224722042779581004692881424 : Nat).testBit i.val → i.val=4 ∨ i.val=15 ∨ i.val=18 ∨ i.val=28 ∨ i.val=32 ∨ i.val=41 ∨ i.val=46 ∨ i.val=79 ∨ i.val=80 ∨ i.val=88 ∨ i.val=93 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
