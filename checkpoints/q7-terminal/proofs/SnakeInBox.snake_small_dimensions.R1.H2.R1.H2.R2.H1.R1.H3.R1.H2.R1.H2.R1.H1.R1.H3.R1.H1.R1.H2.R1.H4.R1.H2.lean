import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,49129230359,62014132248,49129426969,62014328858,62014591003,278079800105610851337310236,107763146592285,125355332636702,90169885888543,230908448903200,230912744001569,389272487235618,406864673280035,371679226531876,512417789546533,406866820894758,389272486318119,512419937161256,406864672362537,512422084644906,512417788629035,389274098044972,420060960624685,389274097127470,525614076891183,420060423622704,384874976874545,525613539889202,420060422705203,525617834987572,125359090274357,138553229807670,406868431835191,420063108370488,406868430917689,543208410681402,420062571368507,402469310664764,420062570451005,24430153790,28725121087,28725579840,3268289863133344099724308058177,55572860994,58794086467,63089053764,58794152005,63089119302,63089512519,282920816622902522117689416,239715280654409,204529834561610,239714206650443,239718501879884,459650896138317,486040249208910,521224621297743,459650894303312,486039175204945,521223547293778,450852653797459,521227842523220,486039173369941,521223545458774,459651433074775,490438295785560,525622667874393,459651431239770,490437758652507,525622130741340,455251237245021,525626425970782,490437756817503,525622128906336,208932176760929,490441517404258,486042933760099,486042931925092,490440978436197,244119770468454,244119233466471,226525972762728,244119232548969,512434434576490,525629111111787,543221297156204,512434433658989,525628573192302,239722260697199,239722258862192,244120305373297,235322064867442,525630184984691,521231601340532,521231599505525,525629647851638,525629646016631,33021399161,31409672314,31408623739,33021464700,31947067517,31946543230,31945494655,33020809344,33020285057,33019236482,26577834115,26576785540,22281818245,3664450022650534889795930886278,66311590023,67385331848,65774129289,65773605002,65772556427,67385397388,66311000205,66310475918,66309427343,67384742032,67384217745,67383169170,60941766803,60940718228,56645750933,302267762492004626020765846,274910391472279,266113224183960,266113223659673,266113222611098,274909317206171,274909316681884,274909315633309,257312835670174,257312834621599,257308539654304,556419732115617,547622564827298,547622564303011,547622563254436,556418657849509,556418657325222,556418656276647,538822176313512,538822175264937,538817880297642,279308438048939,266113760596140,279307900129453,560817778692270,547623101763759,547623101239472,547623100190897,560817241297074,560817240772787,560817239724212,543220759761077,543216463745206,279309511921847,274910928015544,274910927491257,274910926442682,279308974526651,279308974002364,279308972953789,560818852565182,556420268658879,556420268134592,556420267086017,560818315169986,560818314645699,560818313597124,552017925607621,3723878398533908750322635641031,295011697808224143180173520,398064284766422,398065358508252,468440545136866,30506893365331175986269552153202918,2416735833167861125340178551016,454574999821002989960433898,468433028944112,130083280804198016664320581103066182614669075943680,3763492480381300689685440237825,27585315141255268490995351576252674,36011917996005155180806,28883389355891336869634975299932423,345287726633229,30830778016307463190435649757548819,111413072148,102286266645,3773396000105323967916475683094,36750057930947762262298,113023029531,102285611292,468434102685987,111950074148,109798592805,101212262696,236619865813851644096680911161841193260,32470161148251430588718,295005647095979992025796911,1938453072505124126963317885607733932200241,250568889313218673551303019961871634741,297431763849446150641553718,61874471430925549456012246001924873723971799647032966716199229,3723878398533872666546276143422,3723878398533872686337485443391,2416739461273719718727813075264,101210689857,33207976841616005435716,16771336546733791791863159814881778714424381773,2828570663971066190,11151728447728343269381988608708802159084147034,3477198968457204059,3763492480381300689685441286492,2069153403848387370242970064074012760346973,110875087198,27747505070471363116819264557584736,27747901236672704834013159349850465,3763492480381300689674971222370,2109692849959353745546160935281,32470107067667943395699,3723878398533872701730917683572,30506011840789485334709264214954357,3909597323735077243,3050483746679072898637832458620,3909592900726428038,1911606726309908463647973577096,2738401896146440644,36749247256602929566151,162183665868291610893845926274540933577,141578684535072356246600159434793062903,2416716486811801264502432109052,18256347675285772389663494898225663]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 21917750222872092367217284828205218039154107546349926274711642647046873363905688067272569503362622509688759117989546207462370666020797358943900716380737047553801048127495227070850317116052604966614693667892311923242662741588727956505867046807746170175763646208928746087300973934212961992966897613261527365262771877762884756208853099501651863301104589298871276393281405992332098680098294786269843688634464819154631591317444948400017193974535399507236791291441933953243897192782779617185600284446053462140162272290578392907567409757051576641579131720754817977914625694481739122584745514431785731090558403331723875325626573146135788867667172696377188423934195568739580601251176265680229806496997449298684843455653154783705564147158721602383848919494573601205168041682299914186833903770412329414487515303214258581302065131017768790722823641330453988985696677537212113267390016090925516075713034279898211689819583437539480095096183057998383158342417216358730134465556234036301206019822927303072921290608657131935736396598708260619185250079178347459513550834155711693701976338221537770907356921430303738816072117979921641836392137899112447975302852482449776483319724940942357218508006146658238214519985297056946267585689992570348905853287592995421763148570992332925254985627877659214642344585777477674090238984305886869696191735298379416397095092727464847139749912209600642152779080148846765063849430095425860497358694432664089274253776516605424219182852374637986044771527323914897812968910607054518242174323738165895209272922599427679886177243368696827120027096273305521954440698249549692389518555163472666935770713326936369384185803749769990203014615430764604842574459892462947408594041624235711044347580559315190658247575501167598458671820880775660203256829764993683581941693148764514453760525370282226131623979215376422471162075276692213952436770021834184397755158534615541712696221293069672872729879264941549769222509229561630804919741990795772501299808250724528608510512525344587592653990777490777470389256309540414784040730762081128820955270709618405439926866144968059428167557094394890191656467860941399864239756240835652560879175284710712538013519392267718130615040187104506976738817363424787973803661246738939450621654741307876715420416004246443258671305395280070799632614297059794773830492374476366875484726205115386903518645117622106013115644088847569891604809342459213930646530204870217969414908036080677000438155983530730409181476524858715935943510398917011801258025203802900706458195806555390044083448443784713981859636565567122159402707497542304069641680205043772601610488992319713111012579218630449036475416208111618249114282853066389884937506423047352194866137055504395817041092596311638984651162391494581051430790041070769644265032735543529772317144099226430802240788648627012991962643209670946073897812394218008306251972964794581241562169696054446918617195438180399736859750011807926643932677349022921139506934164299946596079057705405498028653559400645452643335172694622310381251654153897822998787559772685631312504991662736346263529611934314869025705077502128541755373064060192169803700723604501405374419766118945850347242232430948113771862043733372435629661749481912652112172985275587640183521985732170116114649312855484460962273277664118345123918501099945676643329458089586676390211806211064823265280310062198174743635927684739804350007660628810616432431344874922623078520665364015516478162975953793506396411460137621490094859828147164479585990377056039165821253541435750408974320529029752790195867297433829906767641201186596832407066396547991266864102464407588990897964542525201773837045630766917671455449905933122800817846934778416425972087852503738985273480224081107276556228191189004802182094476615054375939356552297870137044119196562402689050662880552536228516111455288268479791106)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [309521907741522755330183682,3763492480381354750475570647555,2466237714718169757560147808772,2972668251002507782,257530126738967899341623817,301055737060873274921718287,114097164816,379621450422038109478523413,295012731510465797989470747,17282554262115724189854134421721645,3603145811899355698,4107722697297138227,295005647204097169408266822,1377623210552005244576230417495525154755244,33207976830610420044463,162183341597344095097311435444065571511,138853539469905245913234529062049234633521312436927,30506011840789780536686226666984128,30992789678531565876372492133438151,30992789678531565498054730271527625,9367738266097500363859008588949920163481985273658901041887,567352831906531,39195906791,24795162540335207420648,29517817253581004346089,29517817271175069602538,30108185121534821667563,3134852824983638765,3711348761659151087,3711348765417247473,336089347386791491111817970,26861305980577678693107,31584104822205959607028,31584104822205691007733,340930363327552033328272118,340930363831959589640278775,32173968282603196322552,32174472690159508329209,26566410312165588341498,33649960036470056162043,4143711926126646013,43978947499132458472191,43978947525521274409729,3351060798986621699,4215751927441756933,4215778316257694471,129756600832776,402469848453897,411265941476106,398071264023307,402469310534412,411265403556621,27452034198080779260686,391706724319651455163306767,33650680691584670012176,31289353326164871090961,33650536567599693697810,48110946184425621394196,3855534333513405206,4143764709665116952,4143782301851161370,4143782303461774108,48701314078768254817054,4215848693592888096,191337842971425,200134472864546,472847183614755,481643276636964,468448598135589,481643813507878,472846644646695,481642737668904,32174977212080062010153,235322603574058,52243088967314674127660,508035851195181,516831944217390,516832481088303,4215875087778288433,249914660988658786462048378788653044532,16771559792571230228379121204940398572677927734,4467713782164788023,1393958758249761290440636549219833219945278,5983512184085791235482283689141114991861198765655697789764,20771713134087215073809799312282439,2047375332365407694500056957029581749097289,249914660988658786462498758542601786214,30992789678531565876379095108883303,49017520359167279344420219252579031979806586776688781568283605,730417971168734048342592680250061613152857168394621937,102812666772074793451711322531061213157885642300767133992547001789931159992450139973708158448610350077,1862153397790462712366055088951324863927295]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 76288317794779331696738938745101953195503931096876483911145733177915083522808957600956709135463410476261882532380113288427172520740692899263890880378761064459480221964253276800427233798011088415230543690576048674776673895819566908519446635083779074368046715101333978961244801265200579349874242447054891365735890529287863067616160515024622048722016550027204056640270935258459063182787740587947567400871271470961053971438971787030217215049396106813886538580280914750051448340114170495649449145535323966768381493178856641272737612353230724798203944391347632143485187328770432523432417364868110202080201422342336953891904285684520263119615916231496772718139476352043675883473162947269209251680712311247761263793835201642446464881789864218416030280976363667667426896718737764482122178559721309713510246613741347167359733617815420711689228788183375391863955989138991495388343990396861167794442793751436713940353334999897801172446761724565883561151926539753817440009796811159075547051211282392233381159435685995829467413126853582453565040165354004206784899837966112932235523037004596922905599109271878588602863154756916067879544743316742745729873515218627258051586113022629886847258636095696645224639180623644286906529627582097441640653383525031935970183701782712279118458339067465419574178247440962744651459260146716691223988124734529868207692888256239747479692122151881508959415259520935110342318265042800552565144355683138786932723378293609125642994341672875231927900803332470864738328142911187830030084354607412549664731921516172467151336067886364315824478962396618482005654821740597500646895560344454023913001859932028149348606938820344549678650150443445287979347129306689675089689451543610612898929397740387894407587969076823211766303485106602873364518722893166144518200472258228536488917065874957696748701522118176905849314641735450237309159783444591908377726794264876951980603601956045024576864417903668567320041375229572445966120459583459420000844407812669838770518095504457590094052989184364869386278941777670176208402154201901719823616303477396831489431592603497000173956460491052193531909411359281887110844339201865323006238325445762572654372116400640228632840156751836112740985969395762021027159300653533993901699109350466175812300586877901638707948389287733852129114166597781657365465691287738735385631428124122079388872253255839819742091725314751166824829628541604754142301061881554234367963339136637030008365935399767644730887802870894569559176832190975935416635044905429155331658035106663844941895280661495473291131222139287990897875551290977888393026850556058431372946348511370072842431561629812501620268534815679741056890425924493258565464641146203984917592486758703943430565850814435524781614531004009664903814472959352365970238237231450097722257873620298920080611317579077555421123721721024824147335760593909777979904060871397064544101090473983650007070859719070705787190761463137358106444993912821249847363791650629998750278887698640348122343558722631713980221395160214003442982332408803895651809623216961960925107321109645483609125506988846503347882175654017302382291454884)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [3356918203198875970415986726152545875967096574264612522246850112263381,38223563444901229499673,3763488852275532137509664199962,2069153403604909313644324564816465576989979,295012731618618168333964580,2416739460830457272853517997350,2476177509891185314930331718957,2535609505025602480425011156271,2386981745581888718978416481588,5983500205251256596985608075672164047571005523851670066498,2416732202847744546635873948996,899405343495505,10883961595050997543516239848597647362413991251,19797870205724148533510801257305432,401551526218289095458814151990508995611175476001626999692606969211,101211411836,401547308104056527483254398257075869583623388062014794423483143569,102284432792,609134273762715,3289510104186712014246858671961696889670881152724462592013000362825166,4060585995976298829747195680207,4035508973682333136,2149321438326321377866848048595,11151712096894279737106813166867458809428481504,1897363773435863869780705589068413884907197874839132134816560896420881362694837759]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 239521321348631555726632357939883986574701262948493513769163113719979664483398681268186505765986181999664582033135211075482620236017902977115637544182537280232428849699880813361388476005057331108224297572147010814871822672735753495695124836242277007845344806507978333499400907893616548620690249628944088133027153752214569858213705097882429132788149825321406984800817912047385731297676383276320451006162757229951401661033100153436969754687529165407385421093998285330335053972585397652107596679844577461330784448244565845712526180359430414649307274989940231512140210079225033737908853307769191025568019681312181928075233718978272316210008154620440813338224162416759284453048023270074028548080533028375894792912368287396274906828231597006079827537775450300401888334638963432928854861728516990801934448742296275449297619183145079667136878009000634874387151966724078753378408593995638007793224009424984985256997676956861247181687914643947041908912544778073818023620016337904334366816347486045608272834064500075759190841421775750973578922087793573746786158202836868799661216461126622894611920185097657407286654217907404652871137721480560614121683338334425810384848507016837906198589622391429276057938704982749606777175973192554638495729250197612246557939379117774045317047976044003591935741442575151830254388266490934867457861510540039323402208936891324896759085786321420716077973779794034590766128838463046402667509024805743628572504384596382699816663160705182537218520916904120119011843886099441387143228556680392821671029111568663044337676318235642590867083311482870394562779160667273572238556177121661222459909343858398795804905236183497910888146065834479331686925867735169024910841192267868364467994456698349762373579285469846135882384729176435620434340532430055680533340001127711960875790798450935862140563882456113338872197498902701465355209151883600578158201633186593195153104566392996698527767830833969838923640453193374637569290343599924134126902513284853732211329234017805343061890741806738924219463654937497246953364427167199855633529281109659814835906385689798218816226630325088503805181356888443263491440304968461022871812384818225549376839513816437203555221498943034070780475066617402753285110460767668731004796370079113482735579860358599479218156286975246224755922880587273586481985541701090688395178937266633937588974040781408996010829138743525693490174716558729315906219907243230404355014900180484517610453591637668171320498856924802213458605951015934583217682726929112226060105231908853698964938188113830107597893949571631516926380377262648073582450284039840966903550555621425210964291636069200725780575027487716094065639231024033889572794436647689564667988698838758520132347005499682423635178400443280643597200018200745481236569056273601306236894948549942514585024645396096640762356)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5983521163551850893088021960002255071982546769046537377285,37635699906033354151431,5983500205251256596993583687243762713228417339763420436142,20203696715578226576073574854596272,20203696715578226576055978371225267,138856394134090651218749632961140965422449468806840,2416692306082340262381890442939,2466271571725911845520245135036,5983521163551850849524562966213694699117138328036170667800,1393966071681323238699775541481266995042080,2466271564641497293737410828066,20771713129250330392972684065052454,4139811735620833014505708590887,4169522296563682141103287572264,3773381483992414502928971339562,3050424501049752422387882792747,2466271564641623431916009690924,419653684047074223209553838654693453721373265296306092198428022585,301058098604371898172446522,2535609513438380746304740890427,227307561537308660207901107428793161539,225278746261250033589435069061122360771468770315359483520017397983995974784964,90989360999779299583585258638664950468335302121426,301058541002038669656856532,763345604440690521296523713028641961316408504439838688,1938453072505124126963317885607733932496865,3763492480381030438512956446691,459410703171527897864083429,3763492480381300654490598873062,2069121502376488532259658396730630276782055,57423701637636425450267339694651358298564594842909501882841345115443355048097581099186468102800648013381127149567]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 330341410211885049731981517669595497420669475691446095753039891131763566137931350173318269444717613298262024251845287971681526032942984546063591353688403011570316138934217704576548148421519623754246331647745323359082276593548310315875268599360106211969859979398484651547207393503530495009827704796013725228385996214429821682818522993591404039522289196216827490702018028159625937331127873436658615616827043566133126802374294437172677851872589441285656280677445148773138964638754713417902949063589049252578902548133291923473056490122135774756835589113896147457191348034605053302224955200201802806949854169732677746101982508174723736837141100019736785969745659038811386648661517204105547114132666869910434959287627197689869099017369420904306355124421697342215562350600732581577519907534387187630412070177117677244271004748313900690438835375724294637784463605284342644077983682228196104348677622246187361797510010113471487659128957391050754719061258507930031194013525872464703167844689671079835263552749675993235487988106252196174736882243726270567944237831811636689667062271993432922452773221686904451701037701019067765559151984190616819090215151810211330885543384347025689608294952912864580616146711851193178168087716429532176513068760718179455497827560885454316954863722513881639111309301579799355925146751929208516190555107886013746669249944174965090673335842248470512315029966059329441265075491677578831436234024633715531540231380240522026281663236045159377815598275748833823205039576787164318288988881736147773567296078241669967922245635195224107323415263172334630419664978307195246680808525710136690832751235414335628082131453287794504668583910925527387917788683593879933108765432499348626922206890130443367532428742781396692971516024509364179456308582407200138693930012394145242618835479215245908036401900168650889562806661107331843654222860342060297554158623619776841335612277582444117939120749972819983845667364760084134724097439726667288776219933793867006672027571145000953187229134431639961204960685313041068934639780521358986214139484603874101956378726262836465902572703302420651809792815773409071503141148373700911870487787671054147145172680760632762423561484762632864404345969050929853135982637323490730343851047656892865425048063319199735445793132063250742108375445121731411060574325102914889699200372066537262385194571007399858283063610352250919058460627127617259399401015569412502784888828661939868684115759400702279370162027131809663182729356962573578263465158935630987964618846358384109339341477543236411578607533072549644158153128780259174065778123600985428583033080933737824368778068506772000351101650763500940669284933055250439176781825772124848582997208496090185452638483301339837214541970876063739665940052302399604198388112520455073272763035828000158577446596727655434817499713950308595244705290938721584342696570929732)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [11374692338253528000999674354067571808320526464,10385851615283155049269660640614533,393640733710471,3224852227480262793,730407739898835033811719735785317012562923427740129590,2416744296976998177242364418359,2416750341606096250388237949240,30506893365320402961618717065877827,19554352559233979247999911381571909,36011990053599193241928,547623098325321,4060598090105047969224826231114,2416750342048872151352795634063,3981650504696469913,275160580959274943604685319674409392539,16994496445219478692866010967479810858715716005,3289510102780224317890552686802591466953792707556778218489904950811106,295005647150023187554441700,162185370066057619246939099944359729643,2476113429001218344078231378413,2535609513437948295185249835502,272039746142385536235870705,113023687154,468448596138483,2416716486811801317281138252278,162181394238423254723590143444214782458,141578441433359201836181296042205551103]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 33197086534768650804797132619516131746335171195063460129763506381925165682283816132858751148261092539457636915746816723681815148046188159591479392327001035800254496463426123115980555366863420610627582441074837005702753255930933406739799256546906244090675904220044371455711805901275936203118713354364926467416448369693917527323079881138698177811268086528447724685975631525107562738806844626448131997050643290064084167858046326360211723095888528006937802193128575569362153848387232941980007846349552918984411301070336307583553078807100566182924083336785525309354109819463719644380941445858703559676013600798239657046277982329330168589967274563637805819450826951571590157837719377545905722816365427264302801626140831212472531183255278941308445472274171414317227913748946166057202275309781975248166707458535145864562449324752045337837466627238026796581683164145022250477554186517834692854070261545517022668899266025925820408014866842148385964141614367516020108272403950919779065012474619724218208143400873772247996267748326478171329538566530247348679517622844123865894820384660790287027276582192160327595141831068396971019818702475042628084408619664936290271529835154544457527513021637915106583207028538213920458799343944765709220952716421692670255883677063306809733127725880789907522584186194475484007336302026988394604055680541940541659217863988650199034560527970790059867087341453460268090933960924631279602123529345069609282996643118550558216153286590574313977592012522232738091857383201073609817178398495096507390239020754598091805654149145435971468363478227942486677793073651319905095790323030258214371457627101561854031875029909833354260547030413457011212772934374556252999570481266465637468700508646313446980912163260764919148927834062366896455573476388531865392914413553757200822467728720205643220285154894283111204252852165256125195400260500529854505053073509068961851404496669117204116464311078497668265486165912132389106876221403850773502671236021037783313011777478437712617393554483199974321810341283599218762418155474979309989281056905851655637688164893331691084649883735155000438248434608996376502888360856382592476366003484137962058237046154378021527958072818862239256355899842754323483487722266572738599761262568286225276531784593647585000239372816089134050590766992151164466200673564219892305331316100809685048007493461627197784330144630275035652530570927109011427612740703332986253135114832383849020221481603253714990527585543197243169008516768251420314736179551642240477611945831351179230539485446967357119572681536060735648237792216661497410033530469310440694902203502933438953279825859765912306419420426933925117311172980495103403612503115551178049890126799404525653307221636079085046315474961724039971436866070406386038455303114124134309489013673161291151071257793678608438692431978375794552601367069056056099086215287166375452544)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2416686261453242209024809802284,2846466286233033277,36750256177291491482182,110337497671,9087618921352024811394728581339733,25476885445823421776092824539732574,138859159774919820159443671214320273509940840897129,23762234893601007639149,27894593875670116113016,102823271090,696982703574227489305465317472948042209972,4467905097188940471,2109658994280714175353414523580,1388496958548881500465190639003944322734784,89161101061869510963344694309140640676590089542561,1159812583548815760503653560428946561604538,82218968284547720641939886652459172747874281855941,2069121502376488532262019579972065099389895,1181601951116881242091386101238852461435855,162849983875831552967326372924772228081,101553901350693110162791410,13737890662200313272906749523541115590641064947,2047343430893508856516154993875841633623029,7552880417441317577165177062115978388877491291501329783807]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 71592372722182332542949323971608429010075231660331024974463018584201274968639375638933145507067413772269290429466332887487349090019952739908189072406093977004792421179103863801323885636236084395033372027755018807475031285776722940798936521091782357570130371978816770614449105626029637635967781573337936605723743517892997436760918739695187414225975061386014530972272266720162166700513054155684196775480808058706675728549662261022502933952212076358118425122064210699849947337048730087400125233973309741253640990450419561955936964137663488521540650186093854358709786879485666174015022159415706274079521636635998259463792021023970795464708229187443109487803689534487590682633619946481603481011836674019593415865772878128477782456927359081415915798615122931169817620786514924454144884742895964778653823387232132492632516283681297993358518675940633847718401892900303237596094528547935983235136941206109013805637201925467624653543432040906564462781068418621822563471250570483833395617528619213201414935231637772431323478685319229161871087762093019509790112749609222924445637398076224978377171961457207404956373091821021082398317860134869712682346875363888110070747780981779594780279372161748053000803295069101555900110846129125640685212700756060698256832131417447915580007509809331627536386613150080996925519859918330194859954783470101338018996169004944382154398110997282470230979711261739974774962847495276596981727721284058609554584407659248503238690354928524570890979158471529638916061272367858587910741690392573901247568229808425865222878496286084062237831204948307339937043481249768913664548843049614819090152137903732135708531958748676006931654668776238501079012275067720261049388872370380549582961018764127437823163942092152144072522971996470013351688648300485536476310237603358963970190764850090140157216416175049203487158778921261294552581407853289027068168957396310675579741429196330889326526099215358112746454684523549458564460260941658161351227670195678460472722590934688416037444275732091070468683310066833146889813150250478921089014707713118781663441001020977361414234580616526016826712900263109365949173825716672557006474076535263507606343305482674546266961229703858508740865005615519326414736388463956463399921640352929236659353375905886819812306645511356465448387208761571640429402589960008415079861971644753019730555413158202707452776746708317741045070681658009485042956655694728583050297995960778452820611986931179541271898184606289486443671329613026600954249721200493576582905530793191212769409684972316289634295150950411382011358413976511687747589053515258076572489689001759463607975433534863252842568763707770486814282016097067284270373957840499279822849555516229932473675086095399836602101101796694736236068208348769464927815342887228097472331859717705618425865054852564356108461506487757236220858689656317)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [257530126901150262483524657,3405101791461776434,138856662036971860673801454674907067695233898454107,4233764126655847534,4630230433353636975,9501184684432952919919513447376477578204421497,297428516934245611226209658,295010370129103360006692220,309521907705489559727775102,110339333511,101210496392,3119755196439147967406891867529,110874172810,20690533973234595540424794495196555,2535609509748563508814213520818,86178110899,657512785386934,102284238263,309522350427347328759078338,115168026051,309517775202462680950513092,2535609512109710710468713061830,37783526058004213341640,112486948297,3733781919438559667069225147851,2525698738978848183778019122636,3525797111177821447951516573133,88064974708647422747786576130081572876957438320084,169494257635361510844028435956245077461,396610794407569980239137137428655286128162853544103791222675611117,170161711675713076072135289223885757940,2069153403604909313643881680776333404282357,33588908374265346747397268000873976,124966998934326512263351300699900750309078799785468,13738653004378617802143812454139522692594933247]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 12884434460042382104949786879690964772378496380476938801784626472892471168694970645641449924991338448467980314039805348669788727935380662564099926290504570611807324538814778038873235988168786672850322731388984330329025293991044844516012979080266045380451972968194025811169162829745016249318623787566133583426367868649915579653429584587410078603581400411575537659797578087655337655096267099656906946113700268847789736553696614969517648496693337120787430714437758888795194182916869968282107771040704155364567522916733065404728911224636692075191435131048616036795734046792781980635280183912125760524141412591650437993375492951159705550052289779498021284308920916281706727729539539081427213770377167748628194306030552048046190219019843835240368367377222124260688611553084158544309798653978460395656170543253066592027383862386693760444408024542216052414812868003949094841788833673619518802251801694620419003833187297893490052393522140719791988774276518306984538013778908839376310407103191221929588770828636827051990413313951845837497091250098357316807108042186505222276601297159053304778182558715226950396487364271272372815971790089086405100446498840510067318416460672884634072128526138622203880607405644987230494563485573741894236447034952747063160217625170448247482847220097233829494796968225829921979647584282722141087606573895345065499206688371845581477510429322135828411171773114814397056978091218328134700679687859496260856397806286303995320929912364622959047212422120599146210611806486591158661775682193594245454937997997856202587507243641785316955952565371611765845277045754959626710922809785760508856461055781912605203572955477065683872253645047558953326162344720560053897209093846122496416770086970080551081962230494235694150724788175588259196258614129777937073321975111290220929886956779256377613682503000322599484015668674570626367036430151944473393754195879103965483018895530464573738968993564149885889618738532125603840231294421376032686459743009495076914003327097305803352258001869646061110163945332460494514747027309959865555744358866908215805557537628939532443826133448143090802839662722888720547901987927245811912110477924210836700033449063545972427809457201701627438980224091330316239309737330382650114605385501305053690795310298828536949261062294618186766423556505955372680904703896964695098736053575939358621204110864655052786181725098046420705981191776528819677985497171812023549047216904146519961695006168880134723077883615757658285802816287526365034006970328569160717555219329893620412191731576540285584525967849115221426983340458451139062389930828917445493871875607343023178991453363893489907009880645545568549522303952960048815036478629218546233560290960164819931906293502398436590180513233582041484739417635152919685151373372422202918221054923582505387414151033053196237109408500433207545894700646168498432261749558420300996417956921197871756)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882943,3535711512562530955135843835545,2416692303573204730794384957083,88064974817537780162486884438361447255123265986234,20771693319789193640304440762834621,88064974621527823709289998422562933257712085114572,261155133526665655663468242,95841591100,237277583079404843588110059891242180419,113021460292,102284042053,696981373615926288814909220071280999538507,309522350427347328489660236,3783299521305122741461758975821,3783298311640982981925326921550,90989227042821061128490488412297155980845293641619,2047375331797450693488095628601432407678869,2416724951801295813707712208792,92450728680151964046694173245013439000501226184646,981960764637285871522318935375005464011324512905088499043203525043267539613057443574281543661,3249037272687395576034417968570496341657752449697599770682575619760127]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1292730861577445753586716324313515263662539310031301934328926767394351746266002550917835318265043686939394360636593345587704134629475386564384186649376710546007426038770455345798929424190916467234037862993588676767866860304072435002194992092308585483555311054483405055540374816528788256990917598381815543928530083116597225215924962163352411094178589949840166727867836490229140893688684303196024301611285577998663394159775546416366482629447614370623254663060428585534270033537690212806041159544333363490472162708753166058970969846790426067666101881084829452485328795828185382996648096796566438261792962417581326444892519398892850291326985213407858941915520666417425310085747833241853071280539734372069466234592423831424941589791468503700420297610406819859598432396596901632723808840618286908478963892512100529191913710234502959462183426943281771026680909117751183178144074493127658103532244467057893995938997411590481714818581986111273667727776201578402604503056466563403550888658535938042738041896057125826432277065044699083600145997093997292840760802289526919541549018534287839372794683926775118555296706164863673251502642538217178314420309619995254664065308148501376116046648246632281675853129506563720418193251021830242980132983995432658567763222380468622886284415154329338042344804831745028237265743329026149875391110564050704811306402448500154637467047903553583592784696661853997205318289949509789404219132635922855328135865087629647399573741761414072256528218494508143666464161950204350472345762534794982451798238995293037622506645916733166163379585260879368395753033879170934472144670260042665896616257706506880737377845318021879029026463738997652322117572332142432203789707434480297739264875530340328726412288289284528097295140322750900602668220490339705460498890918270199557711155938963253985136823846092306557206108569593649358436130987439850697410259205117452427069823331687976880711285510459313989292549939914740302496117889121384963304763336555348615866514198226120064741295828005187694390809355214577159327885134094505487513736347069119051591444955346287018077111332660998533760173225076880315346645302111635968340542694841940516576439830923909423936864072235832888149427856674456709673941357726789122187960438459107205253434281034953019992948530421694846420578297949114330003721705228488488414955428851293629403757894386306924222592152312591119466598087643839635509865848108387253378589583040291093388885061883536901214185004886195449884042506672935002114961676411823069369373830797577935053472838217740321821251543610654008578455505866015071015586968629618552398496984540958298308205640783200157448118267520522156286972760659858559192531552752098040315875636043305082223508433161198376864204864662595823924878791322418527959442445061181828240916563272518639482280118879766376625084756)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [275167477691614204853775309866681638949,8609116764865172951459556796577227566078402604,2900663432448319537,167502200840368185860079440819627008053,1159786662709956887359501121497017610281019,37339615071783410507839,27894305548517612494915,30992789678531565876407676505530436,302259202013680962824380486,308312096280054001072414793,401548914943958206461443411312745353936112218075679679727815237711,267204042215243726046404689,301051014243997462827769938,27585552831790244359244673040818265,3621230590160052314,31732021037371931009115,2139420336602033732033748541533,36750112053307322605663,295011697808224134318661728,2179001774795568617424694124641,562781538750157877628626507736466215268794830472487016,308312834257920928134242410,30506001942105612290022095569297515,3763488853161065929439659827310,301051014243997454774673519,421299188653480190467499449499923730231749280580956487844265861239,110876401784,92084543610,113022509179,3909566521305735293,3441099793833664638,3909566521306521727,309522350517476503427227776,3333000191993847938,4558164037853520003,115169992836,91546624133,111948767366,101211349127,309521021829358088429117576,279293744178296237845061776,111947718801,115708043410,116243079315,4594091676042862740,3441099793833468053,543216461881494,413470488450011326327759002,538817878433947,309522645665377284733542556,538809288499357,152736556182827011896477696010168569419336030363806,114634432671,3367343204000553657863777165473,4053725690921361572,525612734587046,101210300583,2139419128709628192471013138603,3733769825604958437173826887852,2466237717226872897385677889714,30506001937269466253670415752503475,2828601454055202996,2079929089491877701312470163639,278081423725371495029711034,393664624468155,3367337155829644656380692013244,372358007887384040822153406,411048357058066173695500480,4630195248981483713,272039746142106232361492682,3981650504697389259,3723869932510838033847187841229,84567302350,3060335275214119078536250466511,305885389230775280165593297,309521760131528172884664530,547622561390804,305894982708713084797329621,30505942512520507606339600282034390,4053730104537194711,2525703575124884535462131933400,36601799413621196595418,295009779743183624014012635,102285091036,309521021829358072054554847,308309292032646041167405281,393664624664802,20771713123204816301605542233120996,17526111601279579430322238547599592,268405146561409287078224105,327668424646891,2337496786336146917072230195440,3377255187534002279944459919601,3387273555357886358417650163954,305885979526554850129715443,2535602258555117275268959969524,3763488851832684163550658044150,3723874771756413820453822177530,2228519375481486008107172143361,309522350427347330101256450,116242686212,19797543371422103634332423969349909,3763492480381246611295070232854,15659604967093457588579049094684952,301058836167914263832043801,301051014117890070554485018,229719520333741153487626523,308313424553731295431008541,115168157982,2535602259293131225977212674335,2466273990020489103136084238624,17282524576943847496705151156920613,295010370147111160102134054,114094940455,3050430546416612128104173412649,18256347678913287934654244387070252,1125508632103991030462686182256869025419969172814438705,37783417958417406107955,301054408534926234663264565,2505862676308218940559023153463,2466248598445738116050577989945,4125695326173929788,3367302095947641991225313730877,18256308055159443653868521228509507,3723878398533872664338930377028,3723982367187467326339911819589,4017683700299800902,3260977809439727943,455778612383807453159629128,309521760131561166825890122,115708174672,2476164204180790063686679863633,3763492480381354750471275684178,2535573240645719407059767664979,305894982168248144163709268,229723652836803212342010197,2228553230421985696149980946778,111947456859,2466248598445701970702373593436,2505848169197843091267099697502,538817876074847,25070296340731645169339422460748134,4630261234711535975,3405119383649788264,3050435380791725033106872869225,85080409288097756185361073678207033710,1677039787589145493184710281564888775663991,3387150241382492785279350120824,4486062470865822073,551988664082811,305886717450398385488667005,3405132584231772542,34399838300349620723728113476444546,4630248025539617156,3367340786149004507199608332677,205376111140952779020607747143664017804,35274390528624593084816,3723878398533872664343494795665,137391190420599654524171460926016194129685206802838,3723869935315049426208776003992,2525669720331436369244125241753,3763604910925408868345191473562,276875892503038181134442907,16815404409903687393688016553646282997443994018,464033369694627,10385792148216774912810595511837094,4129922732009881355036944900519,32470161110855148249512,3367343204000643734258934489514,3525793482629348993020049105323,253902021312825652406755757,3763492480381300654490599137710,3763492480380868238557358760367,464033369760176,227301668694507496554766769,301058098532389076026007987,459410703171492704633397684,305890112173789270858408374,253902021276796855387791799,2178967920740494672309856379320,276877220307995825177272768,1851340786573205404646491160347910930571714,2228553227175755047148752347588,308309292032635029942903237,2505885651211994240328923128267,261159413819881673613484493,2047288275071379202564536148503400390861276,189824230290407706537271774,168165922382542031209002784850960851423,110337106400,4630248007016653281,3377240671420984715371491238371,4485992089236021732,301058098586432271553438182,165507141783267514213567019254441714155,165506411458017094789034281427580101102,29517763210385475903983,301050276302176912354681329,4120019211105230444888230470130,4630230441943572979,252571250958863290673269543918372561398,2525669720921750189614031708663,1377625204962054981138424988636404317823486,250569863037253999955964889059223020031]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 120550355803513152861709992516126309444385520830628336802798966256868003759592001024443942816726653017898460802592790609120313756489498282494627744937886439921711076812255518847170351683556320099578002297269958729673159600874114044345003561209264594945013102293617758281095368762930271329855577422395974343942138833075961078393092371186978132664399864195312252636438834499510071015810449037082051003915288470145964194202838604058054449226500554282190062662527157356652919658390223777660130521247607824736062186111292114282619552663305534736360160755862452865629317088699782265480285925978820723909269742319603754485462900078905645115571213491923082246652660601155856576923290740354828131908088851236386683564014729171043463631990826039597633020788131518356401072780092906239818345370627106480406763406191787413010821439550878666067694637963528294544313308144683490525482724344955549805726297011812948871580885740996082406662054805045487657497809016246357812957501755737029915009450887741775338652938471463119317620537564407639770295052372238538572923620841543568754729736615649409363813374158669722709937542381747671736455300389820993089097924484735261529422744710447322767070765484653646136698645444887918059233034863132965263805003863855634810241116952908467016869945029009799825633692258225042937771103102086548906635730777565010247218868530850103672332231500604329089919428485221188632811071903537975176823526248424122529405965318364317660933016265409358567103109671214130372934042864506695641893603573382008872609774061394058081749941644779598447442106002319525997904916056204531264039955407511761759018570053448796261591460581601939478114371677095820103031033587703354959588356826679719678868955765346214208319357933901603131472324417751120024956940384419862942904722869892859818279044423136603709837386828606561981575140531520263329540636245157494445294084448339397681070212904413877212588445338352449325004884664994294715788421045769255555017831824974084834210955292267099127940049740369265673659208075715400034015210312480198993436004070686404559111423718602190061937266667121179698448901434339523205012624512417319168199923036258900551227746598185524438341934759785935090498758431893267268735675616894851006452812487103399240880147200783584239185136435780033803519733499117656309371104515122564006508592630524285185878515901776886327257708797465550817551309959111324416951106409275128576659033546985739896288830578243220450423335425258330987114143184251637025789154708357762004965110477262929924875510152007666825182622749858576884759462622236950766348025777021718538132445749455797249374286258941940171970915401027240026020979576180793531735195404063348300500570450905927077434109932658913475902297751159585323847726476537586510078646729194934609885522213172141325876019350878683459114136459210216149066305681898403664324935406009463129235829850154137589818053048462573180109847706695153890077839015264340712580302950730206137498424024329330498346334346931864785104638958962389099878131443828084146086042009524656041470090845371081327570910181812098404490045016810039892747444089536108330720259267558174627925474358840877954101079576825388764477027212985420043548103300435870628938113776551772213049884196690198078548563799670611525868339473645850496450734201638983134187246009713543370695141627438447889498909214977356586388789492761418605697437197724158460729964707864600018872439622792738677826203364395404084994405877910273774566513603304482966383346836331128732555289462384593310291225818042900866336530142517114351871973036352665616114944860498442067064462573046269)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [8609116764865172951459555762766826943852716551,3981527350535791112,146892432085930503468685570847589278227,33650464503393553621524,102823141909,168167706273830821572112055185643938331,66139952339991751073618510261680131801835326153260,85080734143377154207030551772196119087,295012731600610368238527025,277818063068330149456789276096889233972,305894244658814945802494518,3733767402735228284338795323960,2047282288190812301547500559860902143992377,241813648884704646470443579,276875892503018377040208445,2069121502376488532259658396730630276260414,2900654636356608576,23762162853617411596866,3723878398533908695342758240835,308313424697861878548537924,309522645521213707139392070,308311653612204229507719768,2535607095586705494855033201242,309521317409670403855229531,259942518195924151414202973,85080734133502650473727616095751119456,27666474501114692461457323891499624,20690335836329124686317168169493100,3369037809536082541,83086567383553278262497110602514604658,9817686608908242480069699531580023,20528274693987530789730627412206203,295011108088938316237152893,20528235079903912113953252200718977,309518217924320462598316675,208701534226686264848368706165713478279,3909592909584802440,3050430545678742395942117089932,152007544974750828117974419919874978383291252253352,2047284952002013639084030076255025559806641,32470161148255189770931,37783490024808610931381,4594166460012503734,33208156686498232378041,2535607091159018465829089354429,4486128434318418623,3763492480381300687475947512513,295011108088938300935807687,25475914766627096899847910121710280,25477232093217512236695174521987790,3723878398533872721521858093775,16771407327461332594139393022149968706108170964,16771407327461332594139391546356399613815595739,18466323858228413650384898394171765031155409646,33798488866542830002932,16771385549389606205713556529441638531110544119,10214966459026624975600966478395274782433780495,137392037848919196018428872005521506458925913645842,10385831803406527768505412305593116,187007440781945798975821441919410246468751709029779652065849143393513083347909412112180060,10884026937243248534613395312752691284942168926,19960208737324494452344765805175649,9318321265368873911149021615724841558600435135439221465964,30992789678531565876357098164429677,2387020436816935488611519832943,217135016478381409652224084068420905093252145578292645930791244738188756001661,14571684290485457054880344906932391854119831612709194110306715066234504874561768661907,217135016478381417687527309567491560114961554955403070996849965578950193324953,257530865419563517665387430,1393964077190173596047091837218573157540777,291385068013400438760285098,199393368086580535796344335721319244718,2047223800130499298846135365848633000633264,1225163417891516476550006426358509134717884,10304702164991478401066422056657855,11374420037250576941008573260474296566868255701,11374420037250576941008571489172481544984863714,1039985999959138827778777505494201363112940,2535609509748473419240485954542,3367337155829698741366789121007,2535609509748473419229479871473,37635573774458804380659,93179248923375994982606774208737742304560321963007]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 4970668691350651208149204691688625137361950941543354831323275230857334615549930419070085635837788934187700301361006364059308871550191299467713460575400515864523595533896440901688861501042996202643432487827792144702312274580313584334726158515377306014534747647888248166033631589096264852908344969537752163526461658375994755909714394322041534171226030868680786744884983438595596626154894664477329253841356863666520477231837871567062641098759239334946640701888761470403317226309721445127478986885664616336214715880870430637470434182340736277023573501115569969551764255423088222455478423893033384251349625351415664580070817785147099721024554267358111299106056350723053534310790499366369150449310181275667956182836792373122826544201966012391021922015234473659673855206287679792507068587135120045804445572060293459329475407358522581040126854967872828515310611186557544056224300297062659981232233070419968964029640361058885627602519328250049902716915602502199722598060217998173498121676709636963988703707613046502345415701659481006039292693462986129276004085132713494982825910088267581833721287616285175955223312700986305227582184493634372130498336552509440110509483756045539955253843075741502420700867938572248900671001904264336434068680519181188458343723157847326377332343233909856668869742131579484815783864831140932047938250086614080526238307292330031525761439141850398144282757069859666987037178415759853496305071487862968689878160601708437272492762163820564302516464940473369401503378232520415269967014987988103066827454745056609346286225495841638844332986607413375103417483764795070355973351456687629234389219066949135125329810997391828517784803806663780687878058487568781642492698356465943897387825170771812654147247380044337410533155637655529922273852014081292824046155813244941519403019140416471911795128744678868978666305435842851768608611922270813865066608694684895885059306180123155490485298241480040423435289416238438265041414811073581785312536412800959215924791552975971267932142557324902481859279052110017971814107771892273190210070837037103785559368397795731274234148081783902958014368329252776161685101731356384299937217801186582942949466198255631767687626954190122737560706486236382042199368522778297939341542751348165048319080376943192208606078139457015494641761759724846350855108280852346716580513508965677788126706540720538095988082278017591874272223302283258624721662920081394401209841780565043672173034896167818777602422765383885001509681437054649320968057280608482298122955182471826070625382055903770283607709062714985941419110677134249125844329451112283116814699943025530325328995420571932822049775082617495333325150197789948429604300004990202133671866811015323834535012680136662279459531170418483678621890573413735051127665995164976878755008401878233907575871379559423687249798307159461323886338746989050860792361851826356424024543117727770559760809870883452262837106232645069539569416165029030012206661517872693886242299102289408151326802668826497643711736603983611638119941514)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [162184477164676966329528653120705012737,37635663831053085713410,20771713134087215055784415351219205,227318677565578017557153854616320648200,302259497341747723753038857,37340551996411657495566,3050424500902124420003460686863,35274444571820121531408,3723869934872273547238477407250,128159419940173977735013404,3367308141019678125708655862813,114096776222,2436534410725430145578361463841,305893210505969203650536483,864220971410469,472846642586662,225993748123297664182642430146966594601,4269801720039973931,4558164054496519212,20771653705711036570010122649642032,2476109802223759482598521218097,20771653708129330787032541903135797,302259497341730100159816758,8362062010089146492956097422327747212515987821978509255744,37340191521519121769541,1393964741804221002479084519859043618006093,696978715322035523773821349377396588553297,115706864722,3050424506805154581182138688595,1911610333310511832769003037780,3387157494051966750919270114389,128285999087451177309632143056010093654,3152895787706754136,302259497341747719458071641,58441194949686898074714,512428528084061,163513948826715592325604758328233829474,2535609513438380744113234322534,35274372424054317786215,35274372443847674569832,1377623212498373719080254356883194757391471,5397422866262004092265109251983708565042504816,30992789678531565876357098969736305,4594223630059447411,27747218134252147844213,3387150244924393752633693906039,265991427100954327112655993,308311653612226236653708410,19797890041791246993900453969011837,2228558057861086761056303719550,673537787874804503356079238155049786017769652337386635,2079954478262363281442927649938,3723877190198438995841274094739,261155133526670056931206318,2139353838155034741221621408944,3733781919438559667073520116913,6008056057982337377298769335896297187247231964592604325157,4107742508908586280,2535609513438380717723344643369,41525139137112591295168047445915723385795330331382995887402548305573586235,29856974738307892383735692444312892,25475964356764217491943253638817087,3477168185889269056,296222099457449857416766789,18256278286563715567167150199842120,162847711562510269136046826814946321758,27057879035472856562640057041158375563449534454087582586416857065216681417,340173939811226347890188478734810628369590172918620323886496777842554992469451,12550203218974229828494606311306540654819916949615681210737870201473176543405065253554978583782873,470417969803071645125417827449592923951674104429275932617752702465770912518385340695967448831591080173586901983438335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 2625210096548213007671200642128674630306378005531269022870284168599135778270159283235348548571518599421026628328419140703989995293425024037824908450353146027351016120522291118134489804170357665885163656894640461685644006721023546607744340942615812010929676368832864457107467492872326215038592874669263845815387707716298881465216137121327934074454696311778979266428195707467485382225661845129361435730684830408618816513081877383254957232324945789366629057194533637665803233924262111171108252954931063761966164029925133918000772393935559528730898918002525029969246926887471471461154946432206071222581039233864424396459686093855193844779301703511156837633825038930365757026509413975895454802634303414752803762883091356619748679920891817367783518895305096927896648756522595944485336764400696545689664979783013335256876820528658907098401394943026185671189840050386648242516878597243305579859014897194621521286673906925459484461206071824027440964365226379666329408961037519113204027555924521292819645062575457218595205520290924649213746612528514782293667348319848309092631793263624126008599062020218531564436405684865657815540401663497754313836090487128134909003056359381656902050284778103079574913018518120464751947138579919114566737592033502511679610438456342759329575212008822067799767292028366844207630846734671470855892576216009480765760513519492999686385082271451787073368202607643684326839420541772407486957647031299808200156027093274005712257623692484850076107870140430119070543698177311095419999467110329498722392722509585025297997208669105131695485316278300777703939100489902016745113429709906980809239212286899659756622777494373630945638207170882274758791215182725794785537978134141260450422516456231916535806205592873613946079172991665730436014977854525452203406525814590510878644409522517697772436933597202040930769441942854943729983178329093736848432461690815512095850603869164489673221739089239139996026306890548590309447648635883040184610668225918030386540898107020713560583082458676310730171772363152568468623827522959478735167030961380145847403975034094758327786027575518333092981471909256493239844802263052029094885795437554358784915811433928882183194380854623467788292834302676350616299115800474651795764651569484249041135191216530608557933010483568651464121249499261063481290137693294148270461558991276463508097076776409077010646005746028878454077939146450572531250038469274568630902101319023405762197946888784590714634016885898684612937320268758778977375607574621297978888322423011596901036826090859536756775250113816867314271726914239179234165590334013713551900537960069952334333771811328717517700451421714434841463440010542069578048135394745273531498543628655931424786099343035704601493382891635544375097915011197469583424638118488330135905943074759868009762000209299689999365329302578983085690362398089051526292548059709275323771694215258201640443227971754473913661221015230265038236451776738432091566557652011348050605025346333881064545235526636842981374799923858642199396298)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [696981374102783347463882910898697907349118,2179007819424666690570567657141,1040026541656399182956721116696906929055593,89527011781667726060814150680495069807648419489687,3050428136091370625695794997152,658573108305156260400954346303379627886815133409388462,2864621454982064047,696981374021653717518251031100181190551484,2535609509748563508813944891325,85080734133502651802055275002784917439,5709649635920062280552764076766525960737662916,379625583609616523757004742,30830530399284500837738250574931911,10928590305370274542150249050603485685090494420,120903798879048162997315544,10151633632257964753967335595082892006427267026009473558496,151279871043618473493724145106590477321612292138983,85080409327713050205361769213288130538,20771415989786255937234159414192113,153191100040461165625997524658380300292208725873024354919626450067875942054795846103902207]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 13112789287472527884729335138036226522946864889078182541769563422516832768816193801290897675976348784193627356831899794886349042033461352284535313067030407225965034301092457068917681972340366403263649988488806825856391590989291346801680556813994869507519592571306343766330138395062411604166282349128668699386321777538348954862582866582265261848027370611686103139481119058983176395462889845100772196712816954450096169073416534282053483208061311172697878392411947104282184622022032447823629865447322403716182003478462186331116955035181030784925531404991382754754105567375998801087786100076806129112138127575508034591699671299812922777987438987346210864578156253634536768467757397246325071025732116563016259234711499727961970774450926792807405511826771058608604303965905403562548148721050749629503885694365316010216067987291775712581144687706530146815023403447119765296427337506437840102908205418698096837157546912271920062029392603421644638417072528410473751127129537314304908931762748599463029912692124900969276750262938258870948348734865889310972036935267311598822303332250560774115470606834133315802180322528241769576503667076370990462140740876058869513663669759953794175457587078426047091468488508337434111608138785497254383656913284568383660153196036802325055595236776240875772932884292987954392416957227569631976063054324967847548219972992748218204099986848069287205053692122922823354960173865013233866730379507975452064092559858683261361425969018207987365755566988283549751345899687212812158978917036877975780200139586456571691397720546105121706693472679366559085228083826573328488048319838424484575674329611532403945569911904162674534764126872047249367726354790663808732771440555990887804591151673637391150085593563616908892144783315177280738977067152197545783985040781995737552736879323997598507281934521749802252148733958960737927013299499964886441418605091835688287664262755580386852111629915120705249682726988876449575426374384493426840510859471191829329201960304701022834063851327886803316346822722663584278229276104066578872686805737729830760356474454424405408694402209353498417214485662156557975837516801041155765678246216835767075221235662011121449817459257273910856328235658869433824232691642833242221526264217833146821751024055587119985128948721230105965627912297501442212440351646946018861305336797790444162619224521487643963643675036189846609786649574746056779588313480718164284628691886924687530266350748723516519158728517499517324655521008203538601796767910229102970803425260771321466767606067269646282500435536091983883441458038334358137203648565307296929505784620160492306345379663878095206370546557560774966482621328850649740962036381490762998248398457868591222726798359135789073254500643747289940777197000496868583262964476293984001225705454043578195365728687630270874284)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [419654487540613290395801731262288385288110421590362452373532715063,3733781910583041524623105075256,4165731414562314461569007929563432411036322568570751676448205023881295,28162535931352711953448763557828559902981179694697678010203243468407580835,3437809557915309924418721894114656376412453086188073044778903440337086,2535609513880561791650951243970,2535609513438380735317409573062,265995560126508718927522191,6253339164198836114057822533033898344973731814593246931417,20771713134087215073818610707605978,169497097697633707674127224990917896670,51227354433116865625502742086367948969446849141958950372125161,11419370059878176188968050945322726378072746476,127330231038771996693790319224679822006896997581073299687638993323672181250107764444899839]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 456184806214762665378526989929898372721741706111583841650249779616925090420310243380664125131712661854061559252778431055719368391104912654735132509815978149109451358926946529550307131392473539219507536698784012146106575615060665023300235684070898082976362399725430278306446726693610154835365273604864361901808513720939602189996206558410073079603066213945340210588086001524656299484778368042310610131938702032648238841386938510243574530087448192731440680976092961001615547119432409130538324153387998052334237804023046244295159727104169746628821785148358264858564668185245078684893901768273749890106021140439628322543856678477217488767174452451806837074144364656691688647420528622034539024006050300089266442832651291501652140678565860717088137428844132981550277695663074905320205212802522409929490712450372744814663193088916285998294669239092080019444241732542303411112278623294906586236853576967503913067336498160209559460446775032911679685989130929763894641343537734307099836765185203055799935933499874281615453364736106652459935850275357928728834777040674560283488508145589209737305256289218324021766682032585646510108234118564592431101209161986841266535173443520190421729338132440568538381528103213111699043898160641263797278794608294228372281087755434956257780883541235817817780418084500079445439553653929493194508132479393205264312159706857744552215289925421418936997123546960547167471963944127216608266321775621297230596767374658800423051536729456082442472365304955924419975120699389173244651110233081564999558240653643014821092114303931519951496645575016804253841374873404666554940855355733957829393026355846609538701272151056181388805147359005144742672881012956271000191422941144920132736976141424476912558653172026097974443550405754397203357746331618986506195890827084589684880168973593245194453810417747612916752305159097448693094630031892608538066070456298281687069564291646508903282781053232296186909004840694602573718496581203204574703391474934045376925314580089850254417167555999499231668368551156114561453648996003522906101008734254631561556932460872876544801657077194732540722298411478877122499217682766528685242662141857041547712574909237534126285902799826574406104169492064569921829776086943254566524505974936602559387434644749145516094527443190126269410098013819839923578626113015667145672846171034469668314516153898772180366402555504019944825587219777857856924566182750152523845616040369567583846064038672477606471634662566551065449678552789211302931484676496402968295882032026019004263887411196541628150716806273412595150346998079700140582781070307793257423051971962119764475758053952109483580644092886180172202906697603457202273541056631372638356130133833436598173648082524005213392742686469021318204127844815985363875879592820174327677545)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3377211657200881565926217361989,658847813905863385236999176145090904468043,295012731618618159744035404,19797969284462345950088678071249485,6253339164198836114057822532915041592911638093757415566042,3525801946881099906468214352636,6253339157256301770875959739650559362988561950452469607361,51227354406178467267677378562960907077857517933685491829451751,309513495017317664118582248,1889955792607983055504720924946351415566999531421277212819232451681978596802571263]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 14595486141616852775107063623935055356008249410191837688810091707431623348708375425061002812068600408785355933667050855556505647054039747132177579938331706987319365529412469832882545130134151043543652143158938130963917297959258130341265497018240046750042497583252750028309695496245794555349967492591578739571571234452628739825922447395928346478653882397738959757319107485673248321970275921842298026098271507943639067139187845276351691195271015585988163903199740488801356994469205007164778543747743214067077707609915579088236141197138367892803336356074144200775725927438377624515057260589160346528493636814617886988300975154689742235795929765270359800662025980565614399979245073508821928503630642725603918730736650512633834604496300405701573373666957553674685427094707709314749780177898972731028898389764322391941868813445662272913141786275398742508406769618849169696937382118366747875218406812323995647709604525522032415892408690495743438867267958279638254781520526201020614266375947936389954416686441843763219466012783069237027944223507092373165279609488132596360021769266818723362033834837633931602982106392547289723684031582158259757107499470760425911131799653672629242939686170894193032960878585943823037198220862835594688481995954638357964158196682648299714408103521717758179749916592906776809820314151043591586860227592892947015349523151293522386862918752683830598884022090278118009085874012593232081023372930680483229978383798273437528146411209163526799874451813658986841816557978650488007953161745037317519815755761977663365522522501937035509785595553119529588741700023090666206680959058735544134585615657580138671316275727068540113636020734956784038458216522800237132310765938842408180619490990004521003594333074734124240582226164940192442451897138776226473695531777265124300673245255770572276211835086205991475323536508894080241342175796837885461688872300372744374712036902161231875750849014863043170700464444637160458737973909372023846670482632471227515815691449797642174022388297786765205657603465142631641918371407535140081966595507553071854021335690980438582455034460367998291775798732281502790155317734315047984259740391183255336285990181763425018431340155341677709837017301008631810395643534700497308373125129665927505093981176167413477820458350741002143817460316200351476253678714111095674708003196511041341511858419420067920663484381371644722935730516293398164608140024692387932207056608843313534573021991455060050281689363517109403811357867804811442822916125319654579116981042289397487593324232639459512742949025033072547348963005050528202600576385431042380731102312511370260053448269537502655277361245737073096253127853137572992209428677070396488794907475833408998387847976193029879622727754461064305950378401638355991567649671049920253)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2535607095586705459666366147677,20771713134086034446171294494174303,19473341764272217500552294321597536,35274444560822589336680,2416730996873926539914798476431,3723878398533872664346716023962,309520579431803472500272284,37635916048028336598175,143573987109859426783292477270082628770,93182014782075601641991000280015364073125306313899,3260969004756774060,295005056854177621121871028,37635663806857926159542,37635807867068273142967,6277865081356184566142751337950961747344009166211897371841,20771713134083672740419935598292166,36011359356102146698447,2228553225847157128276899802320,261158970827684766871891209,25475914770253874358691797645831435,2228553225847193157073919126797,646587696611937878040998339238588921953476108748205338,231612340889211071657205602231156837460614716063526718185063795810232600505695,261154690570570116933528929,252570844993723508733944868938359680356,1388501613280131897320932553352704697347435,5069032781183353484035836360945258661306461251789031625713718275222905,16772022499487229543104469770582475816322149754,20771713135295107641551540827729278,85080409327709419738482046385229802879,730412125296081734778650125705778519507141775325277570,28272990831202523395442429072765406496090402823568678609053205558246649238,120583742864049633559914492153581077982402914758099,1897368296564417099020448951253196739945084414397218529794674480279941662669680089,3451292826074526781693237043459520130560967216219996681750758270578175]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 833607462273497313323554441123343601221380128596433423391530985715997811664569287621812581063588565941672049708872045122111284654770374305946228125544855889984124017674281904605282256884981649887229870420615237248766843408210709929339398088147855816130616553430734603289382861034262547840557826015468546992460109115702197424529687799385107416816308762966739160801199582577092717677911135829079396023184094020478193265217146879530702997668502106242066796529915960232890532038196600578340679482336303935426440047932556352659090662326205745499233143251846380752053402434572449785208945469709124936210357130570149322953334074133725985231067941497241376671966641713459581999171862797181022103903379670907253515792386033440614889820962886846739181233108363204914167361638984137834513104963817917642380679430826826016097401855498791188687151281826625176859418817338265708408583300161249811531548807289440770464078493402177597659911939238572136982485431148520005880475033113069278240027565037626683862401072208949486839599851261415609401016594224613160073495964902654099751032659293083084818016145510184254740191194322591207808898693595021443950293765226243789437985911760520421001312905899453831480711146346176399699049229669709788281422559746029219220581968231158358247411405798424604273211982353865101171677192781653997772370120752182674408943771054532824646058072765380622258571955518645988830795959043170559556079797886462151709261010123360214162455839317822009161124924937965492043709116022001388527527887444348708478562850792147788302753772017090859368260445189391335094497982950762136820053668627028529493840990685583836473287508640560226409914491640142165688298212451127286559893375006047325073863783146584695854735324618718059276737335694460951763930990047120397887806076087791685082128180980874572983096553555155131202737269518817343021394834220625757716026301853706560599262058172611014198006483153450062964003339632001721973739966666134063544931270634607222971880694364367593119193320206857411668512711818903073761597270666214988889601338349684077203223046000278432229343126810800701213498098769893896538828269310249837477386830217310337770056817880532536934206488773362229391601513163599110433630669952806415967406123586163535917732195091174393277153724596289353897489810434091569867019548661486578692706400130239306217044384699980343912362373995074669226057821312780816494435303536743473500960010645649460836351671502919863953559362204192761498223838355743656636071911330935109719648840769009881321677372752571910640475886498279165014700567989843399694777796513845676497276239696800605309060305409328633237932365363105801942263207217593926051510991612116489651484509874311677098666938315744288269741325370351325723055442659797747025479849870270254298561382545433473574927497129944266795759465304506189951339673385069307723336888797842910387016150254549483536125)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [275160580959274943604685319674408873473,22828256851946782815527547550288067397470450877227926372772486005849023681594942172686,169494825839859850747184156176257068564,51428270728506546939852306853294894491527743386783259010674251,51428270734499800180713780705895656132976582420929174953307753,20771713129248412454085742837116529,230706942196453698337878743523864156543271160768084613889684448192192921612032,2525686645587860659281306332931,2525686645587860679074663116548,3693384937730354960,1393966071437825365387176421834016080834427,308311358410295443220344715,27585225991437814761618774327340941,170161873994446093104884662605880504210,35569538438201992589228,37635880019229707382702,5709671415985387214280922161650049456648630191,3333000207026237361,295011697790203145453449140,20771713126829232270789476226215865,3763492480381300689676313407418,20771713134085296324112199046672318,4594197233455869887,20771713134087657903736380098129857,309522645683371894986715077,3763492480381300654498920673222,3763624253738522689202814824391,58441194852920746946504,162181069709958823165982806009686142921,2416724947079145512409830961107,51428270728506546939852241056509103138192034648333775133618135,745377902062350180661055858392793257628418524565352409,20771713129248412345909183505018843,11419370059213399892184681947863272733923815397,1897368297116812941067778278522415355160503517669044333530393679372203750961852407,295011108016880720856887292,30507200268062902109824331571539966,3459112001371942911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 1627718547536380742073572229990983720207341618651487979089758863948021222349107500241241986151835272297203096249066298388349805134747679677974936749898443810883906306636345110193807388154150024075424796519717341370016442895801896334503587168548410881623099336050621903381915552937052122604009658289980229467870189518838191666689282817905829358416190235553222119411874159008666988472816951177839451370521805544319859421514125785391410553771359201008982992485179532965705770186717037278423740214946346150440906290490668305482544065788097579741279880339213444359434363017775746236178316180713459183693165956386691858484551814675909700021526196999456023896090213447584954883739367975687407731066213260142684577358369106167853170285225657825499968567606575518265006780786023082379719705655236609154046781985970617268195936131752315506680267782653446725499508868934580327500234229962722121068939279795894344494537796715423004935835684438401762449303785547539643824832920532538216249616413172578515617630170170305376441850197842990171073025373501389371447259049760723835857798550056079828015267253150492943602248731797228667417456903968303024867979619951402093141568279931732156698293874099899082757822734947195853779046758772591254690318622943036306641184428095229352489289304005095684908586629249150174225321806254377023731898397404662159902809288182057432789266974413866302564713707987879623616053898248797065753677726176023640872940142326971552445903011373809307028129911527593683243464071088507511793508320839977468301044835122136929707566501122830916030390724873237662953703200138179706601069396227370963948878911329702221564850057215860695076876587197647721375293566670740738873228309263925197667649986977928449919045847534900443322297878781415214040676424311513361497493470830992818428819166318166654651688597495309877440756467700187461340865231277226638235671683469583155104973098279861687626407122722984567369787497064255876629509889391864335006561898301485238964330223338515970992675534372761399936593704010178113729784655812293895173366368325156571808791946507165521196222753791792290650229566861481493747306436551948142414313246242223038139406632011248562393345551096227253331607198825224406011186323739973908415339880743651766275252143755543027276949878169623084237906623030320094276139933828619521049554803324669529511094093457316411852087470131492158896212503702621543552089834112739494390077657233626620097314205492550135822460353840590266567893252383554348427159000651799664317705037397645940526860975146790040559563784120125429120317014014825337835033376121147448044793468919425430967711615589747470242008784426087738922806646189140930221913927253387305007679292859324956919863946327275172875027069761272114463071065833408914608184843241710675078654626562424817507423593065842710325338613756634042286957814507869606172514667588203665897985975735267369833594981472266349108016508102542865893626)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [295010370147117771401081023,2535609512847940792173610348738,250569863037253999955964889059222499629,3773381483992360453135567303012,51428270728506546939852304194838902921695997579169138449985911,51428270728506547252193413378533241982661226668342360208978312,308311358410288846150578574,51428270728506546939852308847136888168901552742493849431192010,1897368296895957057970681104642889611562369253740883153345437441163222402302357998,1125515574459775812213600940895481980455807484165894648,3333061792829813241,51428270746473152344547200869437380167864305316554844178264575]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1817191664908172182530108770201982524301450589529601265410631930371203716011124185579385929695781502097240376213661325265587848439573135356811391642260101770327078025014008639029900933361896114920614067710652716763880625127200916807836703702439073991984723499880548851419402454353827813209171169658563354097012865993881614376661272773731280001825858959499162823730915007098296738952718739908568645389854461339657726334997907650215519284866711265766975967073122722853198374532292040669649660394836405687817765862497942357275202688000408278069528610624343742013205480440090044572321808691134597035536506735518592798965116179610618071943142755588806729868178481116158541217188903632914883303294101283245325819903005712977075759679917555979196050513687735940535324103260073634646220072968555833519861670743855104292733189617900718018200496337792397854469152361901463867910840044823257807283669766679726467579926140861902465179212294283879555819839860719104455825292439708211377247587535265054634857501141136106594282920481839039028591318368139593075639695173559296239293982610645982184317777832066722814954689073597851537986516618584710542766433880023689392630309359098039109832710894264353474433348638334886321758781379156696720066994043434638598358873866958779620892023296533623137717889317090760166710709813020913437822453279594477703163613959031652991477788297184566957406786241195286207853299314733487080505766147348728969552881424867209570474125527643894729502263801493405781766963007773224313439902268033829247700176540104582991163027573337608440829443187519968293203586472614543053283564212874372065439780588544863684717229410933209586467414125082841206534090766136421534466144123778269104049175995619995323894873804935503172857497765216263990037391375145935444723958351801169228337817055020162193301815092962924498574105518125404431967347974560469681915462478018614602516274257417582666465642478969463388757997526901427980722942709771875978960426956866354949608239031508136617098501610475222143807997495513708407124651993205882963280785317730598872919666541923594705751471809727422734474958321787642760865022878387992969192239039390529921786141213280775946486470634661339719207850374572044810985064929038928271190348847743034700133200901024828350451553148523585963066307586174026718158298150557221175391101118428738988820430732948744266643983508146135323638194484458956936442392787290984322824523914166731919013658329703086647640958870951681696411971707516379389863254903068793142296235047712685241492094945693426898410417967642704778670373723640076766694113354022098925164821426144660027905074474884466568452692955192704151817519768771547444511458613478322568680584314412458586300017878987260901086027047505120081765087851874772697956997196105890534899254532253767429420261108)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [6277865079163396843243681445045087428368068864604448633449,37635699906023689302635,20771713103859641535876357507560049,212686864563104973562446920061964497522,28883300214535773545686455465161332,275160580959274942571667651546674279030,3367337157157936372267916505722,3525801946881099906468215403131,3763488852275532122107911189117,309521760077484973330575999,20771713103859641535876357507560064,18733486285670033704824656700214149881652621957,370282721490433684027652940672783820617883909889468229433960837773,6253255348175659870691638291583801732038577010445784330960,294999742732520198994539228,82219102181575711814655050388272478511776602927838,2786624400043946248936208729233732599830203351575283652109453755179632574580536035,217135016518841074703301620571057294644581428066946837042146189127714731078399,422939871660986935495230789535917683487973817687257079708649665288,696981374021653712680776631060793294467849,5517630535910651772382718169798828264805483869804144505614,15300325939108446140682385742201980974228997117034676746153265971787090850622566708016,295012141214655439283827505,2416677796463207175065404617527,16949894967452760922329291900006122343737733947,252568654493521373645191966818897376064,26713858069393739002691,272041074794409155326161733,696981374021653712680776631060791145673543,20690286348951730211904951167791946,2179001774795802811204803113805,2047282292328552606456527005912323101602647,152006206793912006289231765706030704313099193725789,206900552393192304171705722410760188687272850335633751313851347174854176343901935978460008,130939343416618824950044408346765570921,308309292032646025866490735,2816385685383139911374885890660706354344194082901427228847907184101199409391481733,16950417572040057576789806998971249504626455444,252571899154132694743625041960933307296,3621195402294604705,33797804233620110848930,1239249992925435925917335544497802065358987324662363059,80757600544274061323891967377606375058472657892299,1039003740582463581692339789492035710381356219810481101632663850882623130548240120294645314537,5069032779375180313474915764842729681650482372113012896490459628712950,152006206793912005072287189486930478876264116564983,419653483228912435172087602937498327599667814999093832245630383103]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 82294442132399264093767220565188868982645052063013220496353751257312960232453997752248072435037576425547743255935776096540191603265456273598140981442464296049196901867675153010063727155271008096299552064316824417192027373964563159742533419087902695259989979512590400584037169297815938182568697392798110374752164274075248952014199041922459205932919854573037398103257767880530349197350207633330573146443275771285313286703630747046981038790223662732553047835250593912660407534940207892597377654919374447367628621229331760697943611972125859968458300851795585085058080896466681714910567630091411297241038733706030625760796660070350328694982654528457878664582204283774650101398608186596389369300185892253301944302671084898634194443061591867238482653255859711965188352830375374158619981248933770718141145637396032211231272171300045125363485249926721309130072267112662581086739753439692892740900332785973875259161515146424955199652649968278884076892921728114032626453228511512916180319854472414982235379942742654074830672626898122302978745578173274514018926584552220853838721367996880827579158377896197627687760698090130353761178624774856034725006474085655186056052586744600145999925452377117454963732144324806238210050937500045013035389317798920235049553214673082851084876676037459673390495606751875514238816170244320493421831639702120556534933823789613583511814718046558236847514680898042182023646165822324675100758769553868536716707633898306439266674868182938860140738832037339380323359478466496787819084811263332383189169213409723861513392138107797158792603079837887743472871778200258776042810609851648337551594659313581467275101623158450844312931056245308657727293783065907311280277968270982617875542469602269370398849944571067733507263776592487301284213486935548861360700665144524178242722079009346074497366754824204397009731597680836133244789996091080198313682382455884310157422377561769631303549739763776747375789988459539356716131007721581567813880614572203239603483102602348181713234557435035722568190057601785254263686110779074173462965848792635291770909127182105671657366176561199613819637981117076991355274807294399383076816411071899661355715361082304820026628755008588862566171768507034162909838745956028987971599222492084644310879964606473597090678502243123641712746848544170313613362991034706874475336368654136246637696465615161289195161467964422014313247967504362134703671948204666925293207267271035545738314558830035943259617933935596574547267866230944613663936293008214414797167544748172155323819421837368518548773807726917788704455237047325513513658428112548479403629125708995486403079279775834400337461763041586701373600644871136227073558343721416332689018248560315964295231163659997839779083784078458515955793808213920293524791669337388386644440987716197607578537669121121350440160075027338454621856481976377113293201527246978346171228928903178569368841943273994093382262565880068308998573)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [327668424520907,2684411477176923341,261151591571659518334743759,265991279761195515935077588,265991279527001735822718165,17850105204286952136353837123187927,538787542873386,6253294262484032396801238958508492133171707638734297118081,1904772657454121258200738213922574536942886349748527858409938303364512647684961671,1039006724521889451105020365209380641586780379876061922287693807991901097888854486884326454693,1808426400546502473652092638776607189245077716762923107487131058631734236524197288,3437784875346925586402724272406978266410795635960705886519718215562697,9318336232972651068844007160698746324367480808822454236628,2525685437252084528058115995100,20690543876752105810274801710052830,408134147711489352860949250753343319583166322265327467559749203455]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 10853379083957768205248824818627188577887555330007491046454614890222507389177313041896232261753676637636304453791152345894303282232195618257573192993074369617990531882018466970649010907580321885464591432223069717837470243928133849552846172943089073604608669706783515195066054448377594843702223148543918723561851813982897823010210647183986147067372076174114429776743951412833429309578399272973265976127206867856304388781368061101437406015856316219170828587273799290259102233180798676654094247740835837596021223373482938753337230618315776431415452168836913197473590726471247226894395761197921901901095275507759234590616383170509402706885530205959664100334284897068310231174237919815982367335072859814827740901704978459895273638560688833289743307120360364841918979762281508158157229996930859292472887017425200405729115557058760352055455954869163354799154167242003927445284453317565825596484163522998695403975789187347475679129312297811962277835908279524236069609245288326701545859175880675225236103458363862249491006340856696426819270074652963502573129422687559992127999885185306239274495346954726476142231403291121550680987630131444465944892418408300260472541488293118377824156514288998628956725275740281729319512634832975522047837964693992588346343711022962778712062611894272903465816490890066559042113280947277202189574495909821502223682384824571167197280593590805219341665393119541614749558899950954843378868919563169268025562138381251377073103083926476146284584223565555884293930626148066234116751510943145697295176255566732373671206749739748761492283871448706699695152723528264349231300041767922017163351514145617786513445810435075282870175572511322158163627302322713864664310795789575264963194718081222298338241020197271338984277056094677145786064360882540592823188621208300353630921481119537313060888350927463156363254460544709118514651920547840418635500665109505902716093427212874645940530721193502715306984448407006776361410429978099289502745438266127719871664942695863566937091276438313954893514427156424597474810561313500849029570135650926812370917025585744464769993248113890380349385410197911146412967978826841956962928707594812492634281534512445426269731669729406911216062800633952974227236831050233746504730800328206119995777956917524924099110257721723978882652778461584238063425635500098869695230589917267751689401602242547604090071844588775721054672437944942419101294264221094904793308956203247251564599588889038114035646739611002511888012880077142246702316346514593754886948685159970843281399939467176279180392770207705805124880333229843532363746339848621568092540435462072724869836096376620564283747692828181358935883621059179242756242040386220505005658166276873561692317838634536764931731464303341715673558682767590032228895927796737059069656)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [281711595204945775912859303,3050424501049752422387882276562,3387150242710658358597712033494,299847991454552811915327191,265987294813891301225674456,2069037098021378679838680594260784024794923,18466018935978713276849992267578224481392441142,6253294259926002987364236456877320203531831192354847602589,51226986577313816472155709464624359343552099072950564653512682,297428516934256610372696043,15254164748946138554231537517639668,217135016572765904551274863778517923546976429331669431845058111394056608298998,76337109898887377615122049986288746982367677666836347620210684,189824228813211635596965887]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 17497352281967823050162816284947861048090698214575399119974369818191572728470205304959896941102978668321280013110810955386798032844853194949126954551580308762341474086857362258903182060796145093763759223254434657864901155549665202508588965827489182031416852826580536136222007957076790974058376935106725414149834019316426413132939464479736983642989005379217732174277876448072779609977353689009953020000181352286515008284996316940796390123545874585300759963533231117356906124962877599924033039013235696693981450801069954149083969929706341586046539296199157829276805315993890721944526712760069191991516340123916725035698833650152039693068688586245279511435107182084728394941818790954011124360026564221234087912700028750429649675405358249264115895033750386642736742158625258027948607246395233689263167600842840838663873948820573234627929701210008388564109608422445613914233684997855266531440723447849891647535116950369609121640892680743394147240892868461845535159472070064799175192269626014183288811062048092567560955871512582871748846289774770622730073713316957225609522260168428226307997205383149310802522647301881247948545813701121300570316330457037351601972885690762697099794370288379826454489925127253910417121945702039775557917355430273448590391174097528890336137267439089926591009277708718846978044879928173186366238166575937693327614653829422648067402535091881139351683335632523446209692245145348690849260396231355057783532828600544917339042740371459320660140883931510503351316396238851824808124851584350307075566471361587930142933650689744241299853793553074403041474036978477623743187306827743929452541639387982532497385538832840176313541511144232808631667694968663439408151739570754122853007626740852456832069202639218782198766318341352960266904848949030296623450089537938919463803975988712946710888973844281756809578141898234878772669157539943676332116287608007747300294273397922459344686880694651061730326459422746662493213916293202114799689319188091217353221523728566887091923897440355091185508079012287533768035364732455296340254324790266144758165616005923309561983260726736775857009174713829567481199737869891447948789026548882067216269348080659785076642004857945075607863664566238693968017670694233495879158977659464545949680589452023539211727245380707582290719868424493096981849899802513914127942245346172928914075469822798674798370175187265574457902415275558608738299898064190383489962139225487278825128017476248476890968914596766083804666968841867457825546031285080661122776997460656026438138411429329248941888851992457280799265849142953612144276277982481442685271173293657282962751840321986675845114403981516156389790863849449327107537778503605187964506252668409917936133549705542160087062735217148304104230463032596275678515333346810969794655428418198)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [763341584463623411537644531893763191288890656515307637,15300370424079754899125556792084586190832191303614304331109965745073408849695316523180,2047343430893508856515712272018072604031151,34831632655246777530545,3405101791461587122,13738544065498457930364320006780606677332408503,332092512811205,6253255347079533768005101420996629955026331844936019884235,763336834360294634117854138502699680642593159674738894,6253255345616961509705990836161392667891331609187951196494,272040188702045547884984657,10385792154261403776670171677899091,4715993157927102191201915103554607446869340356600680702742772833302534931800860561050069994375661182630640067,7633334596737196977053337296114943502083814310597610164661954409743362820864916196540537864484932514937453055]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 80809420361669272527662451182356492967261929435376108365500157146389843073252530762992972529553632240265387961651731334090141461349210771549696207740884396913499906013081525951496049843279085908124958254316772915679141646232129325897152489483975098417756726156902415311808900445478866092924726882894599788956898236394639224586062618081362053874333321277841308645254059134848814754019154435261891458821166459395035952113917910087756625787023079470446204585677028698461335729134283784349822788920107543721011132895729600082460970260145242184284562349599001661748386899213045360305157407953073736669556638000763470386892422646366224692012242617030009012055770315404579277415727267293361758300092039013064358477512801083135102256698663216341381122359670277589357567306916701046754126097668649785592412209064358324580219932089395795485427433230365562815337173121822026152015111439073998385366911314910618096770784967290187388712298648179223145943725152401698040102078566730848874641227573466247289841400699650380969396666612613739092534159458886214515252731913402083309000732074046577351801128522241709358937716661885721923173477993011638935221605276460202310987893929952339552803783545426267064679219730392682850952090529666072717233782296742514418113624309837162699500217292521187112626160192332695821518862624544519620661366298758046134408370136585878097630846411028710376404030501167902292406256772997256674211604747348706415775737869297943405889321152955458385707469763936592103791288793165888842739972677078260940362116964651363038672067868529617700102120801638229354025321678654714002928382064898428631871697599788849770163536978870622406443128742432164416984375420469816599124052223914854479628870409581164232445182810888869090522073539755710244411908489104388794262202419890899095303025611303851701220983455022770701448801653719827823105365522998898946437567386607780616774574153347624057263112351398478223835792895952809285121404923653065186854724470223250667598048084512182034102016929197748303699047193372580756734260435908716033925042290633178554610730682317187204072079489141660927043237747274119369495747542287080986034742183198430061420417376579138976478722433634668225198244363944351886264433449547955041695598886477650480269551419297947059633558449151017898852577140617779297447340299253851517391453980805607444463594648420906224661099212052464017397719662892596070087800567072988618398755500091610863513585582468944207454231198776983871857434369367430245695184914842561885581159206362733498935214870769776723483606221650943905798781812633223692699481349461316927737585190663473394161305752419542213463318832917397776337497278021204486152265626183905920887946347399193743625979253404491173143695702820004246486492066958968433656258802742812885919405260943944162790581780200)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [93180765891327872354530516550591306609982984829512,3723878398533872701730648799833,419648862668953157474316777714199954154266364146875538692800395906,25477232093217512236695173716687495,419648862546344502947221479728306532922983403510047492348366175030,763336834181872265203599624986247583462152943897295698,419652076643139349367378179513250137676765158807115811481102465887,33208084960996975360865,419652076643139349367779571126819944022800028177135789860418894720,35569466310229545761665,20771713130459698934467073844198276,419648862546344522313322496297843717279558523932642286093262273492,419648862546344533274584776279615603807194769304764933512756345849,6253255348175659985026513576702203133088239219394918628349,11374430970151085660859293550414316742262701054,30912917866996159910313037866646527]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 301237738717000203943846644139976014316201249363565458371603544275046339974293375675972260317061743454626737949789041775980407652672827425600499723573479735376595583967699008707152606237330956334173902964587819078643920426401808754473390852891364447497901740094103869380365985784308350837768129584572899975367497512178307402383499160291670454975789498775278775026833139886382505553134091865651453445451983270236722477450868585213700200832302535195820410359686734617901850569924659164466952333531300890209368323952282417309474105116000212843936747824635617456962198540418360110880637563563364755700014495260507860806282595812293894467555964552303963115152638615776287587595531370763573700602372248758178302459446079345158425835036053066042154498390174957556792752593817208804267754289127337168680785660502417096272896048117634211474598556014764410755235135202497422083370368859356256010962564031824195920453578160754235732803567041274278876571961715627938783540261474771506170126153545235334116208598120131850528973533210676437756794052414247571014596030242336026185333795143858180256100835329667225314118898394959389728612259909748825136013941629989913394779600055635239760274251388979022054909178926411616399451444330042988052388891998947713005476559103536528951041662701994824646171984816123267165035888639848087846406048523527152585264440477596105519649807391309129605304454871612869593145269129726617112075432526700335510923401482334175698898185357589403247497853961612467831378705830735259151833366915447313258801863025836155847009439986514123541533929714477517006386585657126728979134918211839899968316899407179052901892629595868852399433840050258545495865633521433562417239161491899324653074955572425226333140739699664990483941688035972107170156548894470447362001969289779484557621049005899222041336183786677817708137591772698213935933306583176143156775936669444046246280850277961515011323801515177024050716093242032120539447019948345421285636050349224346081490365666110619275808186372750908756068392908950101529249224793188988336927836791147045311301330416841175811100990803523095418616160309482967443871380975237079680063746131733185360885448569862979722429601176840427735537678657207572445862317392742489911956347412280272509601206504244394608498571924841784480959235946398823024455555363024578273368332965187855117958748461174137339015828866265893037353521281518072765488281632621490788946780220818623511396324081858183142209358492407886347177170223246207327039832092144303149902951014462371523567530913722808731226459530988752508174280468408007658053148201005152009046013370782916457775794502965240472099134588688717658928825343783763058363472598813725479310031611416454094850812427791020266335872694369467461261971930695866044853211775580)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [763336834181872291788403097959654204395098902800514310,169492229374514297495761654409570434317,6253255347079533757105431855560319797215113950637194362149,30506893262560675186602127021325606,30506893262560675186564740404755752,1181545458683631847794867498575861078474025,464029343235370,464016995138859,36011575443127452581166,3909313615108521265,3909335605877947700,3909313611885722935,295010368921859365391842618,3909388382434508093,3909388385120894272,481642735680833,3909335605878340932,4017487970317319494,4017421996933463369,2720464469087763788,543190959209806,3909313615106948432,3909335605876374867,4017688096197524820,3549129003306859862,30108635455094245342552,30108635386924524420443,3549129003307253085,267189283504863284241677663,327677014588769,724176710955853252455207468239781730860388,538792912633190,538787543924072,464029343169897,538793987554666,4197618765568032109,4197618765567114608,3332927621004279153,3333035391398329715,3909388382436081013,3909388378676411767,295010370038993982719671672,261158675986180504375541113,309521317409705596817259898,538793986899324,3549056431244459391,4269685152475921794,538792913157508,4269863279803907462,4269929250501574024,4269685155698982283,2416724942208124122881864777103,4197601170159844754,4197618762345889173,253900693057180352771145110,3404994012745973145,551988125056411,309521021829217316309450142,309521021829358071515528607,393660598140320,2792522055609630114,3404848873453010340,3404862071351164327,3404848875600493994,3404994012746759596,26861179837974454255023,26861179837989486640563,26861179837989486837174,340889142705591,464034445016504,2720464469087960506,2720363298985622973,297428516934245598341316030,3188794843964259776,1822441184408178196353467170243,3404994014356585926,4629973125887442377,3404994014357372364,4629964329794420175,4629973128034926033,227298716170479831587110357,2900529283439934936,2900529283440000475,4630107279459368412,2900458905568951775,2900458905031949794,3332927624225504740,3332804475701968357,3404862067592543719,3404862069740027370,3333066162691522028,2416674169685748197033971170799,3333066177724300785,3333066162690604531,3332927624226422262,401540879395264000329165337250617145270840603786944698709174271484,3441027209422126589,4630248007552482815]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 959509143983216759391454506591253857524777098766059729008631314680328646347003907855292550603560597179936656533457286017417714134112739333084135658043676009410869758880406951155491657657292131554745698220011633316504072237256328966729745989140961030603942055973587200817090145267540376749342970288323532938173020164900886156413810888549756986234940418036636196149286979795085076067712891268424121668775237314268444641363355841979531878316853263861589648475310236914655598116765155253856681455150426297461754943807620131662119067668337589090317016292843832012738584523611144667706625896697311282920195502134144677496025482465546026191350963338523205926220818123393747196116543494443616790926833945683948176677573519637057015424395449391106402118419185692978240354932642831458903187297453408699455241238479560149855616476164319688778254758617038779748866628870194244031202865678647095840595653586118309654707939041287336334293374488474505366418176582306334136587346642771011434204226693256629406687379211730125946395064981466529744007815607447096490709451012894130060975316826211797206896186269028820493527174106283792073959960707250211820387701482226782177606529665180257808502242479927922475876379692191273766705469681263593313696799820257312499869683488539483108507353689326624229019269703661727648237814011369040634840639050781047484645312134876432314726172957816525167279979719707204410199274681374582532010911065468098994593495874029950137791835294237375911031683878692540738710166662267297357371463962961764705771955707318622590288406801978041164279271795754960009698298385441264430909773485386577567061302301329345151592739137416044029665185751076704955128972836079303015038362419339878175545757125424937485165880745143830650346101346849901811416748028137913205491922309775897705891330482747066761600281967084798884719764929092665136902049841685831502850603004501568457767143571529363206169856865880389635607072496877252661065759700630863084147834142597570115294095884226056717621705116240624674253379189386956246164089102883897394011818281526337357487857092373976946679984778981528949970139842366050428748337120559685164639985349696221631742470602088591941039382336784724327271469173268780899668012355748569174526727607072443015128617191671107637432696774664424561477248586413025869737108792863984672073986230248083314423843398535114022646957066705714348432366279192213149982450393010032459568269882544940607243611371332528184691168274518835882710535355689498679714149767418404020326113568641612547353946050385149674676622742588224898017485183383529893474266068950142658836505898182069545246064730628804842022520226577255223391021097706982660411037780995367387171077471515830246144062633209588310012570332465877144974030017132953614912746910443501162788853608908284964898224798169832223732976500382183706576939867690824868106075982304703883254769331853267004204763364077866333442941751727752354542071679848337521215040635362142785446301290625366441529059218163451371304183968169906512812376090734085439099824828134333995442796021188095086204547006195387880587066182970064172612212214684583199256297375421)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [4629977526081437184,3404862071350640131,3404994014357569030,3404862071351426569,2900529274313129484,2900384138241261071,2900529274312998418,4017487970315484693,2792522048093437464,3441091004450422297,4017551756753845786,2720464454055378461,2792359320372526624,1862040760768021310176846822948,3441027207811513893,3440890868369669672,4629977527156751915,4629977527157014061,4629977526083010096,4629977527155179059,4629977527156227638,4629977523933953592,4629977523935002170,4017487967631130172,543192569822781,543192570936894,551988661927488,543220756856385,3441027209423044164,222465965343991384744148549,261155133526670053709987398,295005647204031185825709639,295005647204097173703245384,27747218096864454393417,295005056800169633320156746,37783111678449780801099,309521317409705588227325516,229723652944902799149252173,20771604159083880686265386021043792,309517479982482315373723217,309521907705524752689806930,309521907705524744099872339,309517775202445088764477012,309517775130387494726549077,37783219778036588035670,309521317301597208548687447,309521907741557939702283864,309521907741557948292218457,309513052187373504032685658,309513052259448690256658011,309513052259448694551625308,309513052259431098070613597,309512757039468324679859806,3404994008987876961,4269898481625087586,3981597727599246947,3404994011135360613,27893711073366799957607,3405128185109560936,228505427822304283288059501,3405128180814593646,3404835679313477233,265987294922175630145371762,265991427100947726281358963,265991427100947728428842612,268409573888082164520533621,268409573888073368427511414,34831632582670418067063,267204780931709796950392442,30108635455098540310140,552017923554941,552013628587646,552013628653183,4630252431102328448,552017923620481,552017921392258,4522104459341282947,4522139643713371780,285334240503034159461449349,4269929250501967494,4269929247278513800,4269929250499739274,4269929247280348812,516831403196045,4305958048057802383,4233759698275679888,4269929244057288338,295012584026615990945005203,4269658764196855446,4269863279804300952,4269685155697147546,4269863276582682268,4269863279802072734,4269863276580847264,286545526587043738820198052,4269924866682535589,286549955228785302863789736,4269788517574786729,4269775323435253418,286549955228785302861954733,286549955228758911361662640,4269801711714320049,4305962459794521778,24794892168196845518517,24794892297952102497975,24795396701117885103801,24795396701105000201915,223678138114762767283830462,223678138114762767284747969,281713661005989285024939716,280502669871779273676963525,309520136601859309996359366,280502669871783671723474631,2540322671742041800,3693261792425688777,3693261768534933195,3981522957050461900,30107626648766975098574,223678138114762764062605009,26861179736819384499924,280502669691635288582143701,268413411711666180753931990,297427631382417280946880215,297428516934219210062249688,297428516826132819005357785,481642737188570,3981663682461056732,3981663689977642718,3981663682459221728,3981663689975414498,3945494130235162340,3945494157615578854,3945494137751355112,4017692479480086250,4017692487533477612,4017692479478251246,268409573888082166668017391,302259497161586142177214192,285334240503047360043433713,285332469507516692287602418,227304030166014491901705971,4143749286165004021,4143764709392563958,4143764709393022711,214005550966207418919862010,33945342142012089974524,3134881389465747198,230931693140550125918076673,230931693140550127528689412,288967807336567059718848261,4215751927169662726,3711403721937436424,269622632606972247679155979,309520136673969689182355212,309520136673916904034287373,302267762383909433500450574,3134819809297481488,3711348761386598161,25476885430105614927380589228998419,2416686261009979831313793171221,3188924607005867798,23761586234516103380759,228505427822291087000518428,228505427714204695943626529,32173914188804359372581,19797870205722967851824703669190439,538793986375464,3981454772028718890,3981632903649836844,4629973128036499247,3981454775249944368,3981454775251779379,538793985326900,262354761052225875019611961,262354761052221473750302526,262354760872077488655482691,538792911585093,538783247908678,4630239227298987847,4414004872534048584,4413934498418933577,327677015375691,327677014458189,327661982072655,30830738376838321070445464707153744,340888605835089,464033908146002,3981393199377563476,267204779508510738827099992,3981632892912418650,3981659301863243611,4630186459330002780,3981632903652065118,3981632896133644128,4017696910007615329,4017696907860131682,4630190858450255715,3981632896135479141,4630186444297617254,3909584125302161255,3909309213839212394,3909335605341077357,3909388385120829296,3909388385120436083,3909388381897637750,464035518758775,3981659314748145528,4629946733313408891,4629973121592475517,4629977519638986624,4629964329795469187,4629964325499453318,4629973125888491401,4629973128035975050,3909335605339504524,3909335602118279054,3909388385118863249,3765255604858535828,3765464512067813270,3765460114021302168,3765460118317055898,32173914188804359438237,4197862859297275807,4269924863460917152,4197862857149398946,4197862859296882596,4197726517707554726,4197726519855038376,4197832090420264873,4197832096861142954,4197832094176788395,4197814485347745708,4197862857148481454,4197862859295965104,4197726517706637234,4630212839019921331,4197788097068679092,4305953663701499829,543207871758262,543207871954871,543220755546040,543207870644153,543220756660154,393666774581179,310712679785004512639500224,310712679712929322119512005,269622631183768794732412873,3909531332636327882,3332995813542215627,3441165780369031116,3333066177723908046,3333035376365027280,3333035391398723538,3333035376365944788,4630116081994842069,3909531336394424278,4630107283754336215,4630120480041353176,265991427100934532141826009,265991426992848141084934106,285334240503047353600983003,285334240394947768404557788,2476107382894164710101504376800,2900529273776127969,2900529283439804386,3333052994590621667,3044734649991184356,3296967015181074406,3296967002833043432,3296966987800657898,2468265085220175851,3909456565845639148,3693384928871071726,393660597944303,402469310054384,3333057393710481393,402469307432946,309520136673969680592420851,287759176700890805498822644,309519841453954130643533813,508035310174198,302267467199971058545213431,37783183744840985624568,3188911412866334713,2972668238117617658,3080825021809442811,3044796222642995196,3044796200899723261,2972668251002781695]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 6424671583089737589086130679395169392924766352727022181211065095036444862943228641562999973295192902591855779191107320147276380216436543277707895618695870353613523674371527630066239564016321092632685484953491044203052506582715800178658245542151543151611433085818825761791287752689757463731905450859497297755276894824138978698247434188531364321701479495273198398757607815671415291573700999405553220607809603905874949970831745073273431460518784006591997259944692231450064656889957976096056418444336421254436576370593337512871459875835781432232582961155595371084511425446882230646860196962588329250431367811286297918231501590570408200862593462483147604377538751692548938825640883273673086145914920051075747977325918487441770351199587425611315749209328945729547514765428224793810149393505116964885814206729314819483008452816505510617003913618329256200872862258483359920990514408287332019327259506540656729125593716026731969912970735653892473111341781889974924117464887696279886420155422676563888718303063272690062216193258829028251328881980673502507821756028882165889493306813056906292497634385497490246821623182782504515701187301386716502087361968898886053663922615054721002824016336055589733255358512424549708059845611998925762430607085541691710805479764920204361022396706097868748046451365391890571055615623947265928977141187649355696143169947329699940073120758563380385112197948003693545014532224821585913733322905299501912379782200834421270618465759512533657157192244893971706589719998527388537469462041011474023441403367484162562752673681987593204526227179079238857587465910058195247151299487116116657487784847889519432420535267939243925051183271203114635301683526983034085557570377762385185398067535286444857546365334174884938801398444720240064991138428143914540876421802508788113384726221493557808962619966361744369960960619097932432915996674338129240152972684280663606013197614261571858659778545467002244812513229881663017750241945237996554165537128730661309815828435128937968041814208188137766104423546218968283295579723360188865264331986568715936660281639713149076063174701570998917612799562685226252239793808780508630627013873644306130254462489145026304095986770666221469657384572219542421078169744713190597365898608567698868582913312886158615717532406053861012704971805849289917761841605563943814165587005416154127245800956283726852672716347846850627254938986693146635061596014259242896055145377242082278638887307121382831008715294817580030068087825243035996293692542675859845752824329214867762071901095983129131182810778827256407425678990233659438878099874291330417844518848759300634361039148036858806832764118307339558486022086327275882514300160916222844775663897544906561941527501755798282712117643516229306373920132804244693485576809301291464206589816543176514643258781280913003558598369278455926726065926439207251470752135293820337966272297953238031163523542840483571521815720298624096268996553675991923332587854775629439601383591301370684380559216174611963260913981675283504123534003530644807775462370225934362709135504173119430400679982100775128716057867116392518711441908726859952757389954300148480985471631399195978968203710060492793436224701391111243805393690293343922655077409959797838856533225357865114846913340359898757579448763984940211341600203788854696839524173523485108442950449855671192022323763056984466720721596714329710912102621241818007424510180246432397012439324099036495768353015567079442102438915372065345539065246034816052590617077697088812058033147291517309601090423071668306558432314821894427363929749435493600523573624296598327071456600187254875181515340990113752197801350171158250469881148670326372542919912411087797206628509252421568271325880174985382249359654610489819918820297354647348877128155560036214664658719076438224784256564159485507024619180934430105867550212192630968856322202411958445858980407268479509547861358769098820026133845058010196754119456935222463728820424701)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [3044796222643257344,3044796222644830209,2972595670350184451,4215751927169204228,288967807336567059718389765,252695900208876776013217800,3044734633616621578,3188920201175384076,3188920201174728718,3188920188289826832,3765442532841111569,3765464516363567123,4197814496086474772,4305900887143366677,4269872090124402710,4017688111767109655,4305962468384456728,4017666091199184922,4017666091201019932,4017666099254083614,4017666099254411296,144901349133823219849134191889670357028,3188933395314917414,4630120477893869607,3441156982128525352,3188933382429360170,3441165778221547563,3441152570391805997,3441152553748611119,3441152553747693617,4161781306925269042,4161763684406018100,4161781306925727797,35274102256442300448822,3441134978205761592,3441134978204647482,3441134961561649212,4305931677227499581,3441126189897171006,3441134961562566720,3441134959951036482,4305949251964780612,4305949273708511301,4305958076243984454,4305958076243525703,4305826106662469704,4305896475406647370,4305949273708052555,2139414284150363155545570820173,12982267467400806311717228552011855,2079920626715704056644019044433,2436561007091750084027724611669,278081128469113808173678680,297427630913880183925653594,14442541505098924770530442886299741,288960574339203587943448673,261158970269240612908384356,1862017788374426322114429468775,309521021829217317921046634,2139411874859382312565744091244,2535586537648440792181857599599,227302258882196275537264754,279293744088092273029693556,34388009956585591947382,19797097653767791632988659221414008,222468621639056402794037371,227299897410698060177752191,227304324917506126621851778,253896560878381844193493125,253896560878381844193558664,295012731402221048802197643,309521022027578026697703565,215210638998255837792583825,222468621639056406016049300,2139341748600753815682359771288,261155132806010540784631964,214000090081355298722168991,261148049256180663871881379,1584749446704686358186202906791,143569605772624238988365413941470871723,280502668286327467560157359,23761730499256014094512,166828499292906827820227497280958906545,143567333845580147722294597092966449336,2139339328387931393361793925309,24352170440183073259711,187402982973017837766492353,1676988604602991792820275881153107396804804,17526062023222714032383129681838278,261158970233207414619783369,1328608592659095868902732495505557891367116,252571250087309975635224767052653674702,295012731600467404611928272,2139414284445511014554293715156,2416724939404651450613618491606,227305210361248067991781593,261149820359863701973778653,2179035627817570763241108291808,89521257486989262823935126059672915917678871462115,10927887876829743997034586843118191127419830501,162842437937906643575451981415041122534,295009779653006064391700712,78926708878842812787243471179402757914303194611947,8519570758177059402889997640681762233279463660,32470161141624292917486,295010370038774063212282097,261158969818808070590873842,28041321078955369513206,287757109908769475543449849,20771623968550035493797628031811835,2535598631334360073257549316349,2535603468218824695829374124286,20771663611648611601989458031821056,68698784086178837629086685236110652639002029605127,114901268664105978437429266272874904918375651327315131871469938593728915718413,193440528647535644902179090,295010368723722972020097301,32468071220708540956953,288967954964510066754928922,1393954106114065040293544507804626042175774,2367204931050850553443844571423,35273904049691459272992,295005056259511152869818657,25476598186909184560250470242631971,295010370146974803480035621,20771544684763355480449786313720109,32910720952708175348014,286533720166363022395752752,2139382852079269301783479730484,2476109802223452991498623009079,309517774391616823043768634,2079954477524385385892320919869,32616077380308141916479,6277850110828690433699075037393116337434977442547296256324,34536322565486465270086,34536232504485276041544,11419342826653051267887532238575831983011676497,709457110850014017378176800633736704932205871294464353,2347304792507642404501835006310,34977260795473318560104,1290433157317732867077861960576318361452906,2178967919116730649118830903662,261147459050506075830665584,4522067079435600241,126955472542069346786373882226288509298,2535552680641041085551484879222,2535552680641041085551486452090,309520136169463166354866555,1393950783449644545547652123200559959687551,2139382852079341359376980787586,1214212565989171578701220236793348524654980,227316080436573298571631918611824427398,265991427100947724402311559,208701371739604289151116393565360374153,2178953410826303723212551111053,3923562764481395273483543609408822366947413656390290522513,4449939106989621650,20771623995146403237001125813043605,20771663582629964478425108410548631,309521021757291681923482008,2535603467923100116571523137947,2535603467923172352289665991069,2198842661361722366229431206305,20771604179638571621174652308570532,163513948826649093879038051512514003367,309517479477901026290975148,187397817758576409525666224,2535523666421370264075031691700,295012729672812405223932347,37044827386399963759038,284125609867331494414270913,309521907543375366842171842,309517479982480116350468547,3765442532842062276,4269801719767417285,35273453658931121897927,2535588959633141468272687071692,309516888839801699788669391,20771326746866017481438120590754258,78925370616340216666730620383106927374610141954517,2786616250902425889251719522988112538138816293048375724008350208822899247547564503,16949894967448704271987055250708890649181700569,24351954225629182443994,2069015164136825738992925721650736446194139,15253837913429559394656975781249501,13738544065495780246155582180547462574132314591,261155133094205713235591650,78926708726386342953176991670858430595962408944101,25476598186909184560250469437325799,33945288105411483812329,70000534780967906187013145861027761403607924381420580114775576221225542968106132010340441467507589631]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 197016995691120692856674831811129948616304016745399077461253928269344383062129661722929246425873353977953531245995032206202393250039207450228880115125294556269319783571485455931258110913847986674877396845949354611218788718202307983231076411336285138573224928711636364375399584208013234177752507155453803395591020928063125344285872320174024985263212613449354435941921424644638382856222367243397947994096183960101348785974966802767690603081156706553318463582705721454156501952010054755813461228889089116360964152614632872802921001103097907095922789325601156798475754805540368263074631102302547505425814702674775896769300475535222378834774917334271374447981897406232889367539513924599818755135350361180650900451478446128025250400094117751117477271369324056164933141606265280707975056149174866243131047989512010331246716856552637793755426067723708233944129026325383195779594335004411390085592204809453308891713146806461063275318311158636192683076909868750206083125190229962952955209025796799696774276234143752076437674314823213569571433973320664605625161954690690623251556106380027973172434259253146343260787223568480960893067944837347525780764096960582682941156707712834992715234235407551401959418650150320399371791400982433182283169898909342045959547928216896849798100179486803706364598448165416935052845204626070094381235486769752120707654266738367912317064981385133673900906086807169114177660423635846895451252268503397528906903517115822354546417836798560443466844839513054229760618597480758419713468183513022175760378902187441626248171551035442545827522098739997628357931637722389213806265914797480060368307702349515763598666561382334015218854230668293042124166516778784730235450455801933667403210279818917440535005485724635062997880580243217916965766526133397389146079137439606383237542815979726400918494380667809293445254250512232181955026431236032928818599154737642504898192206706599326342673659051198911867361407761392300742274279994947300247167305417126012556740798601070123211165926667849646338481032861489756972049266726263556952011500922238679673340631406554327795247028174455616684154782685629059597925106340908908097051619995346407009211774373086359540302607084796496068408356083490932178508800734676114124939684280686796180746852227851975787144413719422446379867568737838660625672667178448585026704896542873040568080008585819925035809531692752082858242399832286651422023769668277706048711318680452196289600839786451139883670795170045250674469965170998824174506156031017962740063624688134399675405082741726632449604462325807445623765526497393368779643489413640841932240270748356574374046946719005527884033133953640068757594962233384164897697816015991003423381704326455059099024991877727994818978323802026250646213282428370304679925617596213706871426874840956119686853928753047184504618229414449900468269633357633010226428852946237638906387138317000524301666840112719731459907306974973907289408438230485212246349540341886120949687698435137023626423356000063452470561589041223402789077303092629695311522361694785716969750489007313844229078544390798137862328346768232554822566090742814954650263586864109017040872551484699090083470660561768994377484264290826437846384414920032136879875811299913579126055855983363953963746325711810970413646686341300939239553147029138930438802440908424091553085508737917383401951750281187240594204756161312693631657270025368265935399013946363859125104700875242053288267073725777903895774751340849745959108093058736422998645485499656308396661246)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [78926708726388337038688330052573510942509353812502,1148849104873184454857498978314628458758679,332092513108504,2337443590205144230533671567897,83085188219319142924822189584050438691,287123064924724094276169424281807766054,281706577618392367849554472,10385831768338971542009828029907499,19148654818123022965204587353260592,2535598631332954807236491756149,3723878399419406515654096602006,5713804938591313598818724843445283086834866020333314524133,3367337155829680722555200914407,17850550866327872476104103329416172,1393940811561922637386065628196214212707311,5397422868256819770352848466716333960263549938,2535588955499953958034035721204,10392827904353099017723255372770022425522783231]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 140398729977320572403186699515795362164273608316925909159040613249709896977706531982650972246023998170238186165421454378529124408762402351986701026693667942359220274876753926100613660353035284860163086513623166259337448233173078370879027736092618999597206902381301138006945214990474708746281070549686205071561234256512794474855326229400029866103169132287901301678671955458193716537820411075468954353181058002956412476955554680976819346086428490365954935568186679735871092161723253105436997394618262850767049759121074416328995714153027184909128130498962304716167897340100812912243674987708470183801330082262913799725212252285087595413230804002335768504446729246954584826629924272092461842922330994754422928791507144655283306074933845265756754603517376921050554021429694374549319681015670327830207984992619966517857785963408984765915214329883549638809482719962730180764434668137761084891180633693904434041433071803470640855581526168598472403305827941683988407484430658440516557728230304047197262477100957810280964988633193628750314086810302927738069152793174007061591910060862023883385574186809236046255763670146771930805256156786883014373411952468153230354486123928136014239950356216059616313772166483272295844122561809410774038744095198167177574134105971838031024504093832640993231717947626286114392331464139193403714952571133550269474269835558775550028326019038744131571208880286922480989230205118541760696606337311092345780591247514940437373767722472330252085226711229779048909770258199453881288725178515032675735987693222424093240298330769564387238282750030068249201617819145240739495493512876741173944644791483101696262625025062500123507768255446470998437466539727273087414226372690453548227286832023218142479625770070280916721691513546069635266535991802870040565874931285324801977890489790197607661741134968281293060053258618441176205911900063869041142675219386911323188312928475915869419556241583638221907812764783537911310258281433808229524079237234679943879454558471532622994585461915091801863846015033828569695109284447247572497997006541626747395115382220351462643514807056260808353818843952635172498976631136498047029663041861809512829195362803583307984171075084586546459341614904663381114030800752448820741699791340326891731226766704342917972783035544188211638507949437881837223201734578312568298802098215814211971342402607855596275453107626994245206710092628541213646058114130740616806559585796478583893164835346455219295518774963887168561132924608823819493994515718210907499915318076338048203334611774458272640452284789218228723193234997414294945141442043187330377951249070641366650279371379983850479376727280805258553645585103729008016232806433441720504790254308486056539087670563823253485023010204116982138012922878090513859212743802885730838503388098894819423957716557621921831683028080849186840635608962421100832597561978235924387616)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [93546721076488264604156801840809511795058824627205,2535530923371389792445954540550,36454964027177931064472,696981374021505145368362236227499430134938,227305210901715202279621791,75730094260761243849551115246737652479549876287497539467101373,766328162301223841343420758992870374210952483712845055,74906241113680233641670487092546853260197621810434,27747831922914379166236754385323269,8519913764797082260741346820212199176795374863,696981374021534855929304634939154931467546,2254113484646101083546334440602290145608990,227302996751809671010338080,309517479045548845933937994,93909866286049974149907647263672397996089828328789,1393954103679779698685740509165739033642330,303475654573278418782078299,48598542586689617423594771208605962454692916250015,3451261545416472683036679543293388255565324313016932482006384321381820,30992789678531565876372490521920957,3451164460647615251808846254333351105437964736547798000620401691084266,766339125258431288781201196515760935809834105139152366,5394875216405514827825089873811908915728684110336894322166,23193129768417791714420714596878738093845573532520066097645610266648236259931282425343]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 1560144699363910593016232840078606150633980170659473464912610554448470464848909675012114670259835080420000549313279604251972322001889116530808473740639901265992074222746221663702922853535714990742483330665606518235535188625042191104811661404833300147092055998817541550815476230372616930699042216859386188367587741424967881758668468154435788319579050604333366819054284128620794338590049829422093942431463099210329102819376808513415793187216177275866201964220390382317224455118617268594408568525885265381688274172920572491273121004197202791108862986356427225012080004960160587911999601384861094302638465727944200483997167341177082269238794554994175050148412558693272068688110807095134334744807952631669482110796040756683831926327700344542768968457650384373968543755026479098086604253322077480558126861237860718858609252122977814677582502764955251862727622262425093289783328689440270550319011414157253018669323391761276230416910106458066200148154008295160682744764366389043978123547991615014589766503034715862906586990816794338194062257986584277188758165457172844077198490605811237368608127150327574844846280101411738937321159921001585164042548142420458713014961471349986995315857767207228560283542779887530931366322848185131045852848243478765136434912647324419177261882292379162335947412716116778002982164714972890409348626019801546279334814410029323879245994423288453182040008337699944170241312417318902991366494325932473399769021174632511952442017139126126288413424895353889704763072903042533860039758482495827822379187898114887423662788659655622327356314062257247863956152907742113311374201020278009791529910060939490633300283537713166542244587055610011322819458332077044477616692635900955890752996167830317544563549684798044656940196828523133762480131816381421832414947726039439840675796904016552721560508228343456234868503281800228082897330312934202529693891198111093916913022701260100984838484830574933413133678274689789356475399509407130354114371037940977569391001643084335524588863691887264875547849301615709035895184886267295104441199306188838302566625580465525364626646095371015639103542781115329913564325590702074001589729086603122801394226754836566024385829156407419909201751193451497110131567287362905079689281362614832511547309413361562337113286830489164944341457987491820292474266224426096881485467964806462797639447254780506888802706246535970263948175591242535115379100176674254541737140021842404990908637361780059329089208988581529253856986692733528583022971812678902236284357880248738670038722844047690448538985243610525437986978124464033422496236335973953520661719316451760347877863888705307268794923976054333927943555199154310884003471584486456770384273364880721389970142331519761172780333740281891966248753756920930223636059029333437839376962034619365435822504577)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1257898213499792208667982186031,51426038971959433709481965661802389548999293703902408046954154,51425131734599241103277817520362316565962591410342075354466079,243561192051141984841866785878594431377816467920359447193746294561,1393962748367885433997987246779476648937290,28272869498274265933829886854173981019454828033510459762171345881785059152,3733781919438559667073521174354,51427314008249434129012119806528978606240064494852064803964860,51426529370532510793916640332851077647938051700421506799650769,51426357731031933814364504197984036813309486401639822236207076,38483035798876014395818779094214134654012235267851499036264692761778934339702155503418185095335273503092975486975]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 18961744894915357104199727714114042669849765508374400406034708319478903348637173373877434250495927078426661354818655480487218137950797464579030677037171289609598353338875947517548066510022091297562580166740022737346682715242269508819251097110194293101161569378085954117989719420571006706492058965150907198860280024417499170505374979104507380433887254790479578168341459547970869650875809636693449724161670491364095508632167087251917607280176909324791906457965998441180163689904205669845188468245607646918615933764796546888683527409941599951166191513134227752013352184848118899980571576781826012927631126142249146809240803984798186434944269198796569270794349702139487438102167460711873880097040212235880199983030723433081586695033908111388976315842749661103141889944221878261535672260987718815962278458761624630582266331970108203428125193647014052923783012768349561576159227511598394969294132835835827065028824828651453581542431747196426292562390567063746315639336461294209995520891337114421543661262609477633904916316024527634677179757862195896575003406381041279850220819246900276226397023729987112362437825465974331391762109804828839315167439528177237950995110230676863777511726000821447583501635257576943595573759791641945680331493094754725768078872758968778753568987983275328630500639376666295720185236767976762198351448498970317941735369807289168030059975918214857320293878141113895847079963782448317918469282479935126877606617900360819199155348641565875427789709038452891079722718735280350511425968775488068882984346371880946551043385950009675350908687010928455756969042951638703969864031413097205692350559191631900809586332126107635854241430088456958479112718547930524688978717094806526756932446447981332581209058119496598885074274315356276106534036096944349556891698313610595645644360477071852879624192302563131239478422539814774915399001152338431903116846467160919519544456163013818713752031730739200431784086175789524616205908866374346000271012799788289563771551531853840998248993721562486732075601329166736779384026255187621117024216695694096643303479499415464649322595336605473637450515118342306714338513279391649033516548411365051874116114079177049410491770123271606544446412830534134935375842864850098272783266724946312136207851201355972262473021073265769695291250894643715942747240130958802991690728249332059363428340266895196159104259267671199863696562919035295539418387894946100851689660540554125399688248829495433953511750091312077352311169646862376432652368263198095479783055229495072837792287160090931647083443094869097356315876444029363520959428525657930831290940676585822891976440241823393196379417265290602911102071875355198996065413721616581797994864153586312263600594868490699151605909872481151662832490285)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [1862040760769246302469631133881,3783299521305050677263134083258,37767556239775679094276728672385862761599565750655287210166461,295012730825764712262682817,253228318989209752806616308317693298887,227304325025605711818475726,1307410975825811763841018513621,139582773647307166123072249124260756808947792234723,215211524946524076824807716,2535528504486444589916928035109,2535528504485831964019036932390,2179001769039679858728206485827,29598887420685462095876266308010402882842135775565,267203747914057069894879567,35445027850703515142720070668981082916350981196112,2436553755900015486608018262353,178940502614072778361293139,227304325025605710206945621,18743006656268116523824427928144321,3261533680523367274820987630678510018031645590729760328142,122302606976210525231227183333777131992,3138925041711384475638791855652166976616656491447115205117,215211524946524076824611327]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1356184001083432509806067570231682920678408523723986366836223449056367817710819618962092436562855630312897972026188120629083206869958273117079122198510911478512207719040615973390352863381714445126663313871837691518614947660104732169704437753376803412139963791358603463135631005560482663030211599382618629856538608652733442696116553181602114518803098458149309588397512173818522720375600837930154800487545681079557915336001756364995676510254890652508058830113222553213760839921047437933571395982046743506290267099269869844020646467407993014110184788067420409223606142831488957790564459831932820580982095833041289301703197616713454879705672580567080885201335012897962385859340381779861043554714870693173588217460196033693517521747736434868545597336594526723665122869008031159823069165812413681050285760279072267579639372873061754329851768843013417443229607652115927402021223655930630361689701347861339689523613352279597987772353967723355874442486811480464770748374944890176400169655948783727142861010562725415018758304555889733282155773569669895707932780610882040680124257400085034922882414780093356379989760603086051058820005131944872591827515899088958742728003968407530743394040838607646812439308247707433903047445391971965144958075674399887718234832832104255710791478649240697916135099266664853112004355622651382444382431885885925661923094403039951868677647092778832744191278312963915442074768404858046284474026446072406858727193179894751559337117768374161375884302943798420925697084365253538139296027255921336580849686415338622559030621385390048080120190156050548609311137316984385115730551568618091235443577407030686328710279827737627904475366447826693378078611662827332187987203962272458227583592216300631069908717928811013468051868368597282152696526754654762193063520580623210890495093053934866754553216536924349302589369215063619760791652274571036731235069885090340369057452116433048021149501490703275877780504471955743562701905284683930577404935811155404055578937138644782280738899322840086703003534250808591281956011304828721361867522975563498937275191337467884572443489463320426690618193698590484709368823164442347404743949132759650265381126418937312344683326403308352098949410391420079798136756990718576349617283873530022214185829996323176737312336693237271428465581227271846609182662076599882881555441861030794910841315337587341261879380739990864031757035087962462960038251700895648024688066864668930110184804918671721516345190129445591419577572442261598475822115410368356901828633924352836809147274026592397393003867741787804068333630838964500461039799639333926361233767523543229999558198395370832096506845822133665449224418440258844793427204575924616034226016244696406418720542655964187550300927068366766929883705918778817666829201421190084834191479774983974699501764272973292603982780854545953691472565856951610936916555524011231229311249)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [62868275123024976572205571,3763492480381300654491941325341,2149291208982562845188321856059,3525789856442185996880531573388,114633656973,113022585486,3613145429119376280713475611219689694617029278,143571390723706983691033610798794295969,2476107376105762890976389384867,2476175091301586310109243394724,3585247971820227239,303463109778391991545776819,309521907561303985727097531,288967364398536516628859580,278081128271184132114959037,106350248047708567896282029534594485016,20365975771641299059039754670263083,20771049441046023515519247469792062,263574018381736817709796159,2535528504485741876639500749634,309521906696472113339321155,2416724941175538743136236751714,45310163902681792685143654174770674762322265918357,2965793262138384794056219662691386190541971587374544021557232923724718,19482031767178800024514,227297536119247087384546244,231608475156271390804498020865720515536807839065895900601738492526817511525338,231608584748390411062974543092320926648269651781198117133973437820889917967359]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 104181855351180157892380951107869737920802069353124080977614810707337369898234735128598768529496218660040775980858572515643194870059416796280613307346226355129651113562637962062900981359473820242225775390866280972163773121623677387158081553682959791094464480325898313584199372205277732899112489071190264656495288399392046202610515868849871251963889175741237113940266043423584509096485656653528270805544328606961905267369955804739492864920339677163237490360531262478983837754429391276507678597139750551190459880519805208751797386826680101597818952269285964222978826907358611496064908752038485366978174867158468772509379932392789418902040550266238258709349274523761969088328207248396784153600429079522646553620626176158138761532316949116003525216377479285564541084746009258559950356914626199010100261260865376314376474540859126285019114050653354438439266288614216259436033029299182278980455281693916495294526587809077889276639691266524080541249632732680487821348894303308524014322692177533448989446805184289867729566737121750880547960082463473324248429456014466600130172884797026080715106649753753059709680183896939652567786407774377461780010298972093153323550572658281750827875377498374609366829363937097480740330065766509491418193929309732420263429007877300876989519783822847612010796533694716160746291569360846623779719928652357710350894975124937084188618558964991468934198465878403275212231683064106176812204830833665547437830107991097348187576398638479454730200137979978792956044895201972880794898972247045570068484710326254318360636637864439107283687919711199164491040140318668770266535293990987247548598501143739766860163349359842715675106687692815702789918059399633249282774860420323537380526134688849416330215641752568636092830408657891327273728556450776975458848468494451397302507348526713030256745583477118694448774912069860787624917455842133059522359001467088202393055212841937843627469841993851083022990007547603049698036717062271829478626590861905224819790383919762533827705885130191940455164746043679862458890019856408383358657203289636048711312470840960847505237103278734814337660129071072370176760334643155593393940486396730103637161177683503423700187182362261177828621402338634667412608320127096482657942277663638542005081388167455600872434787183765302554193876755859464539274124365692376743542751801939676196164956004443939858040786981519546602082483365559867174330492604799940510166859338476830787098717488262120330135910744080668272016389113299111411618193937500076251258652072771338701522220416215372273121120202278602320685456486790651374838613488257152505223666790184892870633866211582468531193965906162234680336807027511776490689042556550933051086715855465602974273957387381981419840230036075413092175507836408691034428031829960706247168930882546838744416053033482617615154397806122056630503019271478113259538946934119387989560262593045538211245172396911238155392277466124248982590988403089741406542848518504977570)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [282921259344760264836664357,12576401373706770079071150592117857,3776512047921050794838470667767724004991728837524141427821,383170293335498164294934427589270824533823187444223109,137390788555235932468236178149551065898082968030444,1624356273226471383263620123886,297431911243254758980144367,2139353838155034767613926067536,3923586718493052721020782856588813458347211990642337140054,1465880602580131108274844880217,2535530924109241540995827780954,15416493375809273989673173392969122,338256153805087557087309983703726046625200668701511097,1862006906713001397262152912314,3773388737842498116878146031035,3678387417339003421400649798075193825684084200906307030518,214420697742484223026382409168547753887181985192596532255740678972621246221823]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 7808884460574097478386644066029485564702427982763689823609422448713938524990952958598985781146765569840212958277410391909351313386465524982496487457841069228028822909665976037954487020731820876522371298307596854928863775422293444985449578300926874199910021092398115046425759419249661742250832016185349221930661940808883232268130702825252046722020841323724856676490184068074582324586297187428707076916525844533482503034610468618710940970469928804429070812285465978318168652308699768444900862994941019940250188867243878812101094089049991804644131265511212676448714713536996075338225672010043281826300189927460684041446467929941530153914755203268996266106633939746438860167020289877710200140028778961885498726596830565057552221950258682901150481084330546069592728295139675707692798435666250238687956029712774281743317930758695264761495451931384934928024599538276496314362657631261559859624939761120439424304872295439305481488722660595311742913153017375610729157091421405006546569463781072416019874322958379183761651531615397306215138529979013950710326024901591702140552075347805236179682355703722644248172464722328931282743610532724009237011816327832661100371444772185418636442720604658411257495138447084373411188125675716474465465642455018035281360388856862398230479909511667839979632224079237169470911256623859009881538254563865375876238868959089783059504940563962367359156907237878682299366421346843492930543714489950188594935857498558807085864693460836608663208389629178154910401456792625433132237905932155891929432084140591435233618123245091964579183085432271950439206206176242638839421451731312910143563595072941555733330158611183306206379267393412667326945636404783259951049804553816286669677395327858264747353188435740251816091970523264874954261928106093750543854388964576561118050637438507614537215511639410387717254418139179110148399379481853877343593692187554325086577347906641171970687049107943218117158781082675428841364267072512569780014264124297151255552521677455116245744710964936208801660735185270649642064494888216020463842894425197935140346283282979626978196663845408928961359398350873559324908443490483160829623096251026110531032738064710622499419469901719621932201738670671616853044697655337330093995863737258213402185348812005557039075458154011808703305630145084014713532855521115128186773858031439706493355527587183820482997973868736190195807032860519289534398972719717562731037012798432658876866510094710597600053690979497064978705235305936250770639244448176172342560733851479814328747719842799209438998286122406646525422695755367376458294745255791403534355161899189374109334852015466535430535607575536907371239117786013416585321691023109406172367234046978146561569710815982236602131637159536374127484406568369081140190348284929160604109836863396014199144525673)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [84416120135610191061536125089752272452,85080734133473633745173506402570391276,242474085750222638382193963502729621915670260203278202,506845536587824495547047349930861650128115839878572257459031920530,2967201732784513760310701782971826380918629115269342187490,35079786262192813929590099376147675391649414008803,6735543811396081613467667966744103789863391208,681267011261146974218096405168697724503550520213703461696262262774,43392476858963138565889174825852208773757257448620881095479295]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 1786293794455223444262414064562679802288545183149199293620082822989784960596299433183216777949367551863099992474799074394978480597089753452879850703722782079993456406604923776695849151009292461907877167402290687180454213868656533838676818507241556799002406780176509720222381634972686152878391749940527378152750179951495850145332310684407239656198550916862713688046037617143563020978488311874268638379237006859277165414855982856680552463077094159518123452674333120281258467432807088242979520063794190706839794590044158924735459723998141689666419652113569302484092316348422913616623882861064555852152599582662028502261542221750255058985909046826118068643913781784287428676183963345960856371663069139089477121260928012036718212254636247749721179875646365196082809449683355243559897933048736645344911766695226934103348043453298141459734812907424223917135700319422071762787525124619542142716504730712982664759798532721491090188922163969364358597505267849694836010885604578553486176995042779664427609335601005271949844623031966157931553132042769336462861834130548885698913408374730455199974150733992828428458414476432420828073802408706746734545836403074309956521550421116376258240418578023454752581289990699243540233308580047474806359916766459719452065991523727454747317462240306644859219180948489466274590126417955363606396847670350365603427523554203389935574647470968013312164381318998161123058232094057132218473366597914619324047874236892808297094912343016668045270785934134751008576123953321037398497339104671059548631308094511183451099392943993919093250327559055199727617554156546372267127544493665925987485705892205546955207634647387747484131330614041432698142632797870771280007048569764156081299722940766985311469965875167257142169736705276008021539421073270710771141513651382633703473227318542905086792177817424455430940461547443389788683703771874925975066027334280701913295984659006357479715427391385034129995105901766085064270632120495968280526799375282725995167124276275703729562852833257566500862673093875063179234045557287534456937470687768185790059767072560617022598896446828811213494149317975074266843570245774460371808557379287253231095263458820291083601451026191652013909591105478621953346530743739867443605369857190777944007133976714007079100629121218889589576324055694571567437736674527132940611262504721563308544686886428781220703433134589531749812322134856405232714414029165547503072691744254591603767452443175170701176348146837552295032326539882461164212600662775300189152882460576817998175482868285964439211630509898598210931207870619471875444342297673912264964185736131473683845335489228153477340003361908322985780543644396849165315744180807770173151591109810790498665688438031795909715829663289185011011218312017823607453401082883779659877)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [377181423841268899234745421874158788296354017543606463,309516889110017677432475851,261155132914114527249060044,297427630913871382464188622,10466961440606600333955422868787457,170158709047117440191325819968521392388,14929101456932643635886576963736054,27155877354625513443834,29598887322678823267194699715513197405786630935036,33913100087572523981766689873875454,4268528489619434965835218309631]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 455808865905473891163473959497911280442136931466628200161583002125805532014098084996854408500766207278474243378792511906444157311381145934866926325335020328295217506587213846972653867318960384385247728684992837289742048196255302537427321852829442160186894437976834203118215621409134307032703842135586201666159614685352416182330369547139074780553460826311731873065501737138748318243759301567950623211994374965163826466441715709373998167612235657579765753865765504158117663947349153856864724910892846283923880553402316462347344443587857112886505693871640286049765698144025373718785418604118660861469660739069743440765400365244246298033016270247754855970275264618968352156358357738697203396367059575749934190186359852766670890297125170111855535006467102981362789439964542030474851413008514280193647845420288231106902095434724185676515233336685217847960519691857176585643797605287708264210919728202559167109063526649787674676601068942651583987980500744687039603247172517975233782128656901639192929759264968165238949732853338874666013500935042339830451982926482706339999759137569076652178301978576390740748587000242156396492897870170550394419255988581629971737779662174519131720915775508135643653138236872512744013798499931816853778879838766331814455918835101069836055374795059794023362855160615650246201929281049719962420499516118249876589365518280379826093094941986639576726097876604508518520258232496230740776497763918000172925653557668494444788201974005580077419031480087827493917576091775784796735461456726299499400163130052224939496741009776797982382396097012391772105307807408353588886861690848099525206147069568920925323426295670853819393971860457418872534436016751195932886167330608697805913485441025408761230066255473530665879291039672687812862957470882464427609251484156454838971749417475356483389481693848384256258183532333596662809168399238194422271310218989160454533618085856150539313383367488340449678597916276474554900206754325852996811457986254735136683746010841014582049534583796136379790232534520532837096126586540952643801003061747017265046485683794527285019310178616178139289072989406053276487612791562291695402458667706677618504766762404165180677422678330047457289649994209043423750944363054667392662284542859334395626397690942104814324368755102221965485332812680817679908436742916498346777365710061447254122156019270891408253638839982885404964373228615537493030196212629108355638449412771800822896320270197626955479440539966675965569822145616085046657269713659606436264272422467395619192966861021231849192223761214779009028455450268397310710699644694192531870602669480383737950166785293103158137916279628328242578132326576017530092084496598318823322582115028755815350509638268701157221525850666093519176125263467636546718332704275173738019167773177945084471929)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [85080733846266708632088552369308717575,1862084287410189730055487115785,35445027850699527458732715921362371495170140164618,81488440516912331826547758967668107009205654573583,17850540996659252407963183596753425,3451228640146630889055722957862749317825929110722808570914468685566495,146231631844632595875175642670782009889,11419250258548051806451735543653071702133887526,2817569505838543367682507648718849218253748050069134149229212321600108,1393962747637243261255917841398660347646574,1214273716805753064185319942016451041317497,282921554708838226303341178,44215688136759866990823098378090565496151040742018,19229903306032594525466783772103387,16551674418184000769398235051119364,80427056746302973590760540080161870604,24909893874566472298464973870424418019152042556812682848260969,93546676540340724245679851678708480390840759210867,19392330962053210693746513795273590,3387273556539072474077889090425,1023675710514405512932405553099498145338240,27748544975168081707646068865160069,1007320886982410251457752455051406848185224,11419272027979552773945295719950130108555514765,231610352647003367713702965628734909380178327361323122286016411016580022457254,421296777216319349521924131866167663192676926507809867821411619796,231610352862709256266800445049418652359770795531984032138672423185939658068989,124962361121241287085500390359810102271]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 102328224140862220331420456896462852483061018800490277468678368685693702445217924818255647784683008541849497718566983009104901955302688733706672701466913687493991362098037952394233460851482992682021520955036261839918509429927282988166385363575011942178933479134318221970335466338691057343097845281021682983683471058678645440375662145259222250675993304676963669654582186543955162462297042108299559848409688057143751726140014331450088423726622142684431135503569429143128197403314687062630521967584090642013977442345203294608390585322645879465440859076445779817371124522214007812687426332406064668641902984515975567129521995507795950001072690405121023098143512008506733514117670926219431655450878151632850769375392147706151924183343922477236684152125418954752055060287141902615356735448998871052069689461770975010557857943458032020097422233555984061441334313405742560632522464073558832215535689143980081303842208878996024208511561715643609682983593061494146700639925765349578832102125466526645507181229684671404710482868934478720753599920535499790719577271988300079345145275989775051643535565868110546285603643844049576841448455808508131095431900066062986402727150029216058433057575163315024896668037867506903570942916484696610633516544714805218369190838725151621211009862738462908231760798580262765227800309868166120825921091905845932455226375549031086091388104636010736982012242256230585384228990471823593802227631871871087688968008118453985376559094501325087565692168778632011152731281124467167333374497481889250183508299174564473636072372822454564630776208773286369808026815626089030262114429995750931368101971308919739973446363320281019327638960394293674378168924465788447832598682793377974008457992598617661270091884575816066910707393052060976092736485027400032214813102673289640637016100699011588591950086912838980863007176091820330160828534097242826225867731476955576969143855832350936815966134912309656998303080963108627719120555248944794620624587872036683846612260425897979137340461055451937560716616214912765795251972086197943189727249280853025060054460766558662688687240768285734283050777763986512827393229608537075305299776972278357670631987875267890723227224197951149033781506881318652371864158860625527859324714050539289244551961039218846458643647964682232070570738626854097162451093704855598896996470987645238664347176860287171022262137107835638767444754460193505317023677298734443450232918381576475276322605433930326244558460678037374479069442598761922921022179808675956150416320315579575764184824330306541827260409591742332515341136530681742823872894756529958402233773614559935833372177330710472693518570792589933240642971241901964381436857163735039127806766645447444020604793050234573650104020764961353691533443715619408921837023001301421341961054442045745179173124220052856806748987187590105481312811944157253211485)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [27747218061667197408361,20770772142470139824442782507390148,20771009875323865203289469905425618,288959394504172196780889299,2367161405736433252528250475732,766334008129285576809480287614196562318130034286056670,93547078051767582522187787124387058048439151383781,6277808200441916483776026494205626639878358328701331854584,19285512618991841808887314057992378069357887855664736508204394,30506011840789780536712614140761452,2763603536769012480090073672642435013358422153971560578099900858914252,137388290844547119432824893310978871421217138431446,1712155742115855556602816878891611980642381022555081456074887132239332,20771505126306263556753721259873776,1712155738701014120865225713463250894283086722795857997961233214625267,278652987408041124555652121222271747233016321348195793345626267404612961981951]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 240018142070629620257728972378622871664086790491262513602241845411743818313951042115815551979670405356346298036555842832324869770859296870478172767435442178421396759875657002655569704636053125033319710842437622129068815794065595400829047991983962033001376604353907346414343529649641972465556621450672404018764524560522614172568185942256465220941844746992883623306847035980538980870437903961985747387457133763689825908666129876353533804812694050132072112804743769601311616687615330003641825366996895358702878797356023573792508247252676120096664268791092874909599655201893792610027338251571614837840230946538350505548894535109892886816613704906173565396899772423520924621410431811917773968805336329559083120042142704177802420986054752334501133505016426117539066060138885376768085941978509843413901649686343122495344883870716846996924226197174910690281707689513803734610380950975016216768275664584476816506361411834889455390513865028448259291826945353856081985362915358434391830552798182700475699635417003392339983554700447963669972187882855656780547423416750954688250277830788760788845602244835046949734690644330406146803899701696949025138905945137672049079380433134514453810103444181190625973656227127774522643130516435459394379491627822888543060846826312441512745575001729102219278809879074972596455968628204860882308399587053999044836200445819817605498085161239373374149357368905582331976257617986205776891075085216975786654748426560404806833231787863537400263794171331262550574799562697066606601390823088174858466175300585743932834123484652470839983644062563194278212555595587986400013001292766720280889221759456040158109017718513933758364472052543718740195505871616637846579725940440950183109728908248666421498444265955111040433970467289801113477465209355085713125201867524728927212386717405160828115054338148653360741816874802127530704967611821444774438339676736274264087560236200015085206279343255477009412801094851829025822845709690335184269434617644422754562018513530152029282462002031088994611239582681238872619472644557319270636931523376666977608480504833643143344668312487022282785818297763834057096002101628132614043653318415251761004673494814718599318684886645230466625411410060818560304361793105615529550806332822922397751191118932281029867920778161438377072392184935855789609400831931242783380168427735866717544379889745815686889465970484224985154022125870068466182092508529713669259606408130817829701130043213843286188758992392904236216636638104570030809218408923319199667661150941251334225295941643805614335532848909020043865923100684257598926194123159308510315210904244984773200160745517632776267950041861083116650225458595665657303169578007532814121341792482188554600671737009267415027345906966018539370894489801579797369263556497782207804060588410972736257652)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [18012364437589522808855196717831717,658863765047480833564429114803056401864256,2070073923553399467178153268823,421299389349075267984132935474863579123764506285719335492242921062,4197832094177285814,1290506929471498934744806764433229389158093,309521907597321788165478095,20771505051339579931934955896985381,2535494647183644741355243329318,24307292107969350945136738085796482043206216434144135535024082,1279545450722970522794575584202046189524964,204716121522546432317279392719275907048,309521316905196859665045481,156194513027706359546516967117923342325,20771623922602589054087223923398651,61873392542101658485498222186190373542412635219170148982872063]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1096007955702514746458251970952871576437194731397474497924781446923422979031627139963096161965053774293116984478020487048909579383312830940624582617875298979998780870038967781970894383368867792017238391548459866539467061433440793445209523861621817801331148878100319231060156706983332764363503761378272628502379072067995645743893374969837622265111008154863966768895342781328298025336485248762044233145986111821298857214429770346020066719449528355414118523939902404148408175635210884745977892958448828128625781690494066942541330300571529979426751443925396320370037409212228045890748260593578848188062244951091906656196541713131832265131936543542611209016080190408357439457419715929084418433907314158047692699089536948123236911827076458742986551087160262075960195040425172134890631009120098360190414218392961566957338968664544220767059841910703926945221489757727784915591700605528640442816421901726204708930960535589024614075660685466757327168945013343194765372992350995983376417038116003321086437224606124861863867709188537300288194896855638840349399040664271960398709935942993205858692733426028222587657624206162274694852587902142442048852070044597112174573896442707479140638988802088206847455417930922165133985000101634203908292670477413009320712508306264544153087954152069960234847187975991411571723387834329927750031928444146545248463891366248442414695207855844396421690666192209233656954345992893720539535240474830978730642232992034602324869302652596211397512338869355435306083365809842598382382389736051242933789126003668851108623958672209031919911681364159302727986329166198261803770862372816453267754446934642858031007936699049795066293561815558073651981105456716709708821158208468458196839445192206510836341789424992989010428761602315195708466758197202866861345768312903183657663382068485806867593815558657593644099787886584446300013250018454922733626867341899726448825983216166930674405602183823580404636137428976702429267195753074652503423622130659175309860277974054476330141509393104979720254012560103519748086719499206072645376702363586488144212914428971023986612326436270495528880868841544522875361590467088634901381238023176878845804195324093430804457210499093415900858658611679555082022624223198969368161027655988915188010508811821296982961618033952868135253018938143751361867120868189939271190180687989526263028490723542303224888671743816585876667608715267677339937785537533322191323097185062504810215247872886184291366102288056449460726399499763363938404251377205543039623691670438943289309557843030618359895024327167779488552599556119704518026055718873516275278349874509579401213557714857958487152972127375642157741584386761276581841985631257434761141628284867191777909479641243357193142240676654079565310742497138798437934874345257266174043564667889158325728079127949410950399340822340743217153837)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [27586226269962689858565979925829670,236621487644028318372981568469512673441,162184964378315542895138662998074644643,170160007675944926353579140730567710890,2354188552123027564561439136397680057896153179393901091129,227305210901653616742783291,302267613945190943207283010,20771604120392349878997681156184490,20771663609223527397586151013931436,1366696284591364784653412115331547983829447,34643504541972847946087474830399955,2942666839815528886171044394823398784405749002312404326869,2256087883958502383764297275843804019883955894847036086742,2198774960039219646396269222360,85080896432399607344208680686349736410,422913153103495340885354936938195711967389483874048728536419817957,4305823912199510502,1393960087964307098277453822588628918393320,93547256196360407929853415348118082337574360766960,93543241713732988283168916590171534003044350482932,137386863580520858156778674609580574714483107486206,10152220291803730205577938913162255629258002874011442371071]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 103113592770380515139101084654161658644474416461371683502451939055894407060098179731808619230141151085079030284131726538665541014499699458206720543605837637536870196085149800732100674817475369628039117689301688220003733270166178737636422670498654358445698210933620249403124751521832989349461914460440892578823318519767075698376584143560338563155580340803857337724595556254295090298754205855774768219219561110779937701126520568809185819145510957703290577145094613725871809809748971829250440127326214192808032397160277459701408835595965261677554864507660403723746270060024481962128415732810891407401459853559016133011474063315026420959698503625824506463077695451952491803806026165249648267458310873624516565982052413529810091832621319607765166014104225855624677549329264366129539113722979236995235948556475074393361282103987845131092897893237506315216573011137784271603865708102390845008418598917542642021264706068761959363088595248395308809002015879066732052822006361335784772949487222291310775824771571793218359980908091179625114109639936939130229797247020141627522458837794037757224223465780064738128887621227250823249051835359730804539652384116351801012405937385899479892076986995655169863154481050625647610121572394348796909038806582404264690566706020451159370998629329162145879760399110953485762386561836215389753880073892892315941525103111566402615453139652923099083335903223879662277748345463618505503373661799707677010476084417434906319367252366393770880716069259626883849567638015818695820996577926770095270213680087743744609500562434583273116617669470913201695414593523762334837826538065188066379194745087662775251799321325908653574518490977659405416737847392518414939505868731945489528906515160410719585613450240136890888948917826557077643169375673408238103890436893141889233401520655878998991228074675443495436555428149763116085865875021820672165629175313889290666389323445977237985890164732969525430275531042804885072797798147535622118306008440746872744177251333066241571459359898403829888804578334555266747831198920601977335350611548928934844177010597227732513311093631918061623451073617084875517174711126206360491341517058395926139115137939905131206882402551934059750398677197682130628139370549508483386181182081043182704317783302328408014685457358905011187662011510362121854170206972839038450917483417778886079620420717495672959329927706052859638515707506997952470408776794829659300384175376737033294313908595070811654740496317248283794603299557506010296928911589257574893049731008970323623759630464714290787827808337228098374759157713693486447248807841844105117895717984457860101862070809001501377432215636590874841720778212849035194175016508495933035294244136714288020051594724754527282557668877741156733828021953000308733872355462506373297500636576710598766266176221961055276964081971629410735395290022730701120200818358160)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [20771663541514236550072381660650013,170161467454786049934808116672653580836,20771663597138697861373962836728425,170159196122080137613480484889288039025,30830530401702795198805484865247861,178940502614059584221764232,20771663611641675229852597520718506,275401353022278123018102694805151857769887719888149168,2416739460829466498525267516089,1822441188097977434848310876858,3050424500902124420003460176571,11419310161540560920952526444180803385414965949,3114321306169274706753061667596920427709169060746207845198,25513157658283698607486166893623837062234118062598842652711842,697738731097208968484936414791578126690979694454386492381907016612,3451284598953793508671887346874432118910021561067021625575340923870122,1393942802969640886339216888451950268963759,2535567187750336007154723740593,696978715322273232442685178436080498793395,14026020251358909320383010726706468076782010973385331901052509988222819324,1584742190935654952008726338559]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 40051620058488781502732823362580925612648500240385023896009300291645817159014548913778122545076348083879326527542210889859290455197321135640272840695471833216169358698559052665258060490399456810939263349153201472311468342270280505442734337967012100593431569056163933617366252697644816024701878530860727757026753699086307252766433672162137687462130499698660122160822139056936118924237861076639673823111706934952408364798865750397341798004951249900650217188496889301662934749187850902470499098394107677129707769584454448516412241403357142433577614547345968556279665725913521985320581544780036960376452371015553486732603216388752673367714328751838750291125637444955975076130124478758577658279422715151793102165354204175721140191472841525804687872566022448515632253063599895204776383398282894714739149655183010914861267053463605149051611864959321751095853539121908725104708893354708418770552211213591473929394229833874828286251260223268491394795300611819964170960273977694551909747818214895606145883432266973306885665979965320732978458161598899940751195498476161550155129711019572158995535661589645105199074115020945024499876878446053863328905071097890536022182292334213859235638335642928571911073945447696869408830280940729870049306862173797334607502296725771391064771364648469598219074725412259451804822844427049116582001336334060832455623038402480874673250608429067484132461662806245618985869161950968295577026279686644074721213337285870177347193001416575295672519984926178386445538440715103776030142929620292212680533375930599544751033823357441358209188550450841062023509340892369163791429224083514652967342361945653967551840431041421261963467379807640613284379302484535174423534120316206738219374971918659185638014467979168665527563522164332288428758781005131427033769324923254200062043601493269705137677505743579488707219429234694363423599788589029343371206705967260195642211406215745443205545221701687592168407237934823365066501130546356858771472395760624233840511626315831930693139360615140228922561261964908851364089090906948525043453732222912345737365615863267432559247443236865217149727408458194340145069245567871122227867874686889144842703813758840370203170241456312460197679113902819349551191412993978255450802210116108885897773826219869950776085646701686491668198460410345661377708851635963206699068035122501521851363458973024074659943332523610664186666811203117041930471426848423222154932677418507889508355011759529075354310862238034449349843051071696546971645415750225449226863506650628617429006224101870423778076255660260151176051967147421531331955326728288937542784293012598119816832904424222716429740664920198678762963343972640649908658830474661338890940435695158449570240015845444652016406038623251586110570787720819945126821811592227216974703352373184851344281319973950615839773127592083070773072788852644730994546990988)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [25512225889021133983363989494068257996026317140616480083303753,93545918293216596827508197420268712624887538703691,680631866995914133150873128832839021387096,265987294922151439010520428,30830520495764186554722439661018478,36454765969963087650166,28964152526570973050110250131807617,25513084098497737044820957717598559137898066940278616157740470,2476148492572930182280358288823,26173134248464658694913652821532841127116848167039363510912687747606142439,2535567196015630330859840888296,2179035620733156281831045225961,231610352862729012767468421384575632605076460724738188827599303704502734478845,2535567196014477341176921742847]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 960761369019088461947942114768054407852774978162546451961462153264563659059624250006300676547242514956425098576272443618617403405703421769992728175175224751888488000279402798844626929526540898172585957160452956108949884696212178894908851343618315314289398561998923799802597920633566862192472381593884229813035866239173616901459452881514657088339131187922738745352930809033070116517809758098388813934329527628023245687152476186431189751515027852379821052344657842956766066687849105307918959629904405517308137242093931837778877606005298698892513920423491191146422543995771881949885912525087693370196555621686013347409807107684804226099161535427758306252635785338821742142982061233380925275085268948759885703976755170485290494026470691269185895468372218010744309158630614652923202932643347245554838834713113753182150603341662183820300219813955428608783749077414601909031434580225996327963872358145044334521449166579825767327830112937056280127734959339089327220598917433792040901241336396494643438133910692719678176023188017523123995384914994596029332914661188664114014400482213312795010729438414106653418449664997498749168512732648933178738643270386310740889263512200227108340402682905034087263394993166845029823431211189146279401501767606697974900868127057052827453249553513029543664531352664459340903990840811505621831516085423639908760487757951550486415980686686383938858271326998622814932930444309167805614678071987724786929973308520630202823361887355547190224234240391823045523888056965081557175768731181556588923833496629374341958610036153395327603125132714414109466625330352953266725260255526140423246248512786135792258821809151138835456832968196937974008425378640660217540198660208293577394812342895476259061851194512983623614437128897593996184687407585990575954310715153268514331172061316539905920014426186127059208006304450959074436942533621009726294991118637591218627022121619047292865655704128149989853518717874052023608471254757681799434254192904018627033524692414306848852887393638096976199496003453147014642616162717803007184689841090482638576115317574708973933044033064893191388263895735532709865088133434732148981675824516809195364641747807630920034985453396411861009302116655974012518163774857840646550727464401066532575746489007616688140601521168512304229437335811858355203176879240845878218872617444906589963338023708852710980981059250448912061171847205149047253588880676164031812192639972762247813776647500396636184580882430364903999588877262266348311926649764830800307491576959661326623534274248997529132207210625632739701815067843930783572670741568017758176741727493626894354839063535722847323370033981521798373106722594972589950820014776807450390287802348449269845039336146301880345631256163202537527400256155958752759610014786984129825806990305754334733034508857207246322073198591292)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3050430553942991833956418379453,29074789135630457396926,30507051718885703751330304679927524,29074608980639240216293,4129915477421837873158001614567,3114285386843400144445636549643657486659712758464460775214,866419994681182,3040725600881837479244435892340442645846013280599647870843,3195068009195183487927900473392936172961138380726718910716520370954154,93546721130923474832269878385766356003574120341426,766334374218318755886404798232554387774798948297400266,26285045156587659830194068351272177400963540632089219026917553747330752482,1763959523849669992246201590062943790982760745990299944098870406951047045801926655]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 70705274877971773557755302841997692210704088435279351859098221591261656424556377623696240557046326214904394810507209781430344179931188131137229225252434482377194457391706507407895023664124163190589254066132213382914827734123450270188818843377666044507720321695023739948120531018169341947454998019606972883579362088342551250317861351234746626436743530408696055472647101281889017340105532940392105920024652278951431050901881770886912281671928745271692480484535134063945344666839265359921923511922358273503542340141091614383456636108731822012216250874852365889747704932495711911234678145080471123190679753849245785068270450005446949132661346019973732656151092629176528589704373920460299576633800890270238930178943471842901356031803796111080776519891321258019498226366743049596376633421680438153913735134033142306171593988166272538024646561385473834847022261585337905926795320638919374063071711535462218391060567575521903812348125551157652835061650189247897992613822571177511943594253017213054454910576608361463022807767993013933338673010372134644223156840361305918455538581167416727611016211692292733843079400495012815417925509398310662348558646748317724794125114939586321847003549342465427260871600796653190397225510127867196436365802085444481822751793642343722822998073295102828181156397468103000255081736108280407301416027943922228075426213102471618445884550977532116963801576549355838073908441516551736241278862785880431679311413266013396852690126243725610534042558652195307028502190308844281846673626282165004932270422411252169642865338335851626343826213466844677164679922281825655652221899914145443397016724227886303590776284270529399927455702910814139600281890375150224265378512748789823637667663397954839032063553295110878007039194853363957678296720658075343218958780606316491687810611899921946696936258174320465268947907211358826294734264991625351098690692398256119056830478776716835635423284423813602502491517365052242826707606741255686176868928546391850936219575381884743806801438373712089878070492966443333126908230050605928012738195847769931214273483062447144153847886474072126846734251483841276945227043567122659713723953710275480725541288889592283060545614492616848676396971094090748384708477916538444277916954948188960057160670792517867504599549620553518816220276600335226543090062050096483941562657721928165331887034140519213112548084539812610367087145450763090903455836846495684765819814436317938544974815133810932754950193527455749913444503085458456412407617608902264140633752404131385832452163625954945508012931689621681400220462629017985418430420415053537354336098906632419875724068606663757839857206746256488510527330772686965463279409134112308679513229206056249317563047710420954395237205810629849132635698019375676841929249372858398734875891154515780604037699763122015498001601528818)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [4610001034728507670203383248142359249871602141715656499564,649560389024257834220826121539349949893622720308502902,649560389024257834220826121529676329583301653688803736,5026839821844029439676853639527243347815899182949596291575,19797969284462346526698982211903992,9768728309218088288899149371556615805245088251,2535588959485153325259076821500,284130922385447976535482879]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 904336852951421732374544294206128859293615354348317628212726019994485667937488450771742444791794758460432875835272188729171747208829177810367093064292359589970428407720391308636120333040595428997647969362255171776533462362139882506322757434648624454549192285158569157735138726621232320850520164689092255498183310893999918260147390040020476276622394913467645506789632999503894033605528508258145349412747631474341621883303400205805172509075189653483980466935987901626636840596073433606755700205010955233396444489184684605627466695333396225332521552919305132223049333901754070986618502884799899360044230289153061137098259036866968619423559023019163537520755492090740143900751450394942224149737954984678706150685377379724081825354489920729107984112715521996804408837375195733492070454709170630501877842758775217856983832798525961728603922129112576303760811303425212860796365241043879909831989010146747752045629628145852871690838572492863533799566469955612520408371467352033095215861442457076707425049143997852217648627600415767439486346764970509291457498648966191883862685732076942661220096111776823154228089726451435064616846879690462241907825834147590948165025018035515746706044114707565167724721479727845831056412079852102837046701537109222679419607482104941716200127210752510454857255890530400342867703040295330206489404383097889352847550660132985619783356961043834349322837773363070912333155490539720657721518238426216761215767338360976846073246460737579337287283237626847835945398660244179815513513880949714253539294220559804576524339451716200076141073430316110717907497991459650081814737679146858479686573913484120675569068079601200246434632013849126751930501804472019983281817245305564636236227485498173168651387936967029542228171506736526078331090143185344548454746979627033974693513253450069563636162357257299588595314850439976512928493635912840936375047954835725304569953200752034786763466424222877601486628178063939555717920014882202853300112039849522585383426980798850842115465594386605294825113004486937127598096028970034765496276425248103515587154647902922872128609046099831863995523623710568300107174409093136362543569937216956423935730055907629361560103280283167508191953646209106244721714415669174489517756711631466811109777850394450375266331751111607308310017634279824369369518662879585048190893153895516014054268408319836813816246659986463001052279197715124531315631316140139343563475948400802428661536379945228959291251737867071751286528705523959554612220410769535781575093901149394827603985986622145719322578965540899705134084911653257315502579201292016813178179301560227444499009316291730561298829081267471497754614723930221798139827702829549392137900085486928909375087714660875303755528856420745317377189437266301784334968066059497536145544693473890238852793634329016027595496)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [34388009956583444472345,2911884881510442024625836260745102805817148382568385678960625470038736,261155132914114519732609748,658562872039732422408766573996921082186296312480293722,23964885522705764887555041499361416301164595653996513741135786308054180802,208698694233674632574857093867522319299,29598887420681474493018549974998373157450299892695,1257898213499503969488221266905,20771524916418241695876078283940828,42186008169877081323448163696127123568692410644517275848148646310556361699,1938453072505124126963317885601132298527716,3367337155829680722554127016933,9342829212264654658836209678293920600703395617927668065269,2535598623364970281461831853046,30830520495764186554687263879357431,16770982599232943103752733316568403291256153087]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 20058188510508868497932400756431337393704466532696712871806096563194729166946587787491321744961101518192431754135286635274185404935678497243179953561807320991662405513321845527482646156927875015341170725825638562333134485449308994104812162120122127352646211317361546424416895700607769376554143491044686605396062093982223207088623018394145939879498348779373271686882773474580216868906539235876079330565621162396455081128667999490560061956134077106444407595298104552318978066009517075002097686775813782076745764194195421921354771361555835212810851494161959486158702193539361029034185660461278101715946603704416951746921790325336297009624408886352619192246780516588084589839458692835116379469460543174720356763382024903440214990723730785084258281946595020229855775716914350092894066256633834846752517390009327481150198002711122810553238592668176823202393292418596281872847524058533322328979786593879959118018033106967893893500942408085933174021957320202340840297771273446597220439714608179102801755744367526894925764841814771868706046293458773665176808157128842070198775276130338495540176275048524630127747722658305755674968553260869195749075761074596248460498875509137137654303174370501858066110165565070333245308438866031801091164379177104110159320679456801203446762402076576255308133314267301114260318627424625912195957959167967864910054772774758024832408932973187047834661809292374405522038716433171355577062931612916585598974302191353676427031085765803804779569814932305477053383992406476665102285106681289947265033977753132162080220521249616738584866775859130039569486107074350001920652779726459549044943345231953675613889287524864673055839823225461665307225351213992088803586760504555928972503790368542061741435341488408410591206694457214989004058614453082637637031404466046848483513270240572219294954132575832686640491366898497760589589585512640564999985972616809937170368325902396713442212858656240641291266089153685380994641380996262726509488427266469959936953450701758937149842712866154790603614269740977185673024523645258880176257317034499180341447419206996478946674540446640791783019107718347482396071913290821763911159150339291900247975663462975566715038174780689902146588108612082036949975787024098085564967227551503573959615908704299134698613249235633527085048898620843801210758104257116850316375848844962026012124036742070807906698947495671368617708620631430073493803603155763632557621154012526743029370135785024562891334777455867174259445561034041351576016744293324729849475569357859397963593684244917331441890054925635468557827872579308772766111950826004494530679804805585464441871736139970489773268628536674783695948952070896946265370811668558425475433048912598591407285255487371903630400633198329675008526052153478956453062192833951190457803097614143069867742418035246022882895068401515199780437991792316049103245211549704645295786026902878616183590537577580899616376288491499398265805360928343652698)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [680645826161727565198400144518654738719750,3163444984980388989495596589571203266573235583922777253034,28188894899585663493293,1072658424582349537143467203701044407624883,19797929626853561205993386574243050,35445027850711490672993680746833427999069225247979,5321198706519560502064149203798838597108420267957289116913,29598887420681474493018549974555651299681270654205,154208865959525474752351912087390708991,25111374140290736854740480982620086249585996730289684207527187,205712376957246751633527860468323036637076537459304395308292793692,205712376957246750537267800776365310570386621542487645855850587621,205712376957225797353401139002934181824314513789267500790588794350,1584715589107207060167856252399,385408095405046548593497513569909350042902791512900708160629002658433347249663]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 131711771463693875648909014525257889995650685124631835065577596352962576586961970221419424663063067261375663344704501630030465258783810980750911180387852141465146237430467755746900734584902635483043901879911529936046119160469807042444402114065334735429615349282150551087935546703396020062208381794062344193234415308803409675297080229126913480077187872794116177631611231776048659895797665975896258248451080992133945922253202529942409569992500171623733636279831284729089576945435133162020730773503641339690427769411702444964854346587233843575886772134166384470879919864058974905939184741702997993209856637792959783918733333582423839511616712563175461051140054989231440353197210116486059630413740783472029537109969312836684023460352118120450805636411345408152192534896252710717788586879772382333552673352563170468659014836556679861832586669517855807293379580500349774246596652351928290528447690063945894892421747395742099578999671169911312689855797049266838313725944463616070959912935145455255069484580140465168736416520906950387466291520074010618766344250800825316465215544775638310895377202624374367493391097240579138624390959666777701751634512391273745775370031267365520639976539998287542048569763443749099497402555717567190216272285077060576188801989520308481956351828578684606298408413764554659911168227124992806826482595677532371989681608984034202339878223157331901546594055338622963786413900603050945541755017640044198491000628782430844286456766163756224898951074051706016230643257988189800169689736560744273995205402785806708747448776287158365298658865679652060135342676776254032024716190380646692990082248190150114223794587288715430600905261102328273450805755459195551030841299692402979085446390489517879236739148310254074180545091235981352684168930631429148642929458320161948359117205384379433901285494511080593879825776863474038411065031931696923915940743736562173406788688784622306464755754281977328555707124909215361709936130758138541140538107591044880941570823525812092599994626486030159367043623209417055903370672571533941735212266193159464051687636681026669071994116261895128461196452209248336520768896171325282015477757362091329218908603322106256558971173797196814713134715124868798105990538336298860410505853694645108589253763570006378085701429522283035234163982615685971663425758289261869994182042971148344995438780935355454754926125479369370786926624077768452410857313693157710539648923466133073318867259431350043384103572388650484956901984656137071494840136954500617886314510583244446367601423974498990162194063415481332465415763368932347416387617551202012012418830522758144408665104743313843155694813737780163560890393560059337973756668547511699881013791080474422968098706785900633311491540121258500410003185385579681461192543712470223204869798271703918098618473157224436827143888395913605559707775909207870720992299736290247438854439940041530865938)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [8519570758176977986015643996842633050785736256,2139382853850444941256790140483,19797771156017880778713777266517706,374188633194385843968325532965111584158035735822362315,374178402682924527647898107171282570176898144294561496,138854074704104950524659403341556377037163889878749,309521021180690184077534948,5174360963117194696409209141979780315047683815,277818063226809448945831058095985026892,374179498809152525825086759934907107389162886243968899,2535598632220019807642335733646,261145687928841642823149461,374175114304240533116332148880408958540103918446340012,374174018044131828534636335725343008683218412272510894,3763491271455481050865130694575,3763488851832612105955277465524,649560387195362579107509218091015481872547577772271606,766326699728720623334224882665357090987182049427646463]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 47658567046249810507366835441872525366106662062761471421791105555068877573812791078110652391754526312867273275408664093723751559228286873834332438311229275730117994267976540400397634505515254589273592895208026325521557821640339318903748038049508510042318794336287021553895219647344942276766877708370600784420990444461930209655153326689064258101860102662013949034674997173697914156350388047263932864361512875680848050918309620878083259008904885529807175114025719688015876572989017675223183056440224701337550577066416568340189815627607936231857737582596758035936531298190026871932690788054003183186119635673550353735078213372809818051529289621865103388537324643720483765474206161673623369917131689298588646945073068807654935736224715283149000193644558842187420803156805401483013258876740899249807415857855988943563513042932585759730012466070368037210127618558087814627742295907418177142257509363967756285114253051936651068849836378986817004844112099930414696037759284718887296660804958267298380714136861251392192486153445324083532291053319233670473070857681586463417216559298946050301977265907933152145183234186892428541829741823222196438470078775245965099452842446759924178951503438912487645826210818754925850601502730647793206420906054555051715960486004096027162689267188213943504599199421029067231926864804865103628521099900100613423954849371583631447901485131241662303365161895814513520428849885639391745764414880062020342559051603854607331915596272314724430704811979207515676416870544358066422273818371999485811665210057211074906716552038360718415065020670647652765165971956210688987837621080754924410621519328005740309234764120353573823386412986124590429006144583595964084991683616149649920710959223034585951625034782243900171539198481396829928285792978056360279597908814651906637628524641718172921877033388256597425763580441678516094518374099648162694023497099139857536886801522927620761126641642946079844376313865797534167778562429490200212216464897721466704141795281890715570583411367406152000235837538315677814196868457411677286818088153032067651218582534237617283021970792809517406528321658069237321880595391907659060030867636189918102234760577943167386782263897320354340042195922892001656207285375036275165161219781956602162638510292996908495153031849390321894971490903554524109142531331029971179399680664792692174084678889795269364775730201133423617118668593990859877647685367767588791636615026641833150550131052193836281382450365051586893888693135110805240898933361252049323245761563683102607849547403402571936988163547772106402863500580990144039398641929954700923147778007909172690876950602651883381493734101144769301690232172635361231890668932872543855105112470048447274024989100604298061167887463557599179808850958814925028939378771223958602440024812236371191152052807964558688586631622580455209693007538875380513138703254354868644693413436)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [45675539312027811100419474575847409136660753049713,34977260815278487693427,230923427611957873364363453,15542981599891722141325041126695515344678161092100831767173279111970420191347823765826,652577296544666476773467933829741529648101934502570309,5174322840856977451371709639765039052998994248,14328813599246367447202887890702560560049390912982555258557417250000443374811784309099,38482852267476160268835056880107414667551651684408949109370347855436318380240921903399879990417678082079419689379,85080409585220295445897991634620672423,2337467770493036663659427948968,5321375302685402469725561591444545371018251333598321994205,24795396738501280459230,5397422868256819770357688302587926526751828448,766334374842902976919803926405700308672802040048314853,2535567194687464722361937258983,19481311094466365254122,302266581756288517379811819,5321186719282997233295997355172066132812122252751774312940,32025060994010130737646,249914092160051262300564501499555375599,766339124098629149746686905576521884358236611384338929,365345805887769608579986369797113603009839258638201642118426552827,2446458476579747901791975041535]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 49706437419854001940376824679909140073750642705332690888601979321276596315076730318310713348039860708538678846097723760835127498110980095457012529913030218942857064078917708063682041558228702694895650451281673909609877062185043488163281116403242076838157671435514493890412250203203265358443767772734741998442095231644886712370617923245676633136433415348256113467830216839897663557219768961969415387821926486716372557336557634250413455109583902847237037768007311307205035141436385456267753245474680282567799710589768376723938505721806070688800930932890867894144409226817432518151398763836292969255025865722054835623377204202181253925530990407094425745354852707528485718030587089142796837991210333552724529091459017825165568817521210368997843688055762909766404891353765030463964821888941719026874300719832481146557773418694926892282671993773570688099217500977499965056038106434475288827886156234438023517799577625193912933146373358666515642214346748631528152410393693095655460731372364109500924583701405543044629526030669776522400103720339823740129499909453887653680084073407732600681237430383891215158728036517870003966523755046862481760211339748088163124994832479696614155222310763609283381368180762177319851307701210689610784867929345047024932301505621503707878357623927550032366571390947860851005424839094058098536533342125084884154019393899205344324991960631728298186636213651267693012145106400904403880207373022939408424302257854466103362712102123785964948226448175022276993273282965090419383899411159929752263908959793136092386874956044926214932326498029392948120678103528566495344291082152872062377437711956193124423755563489540789588658812053676379430865565022242553980827733753132456341243525066291262457513909152661206075965797149574043111096952002876483632649439714139943940385257533831601800798516385582463879021477202750142522797676828748967763870406730964580133731429339568664880623297499960525313320462362971795932944079277827927393866112983498825174776160800611042241089410352841940397570762500859215766491940122873567527880188380313476244010256223868541125069084973550136361243771378811869906710177850711956252544855199873867484024143814352875154426699228887939380504435783720283739686788654416145067084635283687273250301985272373932769690175269292432612546665140530040653230206725079639416699934467668557722161794594772902230868558708557933986867765931270979187905926719626889203841425597042090717859493575299767157842653327767386820445912909629012698315720557093949433749271402499776418044123966619643086555001189073470852470236589452734515331086626626068655861128280766050926465467266547639269697239075523170282483560354181479658859025583763124634285412188816905693213810300848467983487988642329326539472981270747903522474004912025684353801560037017833808705605366540688869259217434042233154900321973080633024360355702688811748867560313202734992)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [287123064924724095604334960205500672794,649558925693725248204591014406182765589527921839729435,377181788547639533144806679502514531782291085670378298,309521021829408666232449851,11419310148911515955226479741719239709822774081,2535528504486444453575875586899,2967162821764921560354058753890690402232263499974663367509,261151591103100416586181468,199128550922659141849234636636981573849525288211216739715642452926,199125336825873305955526799523973537851272321958446460079435836370,309521022099644417903324116,24307292110961044662872389954933433766503633667113991488564190,17525824338742845138919611322624992,9813504009561853674030225456908210769568000997,2534688860352396973205618369529006228840127443237293310346138767601413737306418175]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 853861834676497923360721267104662767086201234941784324714799780606782406533031226301322881036088723983271096521154335184558379737752947886286809110974502637199980159749923454885819913785778658533481260278519397835235090104218073100891521189672914953604609626628978795226172888110778044730555793305640389736089597177745882286674882177464178188355329190822161918604997751845706341052376981403527927495864020963877943646596339750980714432533664938686084949087953948145392292378134762536731704860235708066261709402630091746690793940924301983219972369168840882589974857274020433921314451151179458054325415597689246127935874715305064479709764001157808381544979856580405643359005824302538602954126814454602560462865668254296539407309391909742010019981341395070593281557149765957868364711234544769518046106512037598996736043860133866205362891257467173436255203436059403331404621748928197718275792014989548613504308846463902764867919085795183138998511969977942070886528292284193230518845690382651555940155679245654969420140236625992563822866239211727470256000095199887672338992504829553808051059363880793910405773361267552974617224071427333520914646176146245202710477408003328111911695666253088002730081050610505958174899508383214660730882139980684951443573802075179276046701237207776043522112807699888274866019665847610748480451786411829722634282825807688460039681732739306522574265991258327571800243974850461991287952414091013308079400945932178836969325750086097425765241377212823352369666755614099631202254316222119464953785295512297801789917493469629523231742924033676641442966229277689125698943127201503769874870216913325832978831947062174625483546674628718794023624751401778365384137995119734497999507320884807510942180340497596364346992978785550235971336998567136689495960435783937821530857427406319034885792462834111001297312762642428850276224277503027515955891729189731370376766824547848297106161221123686204763161240961736888720973540809241281021662581478046868693467608662905628037485834082794197051207339904729977847274640759092904041150824196063594476951565266691326842402190451082130831086034577969311218251869383204513939146339608235908303605264980305887051773393143211982367919060609741383419844851622477463644427873682594457134203436431175345959202300244991947718710263003900205103586549887602947461426574645550365906092124290731968787341533367884229219028299683214861804262417570751582288156312844212780329730459865217841647150765170419120699188049025104121615640103427768164047272906513049171128214555402544314711199547500071103297892969958976093052552359271692906374637758479793955006035996631509806610364290870871208946179578839696194788558599503573452504215845392755899546509826362047575968883540313493372910946698582242341183634253156530154899413066650904337189763243065496)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [9634597101815348435257146775308861777691962413,170160981271278016495393566037111696440,17526022453877025374696974108617797,34536322565478410054732,170161143213603510025399855116448656476,3613145437094906554323553463564772412861082849,454574999820965605759806690,3783299521305050712449117711587,109799402726,236630168396481928782963299904695987444,29598887404356560943955367849938507291184804818165,29598887404352573259968013102319795870003963784439,3613145427125696585936684416786219460758498552,41291034400025133135840033208651781524740852837625,64678985544827350095259223328161935876361050811642,64679253153769732462736921756781207656699122576635,69059565509322257791638808145906378602377122049276,29598887420685462258135543137223766274420146072829,29598887420681474168420762108837988153196156185854,69059565509322258278466165907262310668088897596674,64676443259874717604221088256278853963149369044227,69061483389752191093787539611666246582793310203143,69059565509322258765243996394902400842822928461064,4305962470803565833,1277705248224625440583850716426,2972677039846911243,658570910833971962688141663321781919543211734100765964,27156814112127991049485,4634640689596492012286239071917692611207907456401595854094,14759124775379198209298,658544238429090673709884446073584847378103013331856659,34682941583427567250708,5394635758496489511993680120298994701218322352286724156693,37783165730425295498518,261158970233192013135506711,454573966370951908428541208,454574852319145377717316889,411052636684676875802012954,38169094537544264740678398936272594800114814731770514615987487,411052636774753270959336736,76332696027356538905619390802395184712598084672187002748300577,51427412453174676620776857337838870723030126299842054900051237,411049685295701477432814887,253896560373899528607067432,51426333300897940557753441770938543028670246749784333814492457,50220050756149840618243142140453452256863551011882164906257707,268403669200385184256388396,76332671507429712196053263079857982612120661397915955798109485,76332671507427885319006599451210228006079766044141385882430766,372367009952535209028414767,222465965307826231103483184,2139411868069124898237791006001,3613145425131773422997143041911822071810387250,2535598628087192530390775524659,3723878398533908750318340205876,1267801729533547841065360977205,3367459261470054914375728950583,4278467070700948196155867688248,3724005336777985952314422914361,3367459261469784698387616656698,15497494193489716553466154861620539,30911660032861337989466492813602108,30831451421832417063107173733526845,10385792185695836846416494389259582,80425758533430589018134332803845352767,45675539312028476931371846773198369519225163377986,35079786262192816444688124436688466182206696615235,36963498580726737828644374928995779700005303791549756655955293,32142537205647147621722263599969311144794162713427404034043233,51425940982044959878250194168388981876791157966251021482225027,5983425351885666821913621467666895128219964632350501006760,60212082380763015048617,111947935146,873017064451499,505897333873600151328680643217470068908870739903540653,32468593693245193645487,379621450313938518376639920,5296933198993869939386273318565378561938485253579716324788,50222208509871379789755710693067679892194086196566199418121654,222464193483615634893598136,1238086335987229891461845380538,3763566225299019050816625339838,1267796893830773849479407365568,1725642299275588027831684708575933189276236591977004580402020231572930,5122633426544356691011715015507944570274434951149951139095867857989060,10385792185696870026214208710012358,357104622165833889557195815122945383387546239360714401353560124872,295005056259649692946296266,295005647204031172940557773,51426676729585726970760164603169798084905187985872699548397006,2535528504485291532071268740559,2535528504485832034396907990480,33945450215193973845457,739374049053733024484937386091355834407408345924398547,10304702164987346168193954175970772,295010369642523277441134038,3921922203876150990060539538903,309521022099574049157311961,2535569610030743232707168857562,559522975822507974100159328433941140901595751688101692879669980643,20771465466279922465205423906450917,25312339475533341417277466052875814741912277899063949592260095]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 44633475548823943058641252430475876071444471255404213703019978784176324506263485489461906004454191845731712371328322934878237305964411068740637518251982171490627121636214325095612935985915072648087498298065686222631169240217020458926510390930619709296262400578471386569349701277356799637924283322775114965684244571668795399023524500285376501650228041620826852531345237458501714167920948044354930045217600088475967550912250699488456554756665947383173961939272149981755953719356593361410679791229442639024335374438820420039551001474052305257306017160155140966213725308905558105557195936965765756263523925357947433855159008103948951314102125849991577539953469943052222425679990096978680801537388882296373925676147801972016180382763178809109314479407094385977590912709170930244975853040732298259255359822872965164037432882021148292505637102811884074116882888697188961569189079415560412510363966057066443190400929691802249434743382468182038996108219439849046591524428875577090261893519007890672852690114518254265171757423972340472155673148016719364506727691406361018413408342222359649422882699610889242552094434747695645096309716034212102040851081627608515093484860335866540341925917711701463702288374152443952333811617660328687711274733015985183091292531631717992513304993217727079747821015461849257160642592143159689064583297261128704046855202555772179028040151614886159975889881707421770242799467354545969511815494768275535045580964018405223540107203484603760432281906689409957858832979579841076480966803242887420633184560107921500223749728622474040858467919104382501771016881881782363120518478890103930389947997988722634604138816605116235137771166730042158828634435947672684720816610278407294690958267155613217396017637444599910911573718915841915495450231001495887392431873468955416835816151175288766435675636073538972362329853510386105018633938048023923127471839545433131637972006796363258709078944486229320687785048397574629534769395684482710878643250579491556875506352025198507330377024002928058386005642860208271492068934286605519610141116591985737776682320596226444756593903019538672273847555510061964269856151768410526763229420049343415184755193607149102547833486315772524904446356076296679865391920843102841001738227238905504986121496601916344087615585169880142331520096599397251605693228050193842914358481171095349163090867037513840722585496885173325578121373424965579515423318248967445604864124359638626722488339798024148549750003055839893524657843033183293551640320768137360368742689077146935773739194009219702166283628466611710044468810752515211975550529774888385288731720226669123050509016446843031967621008203266723678107560221713182850479372294890964750901014916736067946624080894725450498625667901727541092528776105118244782331373579440278378540070172134410597424199886971733229906842935537834568602968161919914353304984708234584994143209205895720873242116237728304612336372949497422975073219467294319227429710123263469805310742634197967489998587345089815636709187978480971717331861085530609024451887730783614671528204506135408331235234313042465571425153821848324845195798747273901076805131778316666112390581556339885790814058521846890438097732046137895731644651109772823237067562139524187200642489314946965)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [46041583776394901007147711646400263621992954097233,15165138365542693555903529611171308303022190440,374179498809152525825086720311153853404266697368694783]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 295013816049341118056844227746663352719879584401992629584506984067099959029709823607154542547497875109652005826127562697542718186521242556204478015246135824063678626697135646627200151682441876942808723806606371168673358379004855438267715044682703974009046338530982156908620773846476258753744866145079108620813133748464643113452734605995291901470321805546859286874794635213103513556948573208393092389778466592275751417520702247679343516352269109244877823749833551903844032913377289600889273939347336113724664844124211350148013678431140393230847972769765945583505362038012721929042900914543686515900798153840388930120336037896183810816301274393745231207469886193216831413348570818476207027590749233974977845369809119383543314415971788974292348049595546952118150278846222208680328637921045611811529130295385857967185451154586935234184035514705460558177361308586699519243334860041922826456076293643730520527484730013684804371484151050732865145952561865259395566277269502024561701699337603258039398449952525237892559076997373790182448617043381384719775215446556255859641495649525647494002322843431599047034709526077299328374011991642772547341353838423451877998311383550376143712707112858108833794843768616102108593789705040769292219207731046828467274723202821709685516518276845848640164217232570362396533232342313935461336925905259495121947265441170984305392684150667264827094130458517012562812513661550358703265408471310569528916309419462906417107551040627765730466999214866827737465358300139071168740914086459288048750196579496573389156696485158726827974956964106984565237709401958257729139127750443026959534372142480745427360862740094659117904038806851342815191094280720623885322914259361466291919126357007933540414384530632722043695870144302202118743841430071908055429752041776208618078440871022478860059587069924366834559574641272944685880644741842062337130253879154745384421797191774767224494000253070937730904467495042417019128286812468430058780113472709004668848820087075545498651112496952637172065421276823909685084397977576845334509504744455494907994464980018430157405506068407955267311400030825319660357384630767344095843481029662524301760493136548014604461748472932101031642767620230279347897092445479804711567003295401962556155741926592318274282639391853510704458626665229196996602337931050882038972279026095729537022145036277197113447791876573589188007376552809739158280716166439572226839644756380688131643958586453709748723939638762253244229284986061732050030009906663141058369747385936958789195763520276563752004181978957140506993818497554740804524570818327163486388789101277408750098252062454472344511973291554961035603503325857349966783226193076568587141215292334390015354252759062864268226361697062778375800282838495692493733213378)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [2198811229291168968606778945836,441057791153741311671201718647806853542191,2139382852078620761446905835825,85080734133484514815473901388221542708,2198811232538048215144958816565,3387273555357868333020803199286,2139382849865011472601759641914,7847317132555608342754781127698286363026113341847342870905,10618069070441135398666672552786045367008793674755295605114,30695147529374092731102593181922683412440275907024,7302440023786185394569651461190097,3367308141019678125708656046546,2416724943979443842336330510814,294995610878112840958046689,2535552680640932999160428196323,35341174217844525712438286040214968177424761288205601432792330655280755177,152332475609761617923699185,13174649871591812800503713645634609302120766854774173784978683474900436170598569374207]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 1118540813571349175434199542857856668584457945804117188348025378834457824563210900272666036568641275714983345305320634668869442449486037768955306305360921637587013600154974215189421355575386854662723665656548163367396757597376287917220701026711584291102073696396215050608440749107329559623361288319815515051821149604489908369235971595608897035815857638210415134445669921974393720952786820410405874891845705435781314843703958934132746038634215554646594319587964954927134257034046888007183273351668847307984646367365793672970148483358887176184213592169463361008152140182407657558845080184177703821718348989031278031182564332186402031741317751767813732063426575225676917675349685105794699724353102630239492153771948994237662698120323752701353692784321080846786448302772259793081304858099083134621083202056532691534502477411420612082786544513581729248958408884847536333104083270777756219229424494081138270517168458046627121032629179440301193813926854328366697192741984072891505754887423986331556468511975966107855121505075182293259033000401918160365092770575661713768821570023140650583993350549738617982092099239617277670030596063894496811301658527578947770003222230175691122377203714156435058051421476287675596468213607015406259108819841426561126233985418127341434053190965234521022527783202149956391989675827137850422558433173682969973836441764849470288150373014980360024820705046362596861840034454651262607728586462283729167500888428492884372451230516553417400028170086027872490163032734490885669902112208680427039854570912819816321746298732905567500512612311007025315693082446382970970304297305849846872774803522310963677652911751816613812313729965458994024297072141488811426537822239375093749472759049243998590322789012588568523627494925855525457270771721727759582812476533846702571731368712449808016439938670429743018943479717522522415733665407854428164792582620611494203110817437862326759886965939890574879691950962726296962645524222699791772915433287498806295676767102751398543701984085601041590119522282120086374540193631102127372450801597965146181057003800914286936292313624810639521093129957517786639223412801765726739755038175963707837628587477900835607190214081748774495555042639266570149620900974355477492560311024864597362858336759645783689742831839067060726785459937684374978158292329135677867460807599401785509508073701660092489911361283190104839009227956975392581996017802201591824058861479910248111680292636153529508222682095057346591120586546399892231085253407898219229832030180972859697571381273057801934209472221026110456104611183454710855242558322975113590967167809087491794489056640521718489504450946276953273998035471340531365656181235392805595993447615236634169652491530164953883004074377530273690320303324458854499450678021435513967778267072075671562348541362013526231379990159937606529407174079784273939886064833709396141081380234036156333819900286077817793568621751227180780074806)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1608233626903297460998988482133131018325288922701600913076207683841666147829314048,2178967915869959563756218249734,29598887322676828776134204464055112954876266705755,35445027850699527215264568888250603226322056672102,1881862310573575060661037986663,35445027850699527215264568888250603226322056672105,115806115271080437556525156189398422013134008349757003508446290471117218018154,24106424834476583405621153350473754801427374936873016934691702,1556454637126815339016407416076097027086401811890461067558081585203244787100934464935022457726,38168015469105840601132627831158031525615891768760330478580618,3712405356792133035851476180822164127652702469369662347608621199267704047549169641671623592918089053179747719501070889926,124968024784931221293653397936880102372449954001867,88596448748099920323561520523923197418481012750003615447498878192550554355420723651841812052588680457290183557227747338729276025283936760198029553857535]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 408785721677186642703133005211023964735141042448093120855001311238720784888320780729713315234987899590877594143722955827073726349735198081031105346699717387503650985307100042910779333331013449718473898683146198795297449976066581677210268247280756020979096693780076659029620578151134192526544807325962312194285362356542026074602441991362863549198375080346951046485617463939565332969565111621061227063139407360060275545214422896539205483724014641435183383664773816673649169301934518544055867905285826580717260254546976365262097821160481496353624597238626884962443367090128366722293460446061160253141932757403377364863315853462757661742316420880788523860804125169746159790694941438054081770851231685137156205049195663192816973084782551441175630541623756215571284278714778267599774083289978388322253378829367740656938205859680027818652941122391764209004724213024837100255711781552585183493257199277631408892286304828048126079106630332033984581107489517204717066653334792619146752612865744961484495115606651435711567379456692590347110803890505048478636395415387952362652902049982978998112989991823728712800385519398670963580261800123456287634241104223544633070601286476885666895743156164094038149871179372939742144175907985328302298083236769066674370793031805277769491573869041215603932064795196810836868999865892713406739563320042900565064857184516432822416817098957679422468032564994199579297374027666020639888341991142679764854574184711236537302458627110180391377942053013134407380782281836057639030056315495309402887653916581506452762741755497915133978090401359056419440315327572492707591078881329651070604722383682519784989035329136771757778559215807554278444565182780706553632267884001495555662161608018574575780600534582350164444085465971459715326078467777212385967093921228524417780355916551715945171483006778752689719394943515614576380467220928106069450968899255277585399938298597274157782326702412043141654592478707637717947608888508148522533854957672833215012253144157822867770975800893457150842970484898137093034500325407616840117196094140384901514768989635247969372747251335829326129187945032796647789781689506392440884919046685999070500685244623645499159732386191553606240830662663537164217992041686380397916167987980203761025077790111564991464043634479885928091669819583814275488289329005823515713202411257363379327667419019229975505340082935270818994213702289384208972917264275645565516915648538541757408441715584450154089786284562047611960642448353129796759486632237676218625025581219662814956696365365719469680944227975516180285947387125107703054694405359471463309861662652694312952589679394561105670917471954810371101736252875547701303588278594638711426893586411886529760947892512246678098377714328139042758671503036776824499091697867299433734445784581526531156601)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [374188267818976499279138252932044822262508074670650654,362204319768272428075597588224979480572084341801383203,374174018044071938837733652770326179024203553007891841,374174018044088272391345857816572421005360277882041804,374174018044099161427087327847403248992798094464808415,3065266483815550813493200239537416244878805413735447033323,374175845055059186604333521610966733856840999244035570,15903231575286415233894889966695925,1001897638950335826150932044725732470486523,7009782966976927081097592811301058728024089219063658678721742206217433219330221918216028415205490936512673279]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 27283524946722417775258572608914786494942718714125711655659737422293326965236401181011885768067709468940510349653653424947196598865269965288785182079925889983686109539588927109113091522503308666071453928630843601362105748886441444386900335898796589018053700183949951387059892007948535330871096409569102903597341875937083214141626234931794572764484048748442216215280391843227528992745497480011631771751326569812860553758255499368960663595275601912612589166770538947777628244996738566841076382250740560704629689211351961808128509667722999655220123569636056544873137259634106878327007784248890166298126532011580128658558668961318784464634260913538978358239549378696488709131685738977617583847235508681327544288542148939189184223012547228117602783485195425687057532235320606841417201410949076442982611834347857929852683112991942601036610839444707314937079973501019213617115496375851451164788768180928073298819565988393732144359891213752893042149066244896511764499702124987162791878398289532482187893006861773865623337962748024279399931572899246315296446519734509501912967906624024317641106448418976065407694865047046566945187762371233031454117165995307909991727325403765550344777577458521162002354465399217997776636667221526107201894611477346200357285446824702207175052760142059702402564320277866344758101215283607110929040477722881696626794054050881814230539797278592192103944011175586862132712732335686224823260667041856553136281398067697136424962149236656687188212902680610993053961100325690845262930412407090140098763193496806870315057696009438694916782283734923689121235235988023017511521738766036916454967812088598342466880633817314652954182695912524282807413697205485146678137788267211435631638831175209603136326192264119222371179271810763887808021368474501299852010706908844792493222039421642376143941540218662090718491432584389933702147059651036979934618393814590011415372376268102976155021028439848608483632478580646540854512747910768464361200406639485374727465452932442784191393932992561596397112383072342164616583539411506524474972209368837596690477294284684433229823284981090203016122518906349843231190968526334064464903508319190715303683540734710751387966876735343785943509247059755740724901750678372835617787536648397867333009740831962971561065469575666312535163046138602020608463945823407485917489393366293177551227632533886920000280911659805708196841670149650085379816485457547417648236588916783513789712547055306264986468639938279019257264713810947958258157325805461940661388286065750117053731933681975820870869233055350214551693409440218531867303153775578125307549145369160899263351324446009022201900388244203387726710003992797237966097047888803288692584030194891064437915342098153620879416706714526812413)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [45675539312015847642690362717264584363913584473759,43848662265352218994935756676369230589343668795225,46406290130681299101792205133622725873741550745533,32141850767376534821700323766549967803522938198264339882997734,29598887360791777590335594957725992284822006036462,80386203198624791950027877494276306080741982369782,1862084283279506311371218122745,220742364804605978535997560364302450145365951781696528823293886005665585068031]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 902759573368749954527041563297800534776001931263181538937477083946857882632971433862440609564807962438741535011083946231768531719467253158680639009664065022370455973163227397539301717864722751181279664857073684590543560606998276942420501754642865476769072022590342049160594362744306330137730741164168119574002750037200408795236954008907590170886041005097336829659569830187229621747440423610459249147575275429377302164219021232385331719999975322008932751371007215624604742657095792122378003464244649208087542726925931958147014286651925673691304967848904830774958960121370931931192190861184455835228467781070053052311143544640994754391233209153995477706666052823353837874967670124309618029527560147375483941409089009929612302725292082123635460603477060440913068892355414057088134882964816573363483885536848905523801419635900434423134250998678867841242124810213752729864135138355717349590775837854577092012077182953528765228477661173352277804264480578310673428924123436549496713970295895501396810198442406917088041077784130815213010340653822195124207838276702439024333776689287566148588778239279211599956258612674600722120206047896414078749174523554348248106327294880165870400906179708994417432480538286476512919969435072749483036533785960610604600525012482106324264114262407090488459180421654165894660669291305596658920142531558179760568180369238776726540509428881644554295835708560944456608320045311806883116473913042394427226216320719700201506571572404946936659892573555682675500814288808314597448837849138532357253817761466401703359195586420399226678416557436394507929224498540076764506382838044938446021254578695282078496173728560017266148431273562441000800134288061694393340900632422589832770750149840961302500665499273964716923706923025478917962067532307284637252338684269023225962015647535589800018778700344112111931919502969928649739899732871606097165399482289539876284585180075294060430193395002854560832120270805004568256016277119272492048021797118090210989848551848392652013753945241010989756998103910290596333384484241156281606294270818711045177092684609920725355588721037004912481936958617484686498331798567714627598212539541586872322279223235804753934892774428044922141828388484020927148873250367084173459397357599043825935002867383259827150053977591189077651070505376489613183707241216883424557225049841300913525249385355064363905473840126231054898102873173919718775022319170313408085853938945513446943352676045412989122089747350091252958735873900847046245189287281361911511572011421187694120002047673151086246314095851784180410875596027159324798297053157082833750861616642900935956188981000882694324011661516335231981557561357365685444802402293441538413722394316697989540509977849499667229665188018452828170843392233846031523239509431081985944062594537586528116230945837508520346080)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [53840062396696937459665330461904894027]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 76 s52 30720 (Replay.Compact.unpack 76 30720 93332100172887148841913469600270418063340278964588907256672092555817968521995545976770159562758431514500129136712071727998321140036259858919326662117270914215173929667158314685909635568695745747372625060351104901679924742536123931562423943277902114671676133172905078712411503468656628879031003902413892040826612912240042816458494368524445464486530876920192433450969059229833417163537391751408026151037902418372263120)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2720083094205492000854032 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30795
  rw [show get s53 30795 = 2720083094205492000854032 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have bit4 : assign z 39 = false := by
    have eq : assign z 39 = true ↔ Seen z 38 0 := cell (x:=38) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h4.mp (eq.mp u))
  have bit5 : assign z 7 = true := by
    have eq : assign z 7 = true ↔ Seen z 6 0 := cell (x:=6) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 8 = true := by
    have eq : assign z 8 = true ↔ Seen z 7 0 := cell (x:=7) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h6.mpr trivial)
  have bit7 : assign z 40 = true := by
    have eq : assign z 40 = true ↔ Seen z 39 0 := cell (x:=39) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 16 = true := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have choices : ∀ i : Nat, (2720083094205492000854032 : Nat).testBit i → i=4 ∨ i=12 ∨ i=17 ∨ i=18 ∨ i=33 ∨ i=41 ∨ i=46 ∨ i=78 ∨ i=81 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2720083094205492000854032 : Nat) < 2^k := lt_of_lt_of_le (show (2720083094205492000854032 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2720083094205492000854032 : Nat).testBit i.val → i.val=4 ∨ i.val=12 ∨ i.val=17 ∨ i.val=18 ∨ i.val=33 ∨ i.val=41 ∨ i.val=46 ∨ i.val=78 ∨ i.val=81 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
