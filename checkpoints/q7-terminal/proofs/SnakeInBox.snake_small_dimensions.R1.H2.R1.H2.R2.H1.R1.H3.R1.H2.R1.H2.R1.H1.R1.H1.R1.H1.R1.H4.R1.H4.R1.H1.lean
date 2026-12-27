import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,151735020720131,46182978195460,81367350284293,151736094461958,81369497767943,151742536912904,310099059052553,327691245096970,362875617185803,433244361363468,327692318838797,362876690927630,433245435105295,362878838411280,433247582588945,433251877556242,332092513292307,340888606314516,393665164447765,340889143185430,393665701318679,464034445496344,393666775060505,464035519238170,2911758290802637288882579902491,46981746716,49129230365,62014132254,49129426975,62014328864,62014591009,278079800105610851337310242,406864673280035,371679226531876,512417789546533,406866820894758,389272486318119,406864672362536,512422084644905,512417788629034,389274098044971,420060960624684,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,406868431835188,420063108370485,406868430917686,543208410681399,420062571368504,402469310664761,420062570451002,21208928315,24430153788,3268289863133344099724308058173,55572860990,58794086463,63089053760,58794152001,63089119298,63089512515,282920816622902522117689412,204530908565573,239715280654406,178141553659975,204529834561608,239718501879881,239714204815434,486040249208907,521224621297740,486039175204941,521223547293774,450852653797455,521227842523216,486039173369937,521223545458770,178142092431443,244112788262996,459651433074773,490438295785558,525622667874391,490437758652504,525622130741337,455251237245018,525626425970779,490437756817500,525622128906333,204533591281758,208931637792863,490441517404256,552014168559713,486042931925090,244119770468451,244119232548964,512434434576485,525629111111782,543221297156199,512434433658984,525628574109801,508035313406058,525628573192299,244120844341356,525630184984685,521231601340526,521231599505519,525629647851632,525629646016625,516831405510770,31947657331,33021399156,31409672309,31408623734,33021464695,31947067512,31946543225,31945494650,33020809339,33020285052,33019236477,26576785535,22281818240,3664450022650534889795930886273,66311590018,67385331843,65774129284,65773604997,65772556422,67385397383,66311000200,66310475913,66309427338,67384742027,67384217740,67383169165,60941766798,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113222611091,274909317206164,274909315633301,257312834621590,556419732115607,547622564303000,547622563254425,556418657325210,556418656276635,538822176313500,538817880297629,279308438048926,266113761120415,266113760596128,266113759547553,279307900129442,560817778692259,547623101763748,547623101239461,547623100190886,560817241297063,560817240772776,560817239724201,543220759761066,543216463745195,279309511921836,274910928015533,274910927491246,274910926442671,279308974526640,279308974002353,279308972953778,270508584964275,270504289996980,560818852565173,556420268658870,556420268134583,556420267086008,560818315169977,560818314645690,560818313597115,552017925607612,3723878398533908750322635641022,398064284766404,398065358508234,468440545136848,30506893365331175986269552153202900,454574999821002989960433878,468433028944092,3723878398533656513547049144541,261159414072083252743672031,36011917996005155180771,345287726633193,336490557739242,111413072107,102286266604,36750057930947762262256,113023029489,468434102685944,111950074105,102285480186,109798592763,32470161148251430588669,308312981921943310526550270,295005647095979992025796863,1938453072505124126963317885607733932200195,250568889313218673551303019961871634695,350532849834202783511673539197347144910984141119140642374331994474,297431763849446150641553771,3723878398533872666546276143468,3723878398533872686337485443437,249909873983393047769216939650610631023,101210689904,33207976841616005435763,3723878398533818651938318455156,10151837178515426547203820084023100074241556497272212722048,2139393737724758612013144609153,2828570663971066242,5296942202943338334030453641775992195337940365553537028502,101211738520,3733781915305948501027127824793,301056917436314620666515866,28558900489821163078034899139006875,3486193907448872443835126157725,3477198968457204126,20284875877634163164006128634532260,110875087271,85080165988320244103218655056420966828,3723986006510153318634271969714,27747505070471363116819264557584820,27747901236672704834013159349850549,3763492480381300689674971222454,2816385695874967195155961347039663060057399672686077533884645681580906556735394247,138852468925220766119874323716672135773411310473684,43392550526524982083826422460206470634466467461379198400729576,9318321268292367900205187328330695222862094614753277809144,70713660409590195770368332710489283559576643949789393466233343]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3114822564697621084994198377489932185490108208704912876370350762888918893862886048682492114924382695152953782854244679654575917934901004909802562084707892877611394231209435304766925575206154676013523729843531376407084806672417557331495471223131797396922449325713281310254081042015317246838590156938381953117369094356626827061084624437016303818872547961594521250050727449649635795469270411839147542196934871628542131919854240282961281353138563354628611098171013033512183996073144009728988733049848543416969719437379543468028555756589449517917264065080026968697051572193450890738434809621848834160458767566198777937865408928391260781603610234813515343926144223610509925706288010999907990967718979076258052939553525514220185345653179680198769144655244368741581896132734063585786863276701731039262376224800227282071230249834505693909450354217716467289382864349867897163422792573484947039340241926940585767307912545330986933111791381234742444105685865259319029016809325772842188901077744372448335437552918260590241571321694406354315133283554543459596177373605263563960072129512755559553892805235444975399349303788830095616508966957760033314744435714625007073375425940839420799690961421385548691006749950436859415761806503568063382601560184312851328549239388611600687699731218693873235890650698645705493993469222831693234896151089857630782554974302966143558487283560156885960057564944071728883688903827199565170154704785978646811027259751048969279240271470202702970046190262605980835424134607850176481340581702881856674129251278196730160745030023133509090193119948898423263947694294645137020823204804262684581665815529811946189445452214697601726967266010003739250175030567736555042433293671062121941447098569400216481781125531983592126729546809643042883189599964532871769501694263717270315865802561888470515005078399013763244915994592495361776651876757365158584361346510381980359686678994412316383497533639064813142697139262642651042336300969894000977586083736160967411570731812390609715606784418148151670460403079283898628571759728418832330158735209229757810951030881850937181767541406800686373573042461375434022089788703573312400793624892614471434085296372011967593271885668112841992101616312334911064860091684768026185939106654850644164171927544520876929827730048173097821458784747386708802867784380842065019284747044655642131322390823231350011006742975590903112343795247178097919442886291227139827757578034788132140463587554241064920770557079403819962084727340999147395252174721209803096193003361243919197262422236041226559501582410046083622446755850994139472544854493049504212722351988700074668376038216890587572219339012466369753614477873759715326399447369181558199078851952132308890392289663316380696640431068020058198489319341425247550113129861512339287659600752786076316588172296553045766983991751895636739115997870113498648214874698338195302420026149598568758374585919735585497696528405945167734657414290177807902728157702476421141616694726283250304870330043942627519297092650628492114942996615990377313816521777406067259775147556975587124951760355444127355593111183251837203999654532375372671901987454792554502063254734801865958230565686759465509098948098455512387334746976606827450411537338001128258104304034926995129425869359007836310698597283597973461021383374964718241893135687555051742043409572626517771717358183029973412606333104131714267008033102477394438342340305071512144655990469263897110735599217357794129895427869392818484864804431176807891211446421462209856017179475851812097626492029606638012766378981555502362932069639970076239379515591756240655486365544162553062796053556285207440631477704484293959896047718961404066230241274200895559985434384104073154466017171962694244160531493802846715906)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [32470107067667943395997,3909597323735077534,1911606726309908463647973577376,2738401896146440865,36749247256602929566372,162183665868291610893845926274540933798,309521907741522755330183848,3763492480381354750475570647721,10385811967347694962967165753135787,2466237714718169757560147808940,2535602259293131206185735328429,2468265072335000239,3855294611787322032,28558900489820572764194748492452530,301055737060873274921718452,114097164985,2828570663970149050,37339615071783410504384,379621450422038109478523589,3369037809532736198,2179001770368223919152820294372,77833704934874752916356901875645596029682268574486,25962752096817538851023880478266135,295005647204097169408267049,1377623210552005244576230831912462980813702,33207976830610420044681,138853539469905245913234529062049234633521312437137,30992789678531565498054730271527828,567352831906712,39195906972,319167042423459685991584669,24795162540335207420830,29517817253581004346271,29517817271175069602720,324003336069786156507730849,30107896891158669956002,30108185121534821667747,30108185147923100734372,39846372423455736304550,3134852824983638952,3711348761659151274,3711348765417247660,336094069753274360757031853,336094070185633119124132782,26861305980577678693295,31584104822205959607216,31584104822205691007921,340930363327552033328272306,340930363831955191593767859,340930363831959589640278964,32173968282603196322741,32174472690159777059766,32174472690159508329399,33649960036470056162232,33650104151658132018105,43388579648772437709755,4143711926126646205,4215751927441757119,4215778315720823745,4215778316257694659,120960507810756,129756600832965,402469848454086,411265941476295,398071264023496,411266478347209,402469310534602,411265403556811,27452034198080779260876,391704363136410020340700109,33650536567599693697998,3855534333513405392,4143764709665117138,4143782303461774292,48701314078768254817238,4215848693592888280,200134472864729,472847183614938,481643276637147,468448598135772,472846644646877,508035851195358,516832481088479,4215875087778288609,20771713134087215073809799312282596,2047375332365407694500056957029581749097446,4486062474086585319,30992789678531565876379095108883432,2466273990020489083336280773610,93547479530522019664624067250888598668719336362990,38223563444901229499377,2069153403604909313644324564816465576989683,2535609513438380711120368276468,2476177509891185314930331718650,2535609505025602480425011155964,2386981745581888718978682786815]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2998167098390122190657459107606024695481631580162243441149576877905793848511065852318428986124887807044836993147464177705234927239404783589922384773067444988520660156489274608067890686921516047177565807308911278604666529150247971633050028962437964326901676038056293687588207336016842826042493117603121090752566065429949293433934224392919984080018596936354251860927604995415852651441067098706994928210015417698963294710397011642319532939591860389819873224786608228964422704420669517026047281846855836133788407495832647767157719578243438656169676306964760875742989360543006311877139201616371228792280448327603708942057834711130305728866926266233357263405002308156982322175846222710246506104540536487629144770610548182439356434322474171460021261277004041360153297790611415875992924544407734905329180970026771870075194672633416470544885921516264583834589477390712059053427976467439721725945004345187869136674285285544639955065117417814205312505611697881490103505652290643981862428581037394971029191657083114855101797048220034067561290569476872864761332381169606205699857791565367748004254118648091774262130917685571938388068823852798258289623575761419250085528547580314089742987413176946586221256995637123580549276469141366493445884377804551965359504261580740646225047215042320232015186993624140687740273679468736028044638009045064866388002425283884544587896047918574883397133230040582639979914876929128627136650308270349667022554129141870781393929149830648222957677674458101505259744804273511190225049471460041656820159948907803599473705136250870290398016920787285727774660624650427817645245702265756453037041731515484080358621779891358361790521068404022108424434658256403491203043506354853893668275464635335648720010170489280570987947340060935984259089563171900625538307147202957470714083982546659229599601354751706808097064555642006242952612878000886317195013808175919796755015986093430206702062258856261456923627945459163465280317090743561865188058547997811943168660654500940339267345008817455497753408169074271798999758936939843341757565024816596767800141346635778824617838647744176699092862681185227840095610015384555657519770583586068470819454170683171517885994923242815213601673635540597206472874968708276653191727933086880320812626856816442380907361867964608361607216263986340608480577022701927722834867999016757738426376848393688078103294253081418625749723119988887967934061776764464425097480738792051672153421153372566085981605072725137808528821268955112115989981308667814457051919842718478765746120247525121910531043979272314537017874748998638271714805263717119593922828771578658715927827947138305287306819200804422988060332514256133103678490783468195033108514765120963964481114581299187717643038885691307371730969920898367370093741961854807710714236799782563460390864328952375984307752323191275344113908723899624867175589746776182108602636531842903421441981578857159778919009400798669097648968335493221140343626741420155832161652532254570062069320853044605003203261678738742616740525379617395530209308882756827181131640458754032982211394126186529474015007574416744033013389098739042148693992607766521082447676934)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2386981745581888718978416481281,899405343495170,101211411464,111411237924,102284432421,609134273762344,101557443197612856434627625,4035508973682332794,49017005371816762516177075896338671612837148634605140650300588,79196951726,37635699906033354151088,92082574514,49016833681418294042615001684721804223258118934175293444265190,30830530399283615123786941785871592,2416692306082340262381890442473,49017005371816762159305233111989590067998700935582638131451150,301058098604396090381243663,1393966071681323238699775541481266995041558,2466271564641497293737410827544,20771713129250330392972684065051932,4139811735620833014505708590365,3773381483992414502928971339040,3050424501049752422387882792225,2466271564641623431916009690402,419653684047074223209553838654693453721373265296306092198428022063,301058098604371898172446000,233964330370480523301738883669832734014,1053684231557187482710744384303324632987428853398771012,15701586729957516055235879794950007807728588103,27499846955718998240897835578750288180110933965531637601422234597689202152,526611480272997516203821086911700100134271334877751807768868066808,301058541002038669656856058,526612886613532407738997648374870844714934529323954269401867097599]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2686442309798336565834962110862874760334307889117005578050640019364132565558003669176793977338383904085187775946066887038325097658689808745742283676554210946818214577901697806801666783836607141248037682800834349635776705881993438076587862472071806905958188220946595012273027251088282810868127704591087731983151740720018078783364009465013553916311653014651436618941288771419717960781761752860004630020661414679847659251549922064252252667203036825336360294782491935063680933078818087011528952144434034047852437995852203165609158978603212469507346874040952276861994154991423926025517189115649980775371450875410881285890573079513628490287692516106529450518548511892788870189375687710255003391128911849871709336946516680494509384434878911756545510150355253176540671424151321961177068340759288210706130938796069069081437069013772793288287152555088664704071083805011696097875815617269696319733414567682776041682348826833956490771408519805935825399441116077093327682257219806791656040189144745510833859329162444105653473936783909457182183400572946969586784888621646107327993464722661746938373003802907491702404510094177281724534512823116639222352074045807533766377431186595594298162461827249339700379848221181246232297063887534674472822541133488972137485255627693906508574779137445547626676734215699434963064385516314757479351512582187088273307356612701796978741950110493108400124735488162223228949998626746883350216366949393018951464721618416233403982227258027146786064111352042293796424502278730630843435701529007773293621932319559334191969609862526199338345038151513123441838327821056249981058555407316922535363048409863043316618735819822133597904694410230336359005062808367607604472397461554053566325001290349562041431953228922199000202988117941612620300859400403693718383751151300192937430068227071559322278167736067221843231864333976300368733726966162508756092344702375736014491802552506827410625037725449271334310479707053264332836793018547335580900161096122445347464806763232708322859573505747720663622531277351174228099711198897056356013256997422614953911467311456101003886088914367606254319997952664837974990014002544971894122607490426245213531183018897033239934964855124733510819834621166912833447672252536402047215323799613319259466785578538188030651086960186051736336160593676669315119692139376984140057904132975931477376386106744655154255089590463046865610311794482990947441113634513354440283572672502924176073360236301513167854489250668316261441000171578655388695519069713614931902041897792057461195830700730080781326285472825435796033132093719480583546033221440781334161671668274206930965380196167159691026442614268841324268329879917637562356507302658144864760727295330061123692981982028455104604402370216150789794830361511653849751533936714502980146319076208304799343248127233339171606433493958180819294517005190479776764334532692774619309415988003580889473761980)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [8631760271732880990658942885372081379583682327806309340701,3763492480381030438512956446239,459410703171527897864082977,3763492480381300654490598872610,3169357424292756897252252849826,8631972789051608322764595488724853165201670619470664570533,2525699947904613748608421697191,11374692338253528000999674354067571808320526000,10385851615283155049269660640614069,393640733710007,3224852227480262329,30506893365320402961618709281248954,9679683183549491135194499726177132391584667327,5983500205251256596998900842556409798019221030375157995328,19554352559233979247999911381571436,36011990053599193241455,547623098324848,3773395996563116707417011787636,50021930211580886595507686994093950488631144772567380695521229,3981650504696469468,275160580959274943604685319674409392094,16994496445219478692866010967479810850931087336,408134147736018265733776717587826242923707708112879255731769481215]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 71593712519004563512591686717130658631519987437908621883315927472421247598708610026031931580840835992206782155557021843963455433117604712266891436703483922440937004733833803751517244077546017342390948107007441540510544207205560339002898388810875859905250955486116905192340713413028140759294022784054333633433032065942189961782761110556082372075048940193303407405766743998878255807027359130452195521820236967039811811877934303585546577042223360931139641655129398668063463345785434521817972521454355628489191591343797974662041972089751957993809355848631612420150665473379396094644533847086250667481465537497232037224741877226310267160980702853392266301929223368959003163286013619551743967402203909314199746718476431155788252035331461887526188972556012375027804313055639261126102116667566696359706668696392507488772515121062953677847055657215432349154670311436782676811231528382664968375349924849174555087869203897300945513009859812718860036960165719737420934423774223978490410625524308493081371016544515565334912317352571014148789869847835207474878860230047451884265543241638325106917540331943766897045206453606728808694866665652079236663440309228862393599940915011599935194948200163823103706729084944773781764269726739853995726592361227460018129442446306994373886008735019816701994883962132401984026683189270705684004157884367352502260303435822350666930605692229351194516509697681570068800338894170245150004571848372958236561758361629812837572838481034942096601155987507077317076791103997447235323820373092130428708670387208919144154222525925328491432832119579640739850262465452357154958978506665575319995782388983473619764131036424434556935194132896770827322124002438731821496584089833860195021784352865579621808102384918888448205646858484587134374846238984440523392262249218208309252350072776860405154910384744250723220828561748460773164083530447346982957642937713710309570101527470798820000238571764819313862664334575325969106962511741610628381004544482222652178994208345716479101743500777014509961004082425477484431774958664416391491809307454434270912911510517975536832919654682001359628255396261760275151018259845862341275962368056106591741489360490329366037169436480522882627824320212394360658858364218022896336426242541734257594712671135228366490329282416055884319525360168348432898020567625596233761809768596245936435906929488341964948403471218611852919865551661511183502896787655436355594919471458313257390223107481565891434150796602513659561626595908903322177703263961646779237615955003607475452340394352789453653432681907913526817112523374185351699076527360491909584971436409097105948366335559060155868373891600140039641727625786434565936958575606050425823797959327077883429384521493435887272518705291200291448538459701230311796651398053340811659246253767304630915278843452089253120281782615395225217186598489000)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2476113429001218344078231377942,251482546378110312668207127,272039746142385536235870253,113023686702,3496097431305398786334775842863,218036108144396020681719056144184383930064440574859489677354201175021692360753,468448596138034,2416716486811801317281138251829,2416686261453242209024809801858,2846466286233032856,36750256177291491481813,102821304535,3793203032468739777818262509784,696982703330798930958641585321491863443674,9087618921352024811394728581339358,696982703574227489305465317472948042209530,5983500205251256596998900842556425515087947734076715768138,2109686799574367144643660093773,9679683183549491135212634941636916339394648408,162848036724792751976406698364646103389,101553901350693110162790750,13737890662200313272906749523541115590641064287,3723878398533872666537954482528,89527725405516079049145642867758947789841294236032,687871127806771096188865425077134865741865677231870180275683891604,20284846161028591721209543445682585,379970403111800977936117006234203086113863636589400673831236805127265003018682,2259616495039457495967058600229627152308670,9318210502175029241387722487370472030379986558997975144898,4219006047621419924979259283907,257530126901150262483524039,3405101791461775816,102314927883056505791840081372924224602166291339725,309522645683396082896181710,1852895992334729351596528903517544614970466773988012026131415563813774362409179636,478747906763619759244777973,297427631472515647007332855,31436783068981357713913,2608853694723848034072195616028428906797876890285498883860525454570579256344058365,3909592891598838271]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 2510578503791038114983575148996277200874432645921232448698959004594085153701497369033768818281726167246713198704114668345622411900275201198003693353998538519024929306443012829548236557119759996733034354531731793205936929976870353656499500497236860884720190727910949325928154402999733601102458686578049574772683620188699599223360970211547809526180190333025359214771348218195598773044787945362741025386459664799899670641035230244729647303345943696669875061718763032585931834295079191008270023851937145406995530506383697790378853698651726241273545198651692374687424967030994758308429201551779660848481988637954909147382926778896397659148488324802551677532689652310315589694188645918274819841775778773145554195309401242621245307112224655226258929862436869243611161844610093150390258866538956369969372298691386171722963187344984143271054397325504617713671698845502108226970537416513258459150983069378846700522920299917235097871793362172304242677444443814142863086684657760191191699367190342124571314917133999484431979834753591317122892869372839963623669632532749457035839033044814845824155436596894154914046561240564725104231483608858148502218743834529416617131702638213660534998543023274084323717103272949062290238516747252138666166660728596034342844497315837192130019629444227379122839870439935552627376293624948224173089309570476902988150959507358478713367434540427801085974443841062411924263245694025495758467770688672329646280146303117629092129272598258003781008795508682339642612806255880924399465493134905176534288883196148130221143184317189578743302591270176634264109307015576866011712040355421459774503139015016129896390145671743065498824943733517612806949547076158478929353934584640101738065019888425562980889189995126344263461669675798187130380049862428527073063240886246705002213326743151434684649030865471609885695077848794514423566051410822134707415817648788553630827903847116465918122677286912708564237656157146867335223902937610515920996873806288239043973547481628898982653605097218258198023086878545659360271312056823219836909275447136977771972217130287686044847354899762149277550349840788095782015152999454144426583547539943632935378200611147460379866773085980004437845508080389582535146442732860135132001595919796758328060657147653776108068748525077312392903073324487978749348338054588771663194111637306697049933632046240548396157603680431346625660262420049422372704739654840875776828912519693441033520861445424751371246624035126887960730600764924010553327573727934565301794377058396755259813087836930376531946488580114921616243639278706987750591721191426356839816457780793106236540008489176981621598516723210258498315360270894558267692562316005045597493618997858284273789092355797696599985937712167357221730678430685451976280952205357414289916341788438436987663950630011165098010861994950786707505176335392906755467388725252369728173661532686454283927445300)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655847092,4630230433353636533,88066000787961100660617647260485692011685762964157,297428516934245611226209192,295010370129103360006691754,3733781915305984529824146791339,309521907705489559727774637,110339333038,110874172335,20690533973234595540424794495196080,4110115682525797128192438311857,2535609509748563508814213520307,696979375635865440794415236090391373355956,102284237749,2337513710559841927693408279480,114634300345,309522350427347328759077818,20284846161032871924516318848424891,112487013308,115168025533,101209381822,114632465343,309517775202462680950512576,2535609512109710710468713061314,37783526058004213341124,112486947781,3733781919438559667069225147335,3387146614605051960193750604744,25962752021863400147132920974056394,261155133526665655663467467,113021459404,102284041165,309522350427347328489659342,3783299521305122741461758974927,3783298311640982981925326920656,111949290449,3837500125805288402,2900663432448318420,37339615071783410506712,77831965416829660966714812173440626645092019018713,20771653708129330552812377542400986,268413411711560619584592861,1916613864160979947011366254238134029818851,302259202013680962824379364,308312096280054001072413671,2139414292858685480646556490734,1911588588438081488895001271280,26947491522321658899104927133483089437223186574311432384212940941446159350,2139403405146746744934171712504,1328613910382623035126680547488981972524031]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 17819587188809071635630474437030592946731916736428971795708966424754679011776686269840399880937214411831977969081693665314586807108330217238409054298681310763765419635772488541768443817716361095709903227157007104312277915017941452841032350017634120836747329744106965765024868572272836040083703836175492606173657177345461710243608253884986674314989003742583982016145522255800018695994132011735694930882861343431581695320651055187325688618103153477213709440993931644072537830527080246933497081803851340161876267455171226533719436951558631354414860401078599596470016872448931515484993020737844277215542011973940239208402718551421214694154128835857409239181221876583872146570547476248984905031462903937166485380851887019268133811037499131427006928626024420851692066686344720141078480233493874943464109413736977978300425186677257925010105655898911629698168572755888036052053866710329843105938958403356352002685319854201174908418877000360429381935946899971725036656410954485708721996373556023303963899577238854233289785322679530357095747946292859404756409121123600749281582325373268522611742752226823873141015883040582356018928684880289430436215966002343565303382632829121259566474779964901197192029057812238493870310332933201182103071559798370310349454621453188992460983379385099022186898267540128406973037622204533243056492728873909509147756030849138810619046360383637515757026288195630198996688890330498522337549077407243883562066199859162061792705233034620622947875392619957274646469581712680556930586125648073921475544871405559983152126783402359665082266252016019535515196763852353515687085464848342843112902457029933308024594994009999650246354582511927892174387302610967885885218661984315736099024720329628431232191139850742569364261434278301193026125208201470091073070241693093707252703703402031079184719095570068369446550123348638728419639056278668601338398916552250711218241622051578992825210457463165736836163782543505406305477715744573413327419014046097751427783513576252257086834002818286742916879580016844388188209201589541272258921002906582065844506300638439637462620272229630218491981825079194669058139140948739961449615762204750675182378421398165100720484527831377603481876388228849530942349937004235580696727544980923908163364514571992887647649059026875810291851661185340061464127255018572091537716779011836695207492570320940492208810834477289478297643519846123376343600347901558174721865548981025721334442196831770668649890654792083462105485122851231262230862053356068897815897168977344806803155086339705149653840402519828206189997728985374301526950215602612197206171354149795797065438714242518051047207770777908858128698025779410050787852143360950573537547768057718796232711737719168202983106974175569072477800724780997652761375261688966360523641710909671594121377475696596824074427314758354702085060863406314883596261710931853381593572224424100851403901210416332237077807616532237156873083569872)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [3289488712828334049208834997239712986317603205934219355869112091352065,301051014243997462827768834,30993433484732839216586597277998088,36750112053307322604554,2179001774795568617424694123531,37767629745695075166735886450064443867655236058346606083775505,308312834257920928134241299,30506001942105612290022095569296404,3763488853161065929439659826199,301051014243997454774672408,28272909954656745228777516976565249635787917995337552982453921995817557024,110876400673,82955901986,110338546724,3909566521305734181,3441099793833663526,3909566521306520615,3333000191993846826,4558164037853518891,86177913901,309521021829358088429116462,2900667845796961327,111946931248,279293744178296237845060664,111947717689,115708042298,116243078203,3441099793833466941,543216461880382,268413411711560621195205696,538817878432835,2139414284149948771611616123975,309522645665377284733541448,538809288498249,102283254859,4053725690921360460,101210299469,2139419128709628192471013137489,3733769825604958437173826886738,20203419379522542775383481527213143,2828601454055201881,2079929089491877701312470162524,278081423725371495029709919,3060342529211794655077980970080,393664624467041,372358007887384040822152291,3477168178373074020,3477168178370845797,4630195248981482598,1916638458125018507984374061391177277512810,272039746142106232361491570,115170385011,3981650504697388148,3723869932510838033847187840118,84567301239,3060335275214119078536250465400,4053699299419364473,110873255034,305885389230775280165592190,3733781915305984538622387297407,646599390632283280168765286973482695849559587313130639,309521760131528172884663440,2386991418316611182935186611346,4120019207563023184390914055315,30505942512520507894589773817060500,547622561389717,305894982708713084797328537,30505942512520507606339600282033306,4053730104537193633,2525703575124884535462131932323,36601799413621196594341,261159709220025824889740454,295009779743183624014011559,309521021829358072054553770,30993433484724132335303426693504171,308309292032646041167404205,393664624663726,2079920626715974224237244030129,20771713123204816301605542233119923,17526111601279579430322238547598520,85075865770817532453668989702746283194,696978714916476474264982386933970236349630,4110115690790947402684741459136,327668424645826,111409929411,309522350427347328490183876,305885979526554850129714373,2535602258555117275268959968454,3763492480381246631094869957831,3763488851832684163550658043080,30505982130228542017157719531494603,2228519375481486008107172142291,301054408372735064688073941,658861771611135318039917327314737299070170,309522350427347330101255387,658851136975565636971691910924628455464168,116242685161,301054408678979835053251819,113020542188,19797543371422103634332423969348861,20528274693979708235415436524559615,3763492480381246611295070231808,301058836167914263832042753,3350812277410798850,301051013685478532941749509,229719520333741153487625478,27747495166951048833777065364593927,2505891698054791874441326796040,115168156937,2535602259293131225977212673290,2466273990020489103136084237579,11107099720120176975757126215014334220005678355,696978715159736631650144885105955707690261,295010370147111160102133025,27894305572724049222946,2188929472002876404135522213157,3050362845242548135563302149414,28558900526089675608296515823443239,28558890615315806407566541582212392,18256347678913287934654244387069227,1125508632103991030462686182256869025419969172814437680,37783417958417406106930,4159633288820155353187686030643,1203380024952541197647945583918601238224185,25962752096817538851017276697517371,2466248598445738116050577988925,18256377389476297719883186290269514,3723878398533872664338930376011,3723982367187467326339911818572,22717170371062338806881139238247757,4017683700299799886,2139420337929748923379275767121,3260977809439726932,658865094681134689894542967947734140198231,2139420337929586730020476231000,309521760131561166825889114,2505891698054629703074910248287,115708173664,261158970269176840963726689,170161387157154585189711884206973066594,2476164204180790063686679862627,85075865770817532453831128086229949796,25962752021863252519130538699431269,25962752096817538833002884093713766,558584391507303,305894982168248144163708265,229723652836803212342009194,696981374102783336584288512231770889919852,2505848169197843091267099696494,538817876073839,4630261234711534960,3405119383649787249,3050435380791725033106872868210,15659604969511309263837104999996789,696978712888096815043700384670390925532534,85080409377229438570808282338099338616,4486062470865821049,551988664081787,305886717450398385488665981,3405132584231771518,19960119603223666601579153784282495,4630248025539616128,35274390528624593083777,85080409565408419409273415886410096002,28558900489821458297999871284518281,82219102181609616216117009391727182674141669793182,3763604910925408868345191472543,3773395996563116707419159272864,276875892503038181134441889,11062394778565036960462012813493161023825812905,464033369693611,3405119387944754604,32470161110855148248493,2466237714718043645774659853742,301058541290275644221693360,3783299521305050677263940033969,511845829367529386793741775046173029703090,461828554846755164491029939,305894982708768070848748980,3060342538067312797524101569973,61149356139072222536005628373580258742,253902021312825652406754744,3763492480380868238557358759354,464033369759163,261150115777978264850505149,227301668694507496554765758,459410703171492704633396671,3773395991840173693419876523456,168831915574386437210405419417130966467,305890112173789270858407368,253902021276796855387790793,2178967920740494672309856378314,25962742186043669650287302456286667,2228553227175755047148752346573,308309292032635029942902222,2505885651211994240328923127252,261159413819881673613483478,212689218214041012613627259220384062936,4630248007016652249,4485992089236020698,3060412656207626294195643915741,301058098586432271553437151,30992789678532008598214867998973409,36749247195020614606308,301050276302176912354680294,80427705743796209186721612236208446951,3179184782133857213492353768936,45803153812212018874504323989431710922491909462046297550888436,5419550830796021552959839837841738820487604361680977534463]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 5229339434461338657139964471230881998427277422278147463399576381996329244202155525995138523345088200343755506877511892981535252378629702759370391022921875017331499013741198063787153900045825266968411457974790961569730656182675441131012298886330932092307409702991378391354664150346675432432197500407674852723388894731951101783779938066285943133058979444656350287986569763357379050967444406080711122601808240614966626299980307913888683167669285842085515604199729593074452817503454664898993686626404109204054848312442725653232093453670057229700968906911378824394382850180132786577795454250091663380899575259961169839681454438052329698646939214283645586847162085367891307454013458508063714164068251078031413991051062580747673284928070916151364848929736485629147622111227243169566624641084210908440325671628613117987356050328237156654772717535462812214747607019991798312716319537235649497985352651590575097352391596462390584320453091546551599720891818289565905561019013627264802066448428867979128187106557268646837473614399519449771579170387279442059964365555218757405445977956651764280171054857134965382618997484325851851346296327838439093583415723039852731092746343652616591365178452449888406936111060198562209842390895408636182408791969606970202976037970901028605445798748703861527382244276985447915370366253385917356700156874240982516550295222745976198323112404420995600270913771612271578613050523064283449646345837712209593511636290541651146402974744175116589360727745368650232433308630173031441196030562050192949934682276127837729721445618470773052883049939949810586871717237296610134319694857852747586556472512242417408589498979727448696893867742932450522000038308335738624987831782930683833611318853144689841267276749730474311218294980934889315467305901502972867244910808249004265971468299988586238373615196745572640478091752978781804285053412716761544104474463542640635870637897153741518884943254484679673073840928529130589706440065095027700744796379260133515930503896370323337995367177523297824611262147686635230336531995573542847021773439714884510696842126041625026610249807033839550657955249040338094780921567553532169504197856925765245477688593407201075584239962628985231864939706629953985313478243368573816330022640602044800236273041761625130333591044647045566344686534693738005636721062122312661148802026760439873712760741237116072007655478072406475135719837676073377986638719795414704569196323086176335422499686099983192282249894609280284378166744141545116701758391907810199562586467773474949645234237074112106866790375413422497320782465955202527329904579328225992507220301797919045153700663303024796643998845229153459545583107856238995199024297357005500437915922315823422443477770607396779585184922928590010653715475665859937915183417598382660085528016483288656127062810914437927796610613697202884066100045396716116577669600837486642808957719631496774778574643253153390314540599958467280994020916244312784773854632704952705749067050065462170375720731741464717437436896401852009120289542860907315314355773348375808938863047302813506465310570729533389176069841982106041945179079808217911908694714562861227827221697466138035393550858010705543325737000948011105310372404310711030755620973285082140119719683292100938522021392129753086413174751818350481281991622367072626086201804755249477703651970335812545313623855330669358823662512194818795116472906087038947524553385153201119990924397089952729044091364031679510316765552641745481650878920936364878252720404804308375143125286188496124493896720500688652647711113261847306843661152571144313271902434424141167474391228746430741486298676510579117936)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [4630230441943571968,15745023091536398202709564798879574753651924488,252571250958863290673269543918372560395,2525669720921750189614031707660,1377625204962054981138424988636404317822485,8609116764865172951459555762766826943852715549,3981527350535790110,124972127893364705967815209285264568880633238724128,268414002115584923433704993,696962762638974782829834699979537490386468,5709649634588562268607797672161985380414725673,4630261228268690986,168167706273830821572112055185643937329,80757600544266084901756893431337685036722810920505,628619994813569410913279514215174440094128969337675324,305894244658814945802493502,2535592586410618537690994744895,3733767402735228284338795322945,2846404714655751746,2069121502376488532259658396730630276259397,189425375231147869802389764286326644299,2900654636356607565,23762162853617411595855,308313424697861878548536912,309522645521213707139391058,2535607095586705494855033200212,309521317409670403855228501,472846642585174,14273865431993353348070682093730044500532698716,3369037809536081501,295011108088938316237151839,309518217924320462598315617,208701534226686264848368706165713477221,3909592909584801382,85080409446555291025315261403993480808,24989127030200700483504968248893034,1245245808433158783942446447983615822915921946709106310,32470161148255189769864,3783433712218764044866279120521,37783490024808610930315,4594166460012502668,33208156686498232376975,4053593749522488976,2535607091159018465829089353364,4486128434318417558,3763492480381300687475947511448,30830530399284500837685474016796313,30830500685096632955806379701870235,295011108088938300935806625,25475914766627096899847910121709218,25477232093217512236695174521986728,137392037848919196018428872005521452389342106132139,85080734133506275479650433580506324657,9318321265368873911149021615724841558600435135439221464764,30992789678531565876357098164428477,2387020436816935488611519831743,4323721752278638272,1778759193629206527541072421452385124218783852519598672377441685646209803547647697,26505739316207061232390258116629593833602025557500014276323034215739891414,257530865419563517665386211,291385068013400438760283876,16770857370669050256147540917086097514274004709,3119722547176363657377157422824,10304702164991478401066422056656619,114741616453826454426903715431179524102080307306227,1388479008453439567994210603085241280012039,11374420037250576941008571932254627284203773741,8519565311665265277163749900503648771677003621,2535609509748473419229479870311,37635573774458804379497,20203587728492718965585551045697386,1393966072005891313583303992896390014181231,251480184870609704674926448,37635663831053085712241,20771713134087215055784415351218036,227318677565578017557153854616320647031,302259497341747723753037688,2476109802223597352983478247289,4558137662458437498,2900667843649478523,305893801954709855540518781,419654487344447876681896977885519591855377007291777568190409514894,11374757678450801153624793427163759505847394264,8631778233222851401907958941755921613209529745084804767710,1393966072005891313579614427823079652859874,3050424500902124420003460685795,301058541002001273374515172,51428270743479997838819843187676236007865879743506146632540144,35274444571820121530353,4558128829587922931,305890847719349529428533236,58490900147502390790198005455852806135,23041728506161468258095874416713720,275170723114776029114775087257636970494,4594096082679308287]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 440053468690884457160954931377242385887247042813872398247852966303720625731490838676378168927595379914796090009352847164431232850650029559801331397163479998384140159562171307579674313304564766902560824762573499127642560451422987322196479526566593860520222497528394458332361438816323863375927591328801968587300782402072033160707308901242896439819852661266917278230499748177332305198402492901304768796966217436465507412378223906188005852936190168633153478209134035625449095334033874132431070808043532541317631326986217567593868314635519620080042772321207183844898083174623055834136476046798210564714195249318544325908625834149387476826639588267185775519797442287339337505277505913508463138870120551953951119194269889043774881619756721081583367040966583297518676807655035660575558334055731536361968813567274051193430895238646826473609061489358155245143991134236554263470911224994232908920184880825018862187322006805952827081245189398819176461951768682402874563137848028966254289448080985709194508141381490317751574657349548921729803476894129908201347438621787326360405121556133111296084386820507448069303204101641673795164301558920896229520429024562016082340351665346919673109350589053245039838623199207487387855250757753702320384442368311326614130353167065797637254671573814938375011384033202724585563656872865001069935619736862721951643948307359862418007720472224843771788238148285159937283527266643887889366382106194300428457749015034614044842266081538976150330913347930921302040283213808302646204387219596792226331897416470298248146596263901986457247146599626636981896643116477110687180303049849507622968520824769898189921857490308891931827212577678384758772786499771029228016847165435182022772286524529507071662147642763337026046012600386439302954802398709515204208545016822875006288382218572750826842804747442247767825449903371103987286340725985048473345711480131611027938264507537418422545140860810081801003309874809000174175651565361745714548229334069153210771835189041748860834909555110989446168743656869342409024807737074515427034722766965403747212281751361145413197483239988473862504286666456371460015038405514921728631348393105117767879224136103259927269708335855273557802120540376911705389700699560049916814118157418270785251625782498234504932985479245772449490941435463594023213407042391371956526072465321948820243507459178266594370632020215632800486470676697989534445269261678877159686761579014508882064388525957924778338647527955719691646279890332062630466407113336522154137015062878652250503589930625564405536084722574308547117346439736445686983710864478280232439607342407521688164107773105088081820180074927372090391916124221148400064695352183269722109322996004214037790747508359664617776350358271162898536621109720965880774208581445106175138391456916365819173504364288532718950240060724002168520172103288176294430707904602002008984244372547370240645537792898948075961007881922195336287504009017812129097655408924779235648108098826575800147061941391227746462556245783201753917098843039669260927106344057320167894592159481813129379838)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2535602259293131206185730711723,3723869934872273547238477406382,93182014847413144921232807948535004989425098203512,50825521821383952371525417726041923077182471890181432609907097,102822355354,696982703330798934589699265315005591986588,2810459481594175903,305890850043303696322568608,11285451234535223470886094457855848111468356011,760353910812108837592752026713588376027383445079237054,1030864051900645427447666129896894278813913169945987605242119678761419924880421483052980937178,4697651889053827443476233147094693007552061897741403065985321091235226549170740320250387536091975751041688063]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3432395958022062010660276135910466934139839048950486919920414575799836453200493983242436655922702269398367890597416289127963685488583391596541171813043097496247078275546297628429578524669345787974764476117454578337449874140879647826429935722076208649859521545080898307596035851838968996979237064354593576954465695212890651545514974370839135605397719278074110998716322393999429675965987408022247538490650309945798581801029226511496401326444452594946384766202074949743389466865959196756112280735610294860666088276235343942945416049494940632629691714156540628773305134563973503427558651738406086689338639151775382043220803234495157373082708142927226665780882948374961244449919582196286032067949203661309737287784176775526433058872200752339562761566142074302203593843365334455925499578749034819204221743881643533393468284811659510642583218451905080982493111823234121965935333195594144810876872780128492063243733316354533706666855634989556452039909069946939774862867997005795791450726701195812456595140796265104269672556722367080019960324200317251122966220423660700499310875472549745147311004602738519159115582174184089079273631942272971747367539712364453807823026467090646127095065369367039752516005563110210895512075373318613464684136453248165019323157810207073394594389432195413071340088527518333475794983511958348854991142627669014535391885813704032876308501149988991847253195214526852154125944123914719520319055882860342799372691749824733097593106622135273475808229048930929182081199234540050584389408760345068889784604426799417219181608218430299856592567459477635833327255080452461787449524256082745035068249910540909679812706912679080730718425400053089453264038712203057701591498741233271391157451864826660259958634946482665208289029307645955008890288379355462738179233689964575470370341711062531869903635428666210948635375198074843324856749649994081466637326838667600565421954013792168735541444334677821526381670157191062053432696488980919033456237305087000084383564893382091988911886171258323931337830729964701678124101460750556641094398280862388645761953160525372612492442993783720726939585699778137848101771018736563641229271030675411721997725850067370412976186022356692346328118598319378640230119231500832426750471718780514409666203948036531679071127879870112713882556318214765895095480768529427186860755591592426118589186957602375586866674317938361404246906923729605874606013252899452212178905804836610473844889886867818722817122544857574475472157675142827713845394066368478622588136468456263917940616393248200453763979771748077164444226007953093031070072781610764384788439396295278426005809623244378380438788942858321773975066691705899685833439625193695167747465120421326669020639283648418831822480701067893988673094412784430994370260207545310214586272360021491364284382495854564861)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [2436534410725430145578361463381,30993433484724132335303425351328403,3486192702064917774345849053845,9367570668029499707731476739769147389317291459061530370717,50825227534338657466789805771520901909951319788217020906382086,105503630103,864220971410200,582745994699545,416360263961185537582527505687918847652805043196534522667313046378,18733644194633106411679046253890978254909219697,1393962083753946909462706743786355638412149,3729330174547207030,27941464329183337485802964492364472545049843672109670697894395089743422445,1922082974939651871901031634698668490761200,10299118392886800373084010324998935107471047885726455309298,15360982463511159645214139393990838209376916217923742850602395340350995117126682321919]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 29184697514529673920777507165363331144490227006675949356425346940216689618801577865839462544996640804657747677818236131934725858033578398643930931633088370465698370029714065601412174920564522405860707932441801267651072121285790054432528292283083675585341969278926512868984526235928002572780748092162031270578631358981116630286103893497998978705554162657990126190221521805496340590803304878154295953931590458790255858399545726169363129605432025270118732758024315284681640748166203220887047346980424964213458514591960639749429223520077502147239208623762494444362895618511093458303546682769746413055721458905624528711478502066496838075233619467048491381465008898600516031020390522321983842924072587232464756582598461614826022295533672130222010659947332005141682416123878809106790224738483923471303169225799746370020351963608105760391200156681722784309953577262854910449540351583057479412934266384364721065065115756870512407887921649279936602047679341688279073786897996885081028341492984810866919738764060060923238138382491871908853223715752338980223178959647161320222676462128991249898323527156716279011463974567689646609133091831964657249667049015298964079799143452072362940175428078986338215797350582250731071248438665893402816863330841106569158705603532805075050963089569728645407689142339389286887817038666328512337880289746078318511671070358232865092620332666765113264828393670329747674045797205904559763720169273257622406648858283223160133248799698093520490229896986554484776767661602198181054227112811014242803219074121130691333690820542768891577881135517418651714603637893418874749926584184313630035550736800414494312363529723115803461010581778207212049427308073150300304057097503608677239815160249860362878139661355734575087180393496316683665028421076888832252395342336010397189039346689080491761887506076793556644759093384599929404757959598431009127357121060395884010403992600205403482054605631057663230472965687641440622400446284823447934940807538995616425735293793632698460245528896243403617283066693987262368963786722000764329649500028212794411385313859565778000042174310249610770824253167683169587442485131385334642489043134267723405870187254254312680191503286952685955558506823100093909598318188949527862591490344126292188937415057255580523056780478307196529623094289940755886010967303579704860516591767770607943431830265856928163199391672486350754234310939703467604899841121353387525414556101104624343036054652459353542341874296149150199549093369146105205337247645583329420619953545219553018310418322510513792315204106245355383187305443476442351391434490206173430735847375513103622688031618560139483487974024193214499305432604364990794847778038935909727530511050933178927565729292097373618807733633196057991523306506433633155595618340651546786570157309720)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [472846642586740,11419337388782537595039123911759029378998903927,4269801720039974020,1916598574063458259509621684160089956557962,4558164054496519307,20771653705711036570010122649642127,170161387157184811581522937942889997456,4486062439458415764,302259497341730127272027294,850147472785503137542518769440851415044671402792330406,2505891698054215312507643634973,305894982114204948635264286,186110175490105579411574844420644283854,3050424506805154581182138688975,12489468230074614684549103394635011351605028304,3152895787706754514,13738620298054461313885115237059477290586088919,302259497341747719458072024,50825227534324405551057245797575309920790648016098010025338331,58441194949686898075100,696982702843813091484814840602585442428392,163513948826715592325604758328233829869,23041728512206245416510369722672624,2535609513438380744113234322930,35274372424054317786611,35274372443847674570228,28558900526089675608296530587428341,233954513109726622583165178580992697846,30992789678531565876357098969736695,85080409446566175637804836508893455864,4594223630059447802,28272963881132700189385196381203652931740558410242826012409975208629675515,27747218134252147844605,265991427100954327112656383]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6655738723266463157857584839013360352036440339577696222652660804085762780796762903002635930022783754691884561748816780636457605761655197176867119275586747753943134190809804024242771084880835355211578216636570815348838277705782148642492709640097743692618225498525584444791148529063349382838966172397360310299441061519245761146050038540742608759467179003419475756094507829150444655799057537950101419369021452192808245276579330709949634498537722820365003910538839556740759376550391562147321623247798340404847102965966385302972450582120287484163414518034072372122966681525474342973559268505584162905514312626955285823877967220447365064960910870304688270785867188410391756181488564978222989320495758286559833798732939091754407881023452199600430969930356489673133083466595688194015912028092373864131679565147599058342944902252726495626696510095753975120992714845810083013168742174183859963140016004323964747822142901992614655117021959471762182364192774904542286860665348860046377517408876748734353366114562559016510509105710585377987703105585382636858639285277224603786817197258124654368250925865644465080991544782496941159907594669666671009853631930856063231050131833768710782627797075676122807239898734694818192798273027395554398809789770765553628950897805564617318509402075690303325008876791097457265067250127323371331439978616939533844579550207265790965044961636422541452024294047349284717769040354749992951803753570817887710765223680351222888108803250398408919175256752416818790201081399126565866262396197758625487274914543784122392775475772431246713405363208249984733873003794421643999753858085113706060178518023085828759211733669439187902836390150487052202346495459210521651803161490604869597759657223654901940235553803886072302718607934378284019065260862305549980175580171706137241713127185551464907732488828501098033929912207078369828590001190528946532468660751050007947856529549100982746506127161111770519395458237964488201337078274846564914762205389489203880942764155856028058050009789010887652863955633304855969028269705914165651845658128717779358548927160204423351468988519311307273521552627898644999308846283320411117622318868438872875013533863733106104883989601918362833466885585869274228947014255103907810707209680781936099921193878880087405057003250991428422502380620422765459371738845521738841445477945263037808990187637255087050120497776376011871865706824415599338422061358344517780017492366181139318313598592971512931821956328034421902468255106956136289698158073769904833679305756600335084740929415976632777267823090407049780594174091001319199423401634204432964600359993412564806871643769521001705540174180528642005622956529138721065535032247905573884279377574606662210863121015876274918571751782702424632940790738939998377213991310170535595182602748446441341314161048645464705091438384975005997670140070515395900900689174424277934036133340128285605923978992174189725284339636)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [19797890041791246993900453969012226,370281314757508089167990002193598685796978967927547691617114203725,4053716909859022414,2079954478262363281442927650383,3723877190198438995841274095184,261155133526670056931206746,3733781919438559667073520117339,403193816899512793456151861213061015250324952711582846792648697538,2535609513438380717723344643779,25475964356764217491943253638817478,3477168185889269447,10928524927959729179779433969681839233437181657,3302963748040808899790941958037566052746049215390313349388685638444899,3302963748040808804000835064353388762042989322042065622619119084447610,137392082434019540949071901059477455298719304460166,137757457843395472187144066678925675930895885182867,221658144964200913517383373944976592740347393875205948002592232794724569098183,3773392363734387113647961417672,696981374102783347463882910898697907349451,684605427721078588735721130989826763632019374611551230152875485140,3033311608148084034100919988532221756045068319936904371882688848209893,83569998501108226164028458367507685483035911103603076967999464,8177742144015651787146441803290546019226905020497014723107441437958609175668286683393656304871423]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 17500478417579301825458948061624030048397523770879340400543830163406554009441779573464878645988858417226866186304317383025306417299844303017035937610383228469454012082549307921362704180025179919473987898754832408989862485915361401107266403817047398019967902464717329917760623033299386166895543867765606992512646275711234318721898122223733389338458822394112477486833649142259222240019084668229547363035342345543961906733510222347576310646484552111475486853319268889392486625504833355886585567769714452794107089792414289897638767492558745045996608658571178262770425441860768656968162368036183087060887812298157746780736943223872162815177778327949143331949213581051997501692316396942309716907646718810467256137107331648984041020842954298309587474708982115140754238925515040884913973273453849271189108292823490493865320362193433696557455729479151193993584614043944770157589101096250635486851696740851389141220595120864674797777432182590452070888776110421367567221844930493964333222182198133235846234363672915163814301382708568410518263738013293984721045658579129050065200874755927134696522714266115981195352124546316618337754330067991492841797493559535371785469644177567589528757676540000964036431379051472123299399308789168302270524424784481083617914964950445841718950562067043614059626039849067129790357603886155011167384097473923634542879819147246972719230932932645292120142793641859633522065689328583876568437432402981491321262648019580874295899059977439218554693361969039753036906100085818987452680563652070165795575449167610120222737850846922346243968219090234023765165391886787127254028455958608939059366223968462947257493984485796543814563188762053827041603420429711231103851623337800570512433437545985129351479098026747302459534295886145964913056935936661354657770164562102720349198093914843549160705926552182995016774178579136195355220919480705053121688833749296308220168373681871280676946150320857709218967662377253862011918227004099747681346143661637468544717167582194895199202292800115859750745533132682864705278708804183072395698628998641274804384273883885308351015200587212651966223788779055959232935945115154932687559688363119840588879209812595707338072934299002727291586378390696968045685934009212975979753486086004273223416513587571200654153016299013544292988474903119379933128866401851365191332420935801468446402508166335686564613344557977039548917952073671782416572084973034538283451887377303559938987786249212001942766582031167323932953519059452112825769290462697245931531801952349113907760405557922520341111675396585929334774014614220712516164774934123698847984976208571513107417386902534951602058395772405868882298462506550575751719977726073744422781939378644203145044257970149738278913228215845340819773756979852956948139683343419393843696519761722)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [2179007819424666690570567657622,18256347675286510475810356862953623,8519897429249222106781463963476212767871903916,6008056057982337230298780181355877676316016238142257801483,49217995250943856924823775172107540647767967432026644868934049,45941326647986636470200747431572282879689449240794527339940732193280010675,2654235329822062360219279829428,99037871497972597988030377418301286856,253230022780947147556602818975894251985,811318243473650799548487119374744941144533,85080409278156758284847949072724273623,696982703249649497592664533680992438626780,1388512247267268692208607853587410241464801,2864621454982064610,237277583079410889398664550437978122729,696981374102832885625458337764288428255722,2535609509748563508813944891883,126951659389628234818737558537022482924,105019397459156566454308576113694747117,142240215299652394773914240257989683694,1388501613280131897312077593726989168683504,1548267210575205380646070860489642497867233696034518561500234689037190927133613329182909147647]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 12514163396281056959266288373759619118290414012207486310916524666804700721406637738793619652676181745010318724687975237649789084435483768887130654941791697498985943692629886029121595435895731216464005977992046953817009015879479332896351122478255716874014568979991923912254559134344232390851532227420487152142807795664494068149268649372389484007443125968264890530845113597001653474473759381708075486772896912823203213371215799309481701772072275118268340403984614530788926231742915736175340230384603781723352514558822787618300839155286351005615829687017527875318469285144075627977177555807529256600252970156528888263399868190267726469175022393196962648275524331388992035595312913610680896303617549954139947732908739580235302288412398821504539090330147294284789048127866284707695747181299906847037806308333544854276577895675470819097394333206752543200760175590597865764244617344189758529367531052733449815574062873243991237654385947025195380732040933879371832888171040015663597552144535106540536692702978056801186858746158011406447433110234383397750187301380101235045640782218676207956727015553676947598971680881159099020729250028526531911505724901234654461597486804575053982873851035692149691736487883596041830066782212783757870217237006582073215954583503992188315900271474186057562267970467535202110672582384261673512596083760241942650836183148307814361725525488045441324970911000020870920350877190743195993943222684990499847586083518458845414407700872581466324381074187840178990515673408854966866621096011089535078164110762237438991857629301523917662924941613455435869768653008059363058694010971076860900034661930570276353202016516903162831318516742832369542545153212194737177229402309674298927746428091452316741683018590653879440563833539942508744996911661883439819494747569584908891908281096819317123940876802985650203395459077791208796979806533905557261222294180201807048892331266914654955396769454512499964828146638739357802692453447760753394247698579229731992690421889300478498979057088620288950787640844503789784096714253366282174856276441048734086186999639144043665913362361707763794965911432779522620904922302147985426417454447578652658941952050378526284123249605604246389023565245429640426017490573199482134660376491947543168740412015812872628208670518776001731462373760130879793279815325368723291321821118573406767068483565160782664061489433879940130906896077782874455049759272572152830820038671054110521362124731107713676337950082123999377669138915346401094043898996769407378506285480819084903657622490374908364035986703244460291657654830614108523635435530887889366913705560505044199704966534243217864645050416431046838136579528373267556521548107508039026109948564192537393692346200500526757826504795772382773571647387102146216100171376724843085396900140815152598804)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [733405280514921118239437394129662362798979607534414581,30830530399284500837738250574932726,2535609513438380735317409573638,77102688326059419759988004473973385994,3837508939080608588,265995560126508718927522638,763347065942240736580946691874867815291338668928052108,20690563683795981453724519863495570,51227354433116865625502742087990630906903086938246447718902753,1225144804480041928744989557814811765418984,80425352617808407616936885752469171177,20690563658404997016498425532460012,93547479530522019908052590535321751124778112658415,231612341010571975300609336453048166898482946490758218521121227328711968599039]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 571475135411952276254034659792460761214452948468171890179474974341789307428042665475759346396154009442737336727945451317010566096303642497035700469488196757850498762635798713075814403972303742488272910963996923919472558120489356778592247694224935167838654673914549660556450429438066916635891750526769496658564000398958483946639927078689202932811333440848778593667930729472942847546714840284133502701919069435026703241502091846693483779758898164998044429270157682492483609234402396693911515254916902587497724174741101937127500495399628451257761511240528237558508140428745856444893706751830721647632149536427745191023495668702741101048880007766696950581636800705317709846295077736174843631353013871518866073855083724321549215648152057706861071476942628264925075825022024508923202164391269664632805410205377775025507007892670676850808378139030155922013105369081389045722441491088170220459563419718584494532849407561438666612716683581385216265639880092162285033950649382391625783745400761055092056173599139696105456526341022639708508202967168794013052125153040484772676243056972958280362189548089326596648023122937103074624844201238526793859453077863376230262494645009710186348652675029933891295014648412987639404435099892257183971885485221286301329399010577189073567914404777448206968369460835668907096079021451451964426286885519046952083901401304265644566506530637433000192073119177791340742869091488876786658646716068197371963774328030766219776529658796810675014664850577094986900054167492956163841176153305992131567630101250090877899314906905508137352206913024871176450239907510452488574137707973537565704922616114650035896003676130855809023176318431721489680425158531512577145581519941338236154494834669872602497275281626593710681477204461652320110878102810467859472727779535894609244811014767824543822433849553131582315046062157383370899746156086069873725347607046989095134367927174429738828103897103871287279523471263976815491146927160623363957540372292207792100513976550305769632521630929914847686519895006255844733276195896970698213501975351550534575794360977086287705661612628715263984174903790367703858475984447592224771654228741100663245866073758203504525225543135050500984054281163426978386922042479905101118710339068743197727504526225935191422583393146704229368512038305840436198709850999133736616397936199377905015626525428137971424060065895158900493819583068901943010434215889340560220864235055697157200850651450056033401442066120106346374428219907245806036724163996202259986722622839414715746490591518060292734813051554125733053809167838740842496269851520202206946258122927638717642621272369538713747766936632845741368137865724737323657987299872754404302194289377943483575876900091515113890702205833741791237489503920190695122107553310299993605745265488711808209328933670754301)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [308313424697795897379826729,3525801946881099906468214352940,19473341764272217500552294321597487,2535609513881156660471224085555,2416730996873926539914798476348,309520579431803472500272190,6253339157256301297204898341078539569417884531084451294296,3260969004756773977,37635663806857926159451,37635807867068273142876,20771713134083672740419935598292065,36011359356102146698346,2594172349196971116,2416720112409317190752677801075,31879757181105272925301,25475914770253874358691797645831287,2228553225847193157073919126649,15543241085455704875137665380168800767815390399201484295252608676904286976793987427541,31879234688781707259094,152007589652457156501589629229416287683902421380321,252570844993723508733944871143557967076,1388501613280131897320932553352704697347307,20771713135295107641551540827729141,1529994602086104729265390968916284338384124,49017127980445708872144514682339037412029174224453518217522446,1128513115656149547521669260328633063972963357056576907,15543241085455704875175517808666247558929761311963315371319018248049823077754053504398,275160580959274943604685319674408873400,9220259514800386234852826586647717169307372449384946740674,1043089250969569978951571639380425853083340634044125395531953582445432313835091204225303490010,1897368296564417099014221257174054883213875812586719555464943017087612829213044209,370276493747048253111828327059943967246526327352115359208331357682,625335123670501826265780322315960680135414945805384787111917170170,23071090463476765850452857871962591924397012790422299976004153694710562865542313979391]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 174187122383427464093924127562569141002570767162176535380482900025705162276609191471915180455536673380360403050548694939248017986724390357813985303441108600370343293358229334786595113255980662638589369822015214366779974720642132387007170080859088013995875021250896787873335936046181346434992298457064622573909815065158476133181833081880591975319948900709509204551201380610868868578483708702823876639581617323910207408807887903794018601902822857447712146694341009418663772541215967380515685936113635662749826233092759289532177867728243992860660564065613230523388135938082761581308486193683672352741415878579639035055526604111187683621133690047470970873104220753849440267320454391624895085710411431908582246438292688827748176355899890775525924856871967819694534658579595186601439901248415076520390122634228809588389462569776161171494687132875125085032759673973162745490293527322334897641881959911697753009121637917612582463475398118046407027011912517990432640837232133461722835338651170862522659467819330227002499054023217230617291253831685821720001421708358312742238696419365826745902677048707018573090284474420705441283782303007422220206805519928736418500766805996942827340241226122076047229063418949322548889457232551553485890050078203242836383106898966104499820002521375794856861698667721528750498831869091004578007178240489989038609274278073019159333484670648070535649947467010275539845103001177155644934688708854294956031324723758023796177775973333250569283844448414027704702519879771936871680972242092573012099469777717241104282324034942576426309564504282258892397778573373402956962996749339813220693728066406693712176746736772515321299229338050584348790178448998401462327596748231362628325597321556285036367901002174655214098067768479327811013246712885028528438950411952729563038952573208611670806201917551154624147308582252147147610038878352825600833152265425460905531845131054232543661937390054793441101092982042278191897930098919676214682624762954884097457801158980047468918596339824095673871823301518023967340829425424519705395203176474294509969339308867115958881850036562756891061698048129460236991980381947526636428777686214410939368544706006550832111644391488318446926587064568062752883821493345470700402679793929246067046197647283573184525640862015146680509032058168095717825508908845871775431487832508532359804604376799037849930906787289142616682973825519498409329852122998842364476987002634442091067983793221667497311076886808020021159731837214893967453412115178427031874998238706361417598725213477003371248692442730982440208517720834522829348440279493326732640878669345788296859613764853806698614715513253251494582386189067585060951967772576977917950679615059602531883104165405905420196818345667888347566320170776089388452603141275521586380217575944463839035258206258919605537592390954684168556440948481093690901415633944678581539374842707222032698861102456254799961120619119316)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3451292826074526781696164640812929373940347509754461158718791603367533,20771713103860527412232169717476983,2525686645587860659281306332796,2525686645587860679074663116413,1393966071437825365387176421834016080834184,308311358410295443220344464,170161873994446093104884662605880503957,696981374102783336584288458179772557340312,35569538438201992588954,37635880019229707382428,3333000207026237086,20771713126829232270789476226215587,3763492480381300689676313407140,20771713134087657903736380098129578,309522645683371894986714796,11419370059213399892184681947863272733923815097,295011108016880720856887018,295010370147117771401080604,2535609512847940792173610348319,28272990831202523395654979276037880100416408596223713095941327757169307527,250569863037253999955964889059222499208,51428270737492955533918449945786929273473059827031079190671257,28272990831202523395654979278357250165843007390584455900904745458702135276,3773381483992360453135567302650,21156363467192057677858688673701519029883432972483726043913457911831548586186012042516445454002206092341386125948800406728703]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 5791594378251588885065484623921989087416358895567129917540538422784077135120239097429667816752187812655709676803081596942017285379891827535837645118633967151558719308372064366303999071797591315389319180559024545821130194107193239414258908095239339741974460938403212751446824455551753120202733899544261364150116910413363723021384036356969815493814077906587792841143933552818862130028460899793646538163865160330147236720674317059725282553489604730582698480943846581788648383159957076670844224734833826375798000989892710063231750813533764067069735474255910906075111134840228360389101321305287014342671302568497904310537378175482433474202876324237379319444741819322003958104766402651118104334115727782760934536388370993452127072162867090760609206479239339236056196020041255003019948230338155652950560222214418162290394135228807224723970414301936921242628338925935887240817474300985017352786658347295986756573070284277234370912227577015314718152757776440211650217872682174728835860867431061577143830893988991389731040064955833754148905237278888615076528095234028445254828471682039282098504092523978352803942853543705281844313263899708766046561597490486126174608590995968782480022037909553877441743683335398756406156445473399920291378401678393966430093743457727808258270718851063369996734855335863712704796675060696444637127280393678102736725825102342728627330364633250087976284118733854978790964384194061161368582171576434458410844948221570314458934176107980827672613296838327905087345334536459787893058153661026690604035754171602697852674750013976705245061167113024427272348807526288287909210292069477936352227475868817348841865831088386154660578835221537812528850651469120058783013954945670525482544030663319055227192129086533730284379341014534677134044809685329220487474232509324454566821206274041228742950035348890511315066009785463368322502848959606592033202003850363375413552476071134092165144001128230624719627822368811643386919526889067946325399560595017852700341718077851655399797243295526803364944648266595538521015959748067363906062327437796552903447264445163281173923383560281939951685289745052700243288866699138203006368928166207125158274878561034790291854559722408368786511951733032977773009186889042135872040905189815816317476651548987439821085482875195382953727499852802446306341162033634050856176865271554545674560637032273731468962750020154623533684643176384041055419982457876983404367888735638145753427075811942963266756449563941816297082701574335300581115223280657679305427334610324969559164527870269772053132713779899985363328421686811745133138742935107907642975383087662832893209154531661244699524789809576877862644841100983476333273101110995264037762213140834568321165371230836064347678279206827012695363131302287558013668466342587143705110913453506422856031592845700049004582916019419994523794131289142690715389)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [1361274370817997264504687130654354963312696,3405132584229155031,295009779797257605867548992,3333061792829813057,37635699906023689302466,51428270671633305778416930850750309688409291482515081301242308,24849252798051391402430733434810026813593581339587162365436769449030365644,45200527525687337294954368832379292375098654564079633139413457,2525669720331399946787579736533,5517630546505467858767226597482751539313770738866442383831,2179001774795802811204803113434,3621195402294604251,1904778988950470045171492606941227024922499197417412201422157605891744004093424127]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 1040053311043557013725494968945681113895795818489143682726619804088867176307831866289077833483300355865903888336741609205484909490343486988526437471069164853537408427583679720662104287210474050431556808213557892419022708045219968031475322429528774349950100569082394197999977634363013203360102300508647474874042401097811356571296833107502524992118354336173237202787053402088440790068364787643212607733878703510275061493085861297152850611792165843264244031079869207640650546492462478105989673541975443386779021785364282785216376188111883048033264631371888446889882848671362529316238023636833957945007619586870932519664722488206676380139896789637370863197571333098708899467706782722295522616500730181538539394383911841902083194571614069726077386199511386855532971677243543708669806553253918981482347292547505685664238741163039276055000732018637034452833046953813857906103384900043571928137380560392799342661670618407240321302239932015119398981838747267661326554746141512648966939777987501758629534678534234881453429060292324744226048850448726362052570586268873368038636638428666573778316058182950921924443749174149573321808153493639049675706326678947684386159723847364944101118475643725043644699828424093924321009622392659745290079616195424330840077056175293071644615563041061072993932132503815257645004556053386270078790365062332996909318157071714764188891916579814899351385929879986557863335443662114256696895875350026327478241122214881676652740520549244441113872457773286226567970236313141512154495953243397117048117709915262027793642866487755768840753901531210818546849336436116657012273180796356342990545454950100107269932573507188003528774621056041033505711820590011439220411770810182932996946370171472848948937765691275231405409321035082636175443559171839510057971321775654475929667617137125876149381172279952930212276519205506058548412258017493036593391572330170931935565237858318705546314558758263072418688727537910413239954519463941199512706269154392991170083556496851494286296945647650445507957690870477856480329295897681104475723902101600625085420577394705993971829744635027525459234415382798342088442510576418458122201144067233707263440033617792534810412255294559824540727629551171324869503577932825537453444867684338196986777627570252486338962707211366856176991800954945822103080321366677252178098959249202913479139691375083336198892292456055949558523874815988547658651677581312358273660054373172246756152677420394570310662137284568031600842523811352483646854166765212631577060798965644468543294437423834608075013189250308878904792660360240511405351375364774391566446893729033902936687582864084820373789287592557730719593166387663635727400224225179077495489639224382141217887996034163133986902814313450296507459224555530334640884104635649267347480918324737479726542945941450135549)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [327668424520205,14273865442630990773737380889439085324204421651,261151591571659518334743060,20690543876752105810274801710052008,3050424501049752422387882275498,299847991454552811915326123,265987294813891301225673388,3405101791461585656,332092512809721,419648862644433228820462011462217198173214804124712741610778440447,51226667803275539601053727700228899527671140992236834827711246,6253255345616961074143895833106407698795681465710571598680,28162158452605454467314508128540584486492510514333730475094174016897201018,25477232093217512236695173716685695,28162158444377326945432685461857742551266104908192917626692664484352668609,51226667791301818002982781905128310739970478035460136202843101,28162374138762015129743868285522398581678923065351721148967238407339553770,33208084960996975358956,28272990841079367830573248570768239481969470662862685920073448291845157880,93181925682557274097505288692671755830169048855551]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 26070490280082605757301123572018787843887174741477522692361616299539874303823400920231412260661629930068783791211983050495077347016075664418864823171457350857028476584144582653624679244788230427619116518762539170964214389408969984806361988806751748296311618456295936212064660525414216927548424864048356974951372139456297685962366881187027281925293830673259108684304471957070286068878810697175359893979426698859670583948310618071506127870993935607704409488691930292656450972962606125105083003000527264124813304623958756517140924090014612196098268472190000658197414930219257340658560323664417282281028603739849951450143747542633429929627032714405466651707067158423758524414965457152067183528452324534521807503607591719937870498025135330298731410503243155699868312654505290219742028931993419999704818397324505004860058495932490918924584694220434387665591340859123647798412525417964272412886083603284237640198443048360170723980766342644420599069103445938771497589589080914783958192757173319192172039401527212764731896393685384294997424479734366825585874899674209916481643748097066241987062167271191608619677216748847770948783847971595001167316876901806411560848562111746650759374894508303496773089715132889445513605582861658856924756916508736265869416906286776013035421646715972549800298217838192516867836947354612670537192423987240691423188038663898532227308336716771188431798067551912067358820674771864256888313557800438755532334697419078333538086150821949090259972028829521970037814971267644311252509385235423224279404091709124103211966309675890174881516357439386006222084332918626220781889807198036197914944885715750117449615239654363151586126856140499115080350602938278572026337833247902383949333754833660853086843565456427498678228772088631405742545050921157006636825123421523179071653815804390690544672574628261613224618909093994199494800587821427959784860510767167100380433204658647542608143776426803566190995215451034967368433157972434574655742076056058910854506981369510407659635074390396119502317929759815963669981945725339552016984790183085539049731532683699726919389845448672471437804558871868518914849135618657847641854333278238653663185435410188946722856734226617428032315049658997136162904769275507302091083103477687999813679255298084459810970138848760726290999977726397538897248871701878399503735308230950055472401942794744542319319541656946841937650068236637377743812350005601197359504746872556718783447000484215248106189338774524597011482210181657893763046555268848139319875939768822217584967301763938627259721424810203909997734026330088920878003490601360857368689066013033059830100273640886985791643600861418612251940388435760770325392351218124066475940736542019866919971889342837855556080039987921606736325562277726118472372509170150530098080840096274051509844496388104249731118605396571773153916703813822907420669)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [35569466310229545759756,696981371668339547112164735785372838671507,28272990831202523395717840289228651271277635748787338159484426550908466687]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 11081635814885655164529712197399109197484547939134926152632781433861310939761019876705988590908376241492197704095737796432789169050410976120938666609520379679523885865262259631847063398083982280516605634133262967132038019689394467735952900544180058047815180156974652802363339955732736687424390410201688698568153170744674153350668735404586639202624504144411516281353200713588883894581172346471090264395557006072989666282781568317367071844046725540704940089693930416243681381476442439444318159455531753148330050137639855650994658065720765455075225880837471861320110377524669171124827595928508399180099335414963554229852271959534125970828395030323112257232059280753797966564254094501463733255425898247156877642839630605234802258740018131671428502034987122265468747663135738381637792501626004567197779299037026805138855147591105682967956959270980902951289265241445881076301336980313143875798370514179873689302332557678346116034416473642917406992384075426371602069641267077925740096141476197766923217674450177226640582543932367144072604049695308580578247051935573294572824883893167608751818243518545159410983943529674086075232195545816075361264153695304690498529909436856885092492096609394963116329032172722176742155846706322620812779870086806422799681282113210962515193940924836129851433925424362499008253855423133436966600498720050573722284397290743079425828070307410393940701228020621867079335134668228318847676006480915384873182122490991790485152364804207312397881904286761074841909078158759022054084585044847003961301757103605586044238838038983015361556604154832805163364063854383983472433836308674247715312611127680280534703880873780147128365702597715644610124349506040367190077356763224712201247293485116427620877341368330937880291390555013799937198929553419914291795452455458736182931149336248500384292474790393768906859128790961586823725340087326889208334096887080553771087742964516445623917524490342737827328878466409267497394851776928061386679978575074289182386780496097785616594658601080458841550878762689384464796077827306216232122649655988747338357119630033439508577440002173709738437865843806700217604994329437285481872339687467881310369533718082939932371552654307126942513811525174254091120927284746272032794122501184318260979669229451342090409774233296382962810005289292116742150059098521293268893466858304768449817449844525451625443060908924265474316073147889131433012894295828424220333507740530861378921891376623963344333898670985647392410000699152344674966396344328582612313934419983591352479959127532653889141183749470016776483458630817185944036520774235358201646333848429304468551837578100252778571742467655702105550286905763600344141937764907848490060542179025189687805705226248112404268517605972823393)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [51226667791301818895105154625767174516362818566883359637026306,169492229374514297495761654409570432521,51226667791301822284818424802421892029791996009434308546049567,30506893262560675186564740404753952,30506893262560675186564740404753954,9679220397536311948571869501999535076532467235,464029343233572,464016995137061,36011575443127452579368,295006827147071980487456298,3909313615108519469,3909335605877945904,3909313611885721139,295010368921859365391840822,3909388382436472377,3909388382434506300,3909388385120892479,3909335605878339138,4017487970317317700,4017421996933461575,2720464469087761994,543190959208012,3909313615106946638,3909335605876373073,3549128999011890771,3693384937729832532,327677014586966,5932548174947507832548384980312825410292889177,538792912631387,464029343168092,309521022117658833593448029,538793987552862,4197618765567112801,3332927621004277346,3333035391398327908,3909388381899208293,3909388382436079207,3909388378676409961,32469800785501563270762,295010370038993982719669867,295010370147111172987041388,261158675986180504375539309,309521317409705596817258094,253900693057180352771143279,3404994012745971314,3404994012746495605,551988125054583,309521021829217316309448314,309521021829358071515526779,393660598138492,2792522055609628286,2792522055609693825,3404848873453008515,3404862071351162502,3404848875600492169,3404994012746757771,26861179837989486638735,26861179837989486835346,340889142703763,393665700837012,464034445014677,3296967015183103639,2720464469087958681,2720363298985621148,297428516934245598341314205,3188794843964257951,3404994014356584098,4629973125887440549,3404994014357370536,4629964329794418347,4629973128034924205,227298716170479831587108529,2900529283439933108,2900529283439539895,2900529283439998650,4630107279459366587,2900458905568949950,2900458905568556736,1584749446703605406305039693508,2900458905031947975,3332927624225502921,3332804475701966538,3404862067592541900,3188689285478364878,3404862069740025553,3333066162691520211,2416674169685748197033971168982,3333066177724298968,3333066162690602714,3332927624226420445,401540879395264000328763874836383082027042196084126230433132787427,3441027209422124772,4629977526081435367,3404862071350638314,3404994014357567213,3404862071351424752,2900384138241259251,2900458905568818933,2900529274312996600,4017487970315482875,2792522048093435646,4017551756753843967,2720464454055376642,3296967015181268740,2792359320372524807,1862040760768021310176846821131,3441027207811512076,3440890868369667855,4629977527156750098,4629977527157012244,4629977526083008279,4629977527155177242,4629977523933951772,4629977523935000350,4017487967631128352,543192569820961,543192570935074,551988661925668,543220756854565,3441027209423042344,261155133346521670568654633,295005647204097173703243562,27747218096864454391595,295005056800169633320154924,261158970233119449663813422,37783111678449780799279,309521317409705588227323696,229723652944902799149250353,309517479982482315373721394,309521907705524752689805107,309521907705524744099870516,309517775202462693835421493,309517775202445088764475190,309517775130387494726547255,37783219778036588033848,309521317301597208548685625,309521907741557939702282042,20771663611648759644268030440978236,309521907741557948292216637,309513052187373504032683838,309513052259448690256656191,309513052259448694551623488,309513052259431098070611777,309512757039468324679857986,3404994008987875141,4269898481625085766,3981597727599245127,4630186451814725448,3404994011135358794,3404994011135883084,4630116075552388941,27893711073366799955790,3405128185109559119,3405128180814591824,3404835679313475411,3404848875601016661,265991427100947726281357142,212794558642941571084334935,265991427100947728428840792,251482546378114711788468057,268409573888082164520531802,268409573888073368427509595,27303343170230489757533,552017923553118,552013628585823,552017923618656,552017921390433,285334240503034159461447522,4269929250501965667,4269929247278511973,4269929250499737447,4305958048057800553,4233759698275678058,295012584026615990945003371,4269863279804299117,4269685155697145711,4269863279802070897,4269863276580845427,4269788524017235828,4269924866682533749,4630226047117834102,286549955228785302863787897,4269775323435251578,286549955228758911361660797,4269801711714318206,2540322667446679423,2540322671741646721,3188794843963340675,2179001769039697793960267757446,2468265085219911560,3765255598414247819,3765220414042158989,2900529273775863695,2900529274312734610,3765255604856698773,2139341748600321390945778546585,2900384138240997276,2900458905031686047,24794892297939217594273,24795396701117885364131,24795396701117885101989,223678138114639618760292264,223678138114762767283828651,223678138114762767284746158,281713661005989285024937905,280502669871779273676961714,309520136601859309996357555,251482546053851139497539508,251482546378114710714726325,20284846138062690803795623184709558,280502669871783671723472823,2540322671742039992,3693261768534931386,30107626648762680129468,30107626648766975489982,3981522957050460095,3981536151189993408,2540126954376935363,30107626648766975096773,223678138114762764062603208,26861179736819384498123,27303361114260523235279,280502669871783687829600208,280502669691635288582141905,280501489100014571170838482,268413411711666180753930195,297427631382417280946878420,3981663682461054934,3981663682459219928,3981663689977247706,3981663679237994460,3981663689975412702,3945494157615642592,3945494157615577058,481642735613923,3945494157616560101,3945494137751418855,4017692487531313129,4017692479480084459,4017692479478249453,4017692487533148143,4017692476793894897,268409573888082166668015602,302259497161586142177212403,285334240503047360043431924,227304030166014491901704181,4215875087505733622,4143764709393020919,288967807336567047101921273,214005550966207418919860220,33945342142012089972734,307095495822163412499019775]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 215239215552728031281761683421708919519405595205790511588551874521307476595481717810516026063117350507068995010193853105169610679906998617628110529299145178454116099847644676575076207375252848284270163851652058807950716920891839751599948290470397872150560160540897256963209293487322152934941345431736026378688491275471949792420645682560469041371516800723458282037037318528353219622773924338040310956745683773611069357938062977179081901101593009578971793988656055854366541023855398098759059997621240049113508936086324218990111853613388807762093580255813240030099522314688472524465428737915379890451974712482739979663939423847385408315608774591234292718865733745439908440500017488093389563140450251187240822263161464298347121579940739716477596885421299466301770239331629652497189344308939943348079912732085359613040987237866077758928705159705174365686949249337596019403478724947266650704425720249965613804241277318244371149000997143875866386329510578924391676041111486810171780686552404849824615725848916093608770283238767968506508089215117176375838115360948110268048007452228800000311607305288434077376984603229146192776004583647040912727609640624788739287220347167579927159193007623977544173631074675298080790621190809786299598380118089330385696095222486295864369512266460666360759227640858927785397012000741517264220646993895624094039527628271738850745777864284016030289224722385542641558318925394756008791121183458675071683018898184870786378151239013834578593523913764868400614398467774765754737405678407164807119997505777690671385759257622801022427150816357340874769451348211515113359684078764328590483321550936195254057438212603876606917489916545011591883324463369319984262928871414326579436543806389814746915072306376545817189972173887862801830301018708594836019733709300648339342026225811567624118708993219636480501835647478353417753577498463810652471060641436897875985132499464608822971218227324477850486617475046403932117117604287001314638865950337857050328115971364762128448161791393955444195922218650103660746986110143609434164792529865646949891682774319647090840033643514325409052409792779275798838189896449270139607024050979740168605552769313479199143583222845127849511935786465680998084383634619452572727128821591046708601444502708707849155869938801835449255173158849707582176255616019235404364129086679472080875561215344047574484945567441918373831437535679949678497498422822529990959262038004560144798088656692166719117547032711573154903078578363817570705155174084415297629192342468116257180989515471975127045159912094172006208694292603471833489465762198675727155009037960472754789852920769396453062946637753309592109127400418223141982774028102166393780660440029315250180884647856896752911837155484902935943654295348676942950717129243010884288007317146511081072945175340325900810589000647964919581901874775083758912441085059257093625347726230045767362305620430695774410560713523870380785982441808470972552506496914639461324550254258919717318659252890333144938712282385691028959314046582779075715244973843886054485113604480166571633615578740488650805274508356986258519908019098262455888604399145015063619110527118534287846931360069855903721313301608539311390327832362366308943853146608552278073694790557223907235436799577108122767694901834180977708225428226843293139337695753703297989593228422335358396509732896432435625480162644570083955784874056055578927140302208242672399051789439218233931651107045716481165388989524838206243237705042240892276240568403419998004717433577364758672216914555956778432601416080501141034798738952956121951131132782552396226276452791620837696419534311659042763328218543847117106508183605626010725527253285005584977011965454404346235583018971410985938281247447377916921904500774498157194418367239436558451344748)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [230931693140550127528687617,3711348761387055106,288967807336567059718846467,4215751927169660932,269622632606906276981487623,269622632606972250363508746,309520136673969689182353419,309520136673916904034285580,302267762383909433500448781,3134819809297479695,4017551754606360592,3152834207538493458,3729294959841916947,2416686261009979831313793169429,3188924607005866006,86238320838236439354591455693865199818165680748570,2416695927988831702742238640155,233959137509047581510133877564958717981,32173914026069122267168,267204780931709796948555811,228496573277049315358849064,228505427822291087000516653,538793986373678,3981454772028717104,3981632903649835058,4629973128036497461,3981454775249942582,3981454775251777593,538793985325114,538792911583292,538783247906877,4414040056906135614,4414013671847114815,4413934498418931776,327677015373890,327677014456388,327661982070854,327677014456391,393665163966536,340888605833289,3981632903651670091,3981393199377561677,3981632892912416847,3981646117386991696,4630186459330000977,3981632896133642323,4017696910007613524,3981632896135477334,3981659311526525015,4630186444297615448,3909309213839210587,3909335605341075550,3909388385120827489,3909388385120434276,3909388381897635943,464035518756968,2139414292856811978797349845097,3981659314748143722,4629946733313407085,4629973121592473711,4629977519638984818,4629964329795467381,4629964325499451512,4629973125888489595,4629973128035973244,3909335605339502718,3909335602118277248,3909388385118861443,3765255604858534022,3765460114019465352,32173914188804359436427,26861684241140236859534,4197792511221315727,4197726519855429777,4197862859297274003,4197832090420263060,4197792495115188373,4197814485347743894,4197862857148479640,4197862859295963290,4197726519854119068,4630212839019919517,4269924875272468638,4305962474826905759,4197788097068677280,4197814501453871265,4450068853925099682,543207871756451,543207871953060,4450033669553010853,543220755544230,4630243625345497255,543220756658344,310712384565024142766684333,194651372189866627919558834,194651372802360576362461367,194651372802360576362199228,393666774579389,3981536154948090046,310712679785004512639498435,310712679712929322119510216,310712679785004508343482573,310712679784986916157438162,269622631183768794732411094,28188912916191249414364,4630177654647830749,3909531339078777054,3332995813542213855,249909873458461736281574923807824296161,3333017807532865762,3441165780369029347,3333035391397411045,3333066177723906279,3333035376365025513,3333035391398721771,3333035376365943021,3405128181887940846,4630116081994840303,3909531336394422512,4630107283754334449,4630120480041351410,4630190850398173427,265991427100934532141824244,265991426992848141084932341,285334240503047353600981238,2476107382894164710101504375034,3333017803774769403,2900529273776126204,2900529283439802621,3333052994590619902,2900379739120744705,2900384137167255812,2900458903957944583,4630120473598900488,194651372802360575288457485,3441156977833556238,4017564951967119631,3296967002833041681,2468265085220174098,2468130931916421397,3333066177722988823,3693384924576102681,393660597942554,402469310052635,3333057393710479644,402469307431197,402469307627806,309520136673969680592419103,287759176700890805498820896,309519841453954130643532065,3765460118316267811,302267467199971058545211684,37783183744840985622821,3188911412866332966,2972668238117615911,3080825021809441064,3044796200899721513,3044796222643255594,4215745300034664748,2337513710559445538330243381550,4215751927169202479,288967807336567059718388016,3333066159469377842,3333035373143800115,252695900208876782455666998,3044734633616619832,3188920188289825082,3765464516362778940,3765464512065976638,3765446946993748287,4630226039601641792,4305953672291432769,4305962468384454978,4017666091199183172,4017666091201018182,4017630921591044423,4017648513778923848,4017666099254081866,4017666099254409548,4017666088514828622,4017666099252246864,4017630924275398993,4522139652303305042,4630226043360196947,3585298547746290004,3441156982128523605,3188933382428440919,3188933382429358425,3441152570391804251,3441152553747691869,3729418120178448735,4161763684406016353,4161781306925726050,35274102256442300447075,3441134978205759845,3441134961561647463,3441126189897169256,3441134978205563242,3441134961562564972,4305949251964778862,4305949273708509551,4305958076243982704,4305958061211138417,3729365358919301490,4305896488559982963,4305896475406645621,17526081815759774970297492456749431,2079920626715704056644019042681,2079920626715704008259601807738,1584734937823747352389596232062,2436561007091750084027724609922,278081128469113808173676933,297427630913880183925651847,288960574339203587943446923,261158970269240612908382606,1862017788374426322114429467025,1916636463795692325614072309806430837291410,309521021829217316309973397,309521021829217317921044888,2139411874859382312565744089498,2535586537648440792181857597853,227302258882196275537263008,261155132968157723046754721,279293744088092273029691811,19797097653767791632988659221412261,20284826289905448847676945359845799,222468621639056402794035626,227299897410698060177750446,227304324917506126621850033,1881862307326966142293371599290,30993413601521029019040277572729276,628617437096413976125208966921281306320816194844506558,253896560878381844193491393,253896560878381844193556932,295012731402221048802195911,309521022027578026697701833,295011993460532464421452235,297429992673582371053255118,178940503226575527728789970,222468621639056406016047573,2139341748600753815682359769561,2139339328978659500904604514781,1584749446704686358186202905057,27303343091059478247907,280502668286327467560155623,166828499292906827820227497280958904808,261150115507762287208282601,212689055726960237283932125160844868075,170160981231656687144048347234068347374,261158971134057100184599023,261158970233207414619781618,1328608592659095868902732495505557891365365,252571250087309975635224767052653672951,2139414284445511014554293713403,2139414284445529079530338073084,227305210361248067991779839]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 616725291991054274737521435314143355555133623812293281417844286097411695821693471943153393032460684957506028405402389617386814526181674921561973718614135729056659943516746001104813451124593216378980093348736185025223144039764375987445735716064933769839058983001092250523158340262302217617002252008881609274012686039479517090346471693082841447585969972600004100634025154473107831320484088922618837587857017677639557670056772535565137741012133110439029466273596245039805301763993741670322469901415812603978760951313976963043491132787377667239846419354300315262119543490561482974962815412964213339618947846638486470013260192761647656155512297709242784431960442778569622471574751857886964630279675816349122746578029708128047805848008986739082051379369337993688196681526041913708891472155594028662943381098672388808587577884691808702569267389755666175690848645396914248011701111371576111826664784897285431805136280058819562758953038730377865785478817797209457715725841159026902383889715456554454268275115223796026136099994711811219145640296319057868633671032417633339727460869256343322581869280267291896762791621013950984935767692328082170534841590489476872925349069567239445792407427116947620387031388582633454583613564313326991851388073562770895421642458585379311057769921912721087106713377831655517354515392784030137685803833575423498295533422720258276095427975442867889110121772794761964960889160954264362180505836617162691570921982658460947251714020327569900797230871769209312374444479408706697472853480292858937689708230496344265334660571539753093814400836427251841005146430791560744229757056644719495846319820151879192744038012248593601104291743217916518700362669679214244668647084093992615709266774274708850424577076586873087646682271358672707731612311999131117531289599098855520587520010410083975563633773230667682408501937128287962668514989976887717708829018042256522587042500023832889376667270124690077243690774567684500704678123833598688007851364935567304345931179453578826755619273742100178242840257809837271317100564086798743022164375663141639238244528464035039154286791256603295532542740971068967839786652055639730439893692452409408824675781101385498100874531972782441355552477054706741052491051816080445442750866357875820272634953183905979464079941078381766855765251277111218559589461396300430059469293665126943927954884805519524673409360511082779889454106277348548027211811238001964359159569924211839100350412247157074026487048294585395366199287915865961510953942302327619887107798590304148923733528143192500271836370381725733506886920881749769772795504082490891208218934504626063472004101990795031780717475015223747443869701359708537753229775947490109509585001410920325152712105254322419353743418917540191602153604749703414600974775509397432290864372210773595595054460776663455116860717264330398966379509442138445464317366134642732541448549653764344225619375580773622498926977664753503778548224363606806050961313552747870666211747526765132438059529381216199579510469641379719384947619223827120975041383293125691859071669114360603048730595532506363763647314116242245626040932394804557142736656456564941305928108578739695631668260868494917228332943873844203381684542221468985668582446511874036714605957119818567356795948276094021601933511386251781055529849334406111543483572569937020895995263525218752874636380474312001278214586000334673388803460002458714189182949930659590196460644037490075226485910607713639384142466508046155858515022617020593385399645393222381582367287039129322955262608276773798520828917793565336714286180504127213323225649746878450781048041180767305425864016331325250210766961586237660639238291795872116512516775095384042200226337842878441300078605625120005796258084167632842288394218691485759832404861858454602564969307289475971861185944)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [261156904197888751336831490,1203318877138182205433531314993798633634308,2179035627817570763241108290055,2535596211121753634608466639370,733359968745696919013393356376087415449291515610184205,89521480559777455934252109025813229689655636965903,10928171021003660777331233607834535902274042384,295009779653006064391698962,5296681772118077889840326608885824146132686925411056531989,2188940354106518711008780499481,47610958836593259162651089785789007437532009100058299055127067,32470161141624292915741,295010370038774063212280352,31879756987588809472545,2535598631334360073257549314595,2535603468218824695829374122532,562780439992218704174826882386757228923081942375152171,1712162325741439751415508738637447752703257335910554758518624450329136,261146573588835516111665717,193440528647535644902177338,295010368723722972020095549,170161468177813165923924059079623653953,288967954964510066754927170,14273729293126152108640746911428451651128572483,2367204931050850553443844569668,35273904049691459271237,876647803271389440741655637952982110091847,25476598186909184560250470242630217,210371393944979154694847054,295010370146974803480033872,3909335605341076050,2139382852079269301783479728726,309517774391616823043766873,2079954477524385385892320918108,28272923431335051363271797376007304203461346555719510768517560029466245726,20771663609228546569633141534505568,34536322565486465268322,297429992673586770173770341,286533720436622982919666279,2178967919116730649118830901867,31878351864505069877869,3050435380791725033103919594097,4522067079435598450,2535552680641041085551484877430,309520136169463166354864759,265991427100947724402309752,12982049528298380028404998834240128,19960030464274294592935722260118150,186104982232517322365671068917446621832,208701371739604289151116393565360372362,1916577303738237712725997696316850756926091,263305840055137677560052400512072623122400163450595885845209234063,4449939106989619856,9367570668029499538950757240371538040500687608172016974481,20771663582629964478425108410546835,309521021757291681923480212,2198842661361722366229431204504,20771604179638571621174652308568731,163513948826649093879038051512514001566,309517479477901026290973347,2535523666421370264075031689895,295012729672812405223930542,37044827386399963757233,284125609867331494414269108,309517479982480116350466741,4269801719767415478,30993413601521029019040276230552247,295009779743078053717392056,35273453658931121896122,51427314098051403037745180414379963077906044609402720148175549,646558463501339932895440027554776496514275823885662912,14273816436651943170311017570728058301887462081,20365975776477002337445484609944260,281707020430324315832629959,5296681763714220402393459462759797195548808353349418531530,32322586938345965370061,33945288105411483810511,646567598109646045214045344564289190649010458815019904,9411464425918285042627957030845969805225835393,332092513106818,3222097073683047908278594518848388058258485952090179200895240664169445,83085188219319142924822189584050437103,13738544065495780246160418474175794440569502708,297428516934113639766047733,38874410222495369869377299130737972305599068689342468752773825814105570298,85142417639475629221952543062744311971532314786815]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 196673565309323778874012203616847232376679669791180643106032025716455983607135393313434802780865577817553212235829263905594906054002844598613340680865310400201002616065639457350035290258434049336249975608758463884545744784426934359733593702354571900307690517388738772842723014702392649207324751065966051726511889830754850915376170722136435716400154885450861721599596955069055174140566495083492764379854821526557199800432602656284667375977667586700757033574614687097693493977865140951186429780928716148687513004977480128828107557753605399061939053750421927255731445062743637923735069539278366929393144326295612238863453622294185828961119033503071286823684909320248261853308224064427159991306082095387015527075569230582710720291243169019419131898671034635009672892327823570847325691841007838263075608528358135711505107191770868669272055813751145309509301543687329199134706486091464712227117504673985064280332932949432234428170897324856180838453757716884455343801449428963285750944752813694009950004236447530884118231621845951230114090201972242404865059065605282499234920837503409748208303885811921853780891008931631226629262875175753450469254463445649351860509404726544134167486931648445370618090806780284331656176323123344741292093463785283903694930421323998377838025794141753716441073488176419309239063996109880989149164005253566138791401260210743347326196290050142091653163218418070314288111792622351405939546503675370798706308126591079053491637549546931982436147758451740203979835327982555826696343195375195390798922567163994156848387198406096918445882566288020637405399179917769173489841750513726492229932383274339314207703135571954817108136935559395325383350281654354402240293783913659179410404983750081237355872241420824686595707842418713760585319383990914513338787658492257107792184059121136172150711709234686750620388955573104755704709979362975337896869239333818600312273152860293690315620870526729612533746180157330372667175398184633181534005786685713745354188083845554731272408467183185037620608652645313041510098679956185358273249801163876429620715037164327506134930160047549304830618707567171559361007203209774915501723354521940803170341674071501734585541964228854410626975460474913524934853610469792293935877082027182560181026958191117276254366934579819515442212439911193195460977151455906781256352803295733342007665086015370488459124990543752180675003172215797369612010027432022111823691131988954121531452283239914619620993823408125571686120552261204375233054441969069743827073891706748254557069165342089412760276954240210793227629785711705839568583293148457115056695639533410329759358010045325424946937026933657387636525033966173178236258150169050957742656355802492983600914683127601752967296389188051627194396801563044599246382971849597187880187358498659525423741174719565178158729748278634342578082490288890488865280153996635950015500356979797738325242714597418525239271359982036836660647055543579589352583255324415632189506284461756072040198581993254325787898463998715250148790356886601135293470296516746740792220452111248502347302441982)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [233958488471912458624851263858265603114,10385831768338971542009828029905980,697485954417884960794924024703265106935388647782267991,2535598631332954807236491754645,28558900509164714169729300489092246,696981374021534866810227271243581487496506,85080734133488141592428278340436245826,3723878399419406515654096600518,383446958546452815885368428659869181269310729566487069168832527854,2297877871589615669211180842479,1239252555192308195144069368251661989488779720614657527,5149772755507365326419704147419281727635555331527717333356210501205503]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 962780906743346015714317717780962841709505460511794909419925977608647953810425291685886259095660153424931566243367411312954649727221652241581455329471279295778583655177891711018895436182996237079390893134308670790028481303435793611911836668223338654258805369407552397474093208370912795942817218855974507751919491925222845746013716921271149784047751130426191586131736256530432294770890813446364509461307475074746052049443854694153396203938459023045075235191570497694483639943691369476125214489482241177552349627881388910202027219274774294930306313476962959518301122369841388479668580276635046883005312191773143483431428921488296282968677542322280038633309881499742453604475117128514300320283523800756198080691562272680373853072342964343594049574876374226850875824922458773401993694547225779129638398538325760575202996833625474123339632930001109856257730669984974404137316065802942472819178703002079709609809930347463173628641448742339519766471944143702063057115565970298295043598691126660411943382760939166970146394113097905856780534739871000768830363804978784888739429397350124780968296951320082648749591316150913167676332745353131420675099695437620331532722195971409753865069169751791135404012159333211943617749254759974341493033054543970066679617724841041321193032803560475520134472523922854766080589540434270189595905939521285013207766038817368125780057598718483205930103994072887038895305814442652233311722510668034309655645086968355581501229503162495131154465764224611162786479205485315084619614067948775541788445617706793803647656674172809071986575978357709079539804886772849563454013483621916911557015101146193601445382684646728242574520991232288540520637027897868333194027203975709269341489966617847699952131325627985224407199579991920814195086734180405313333192922064718213696606277922185344531633535810219960683132955281075381912707769962787098207946281824898248662559669043761123032886931117292163261069769306502830329327733489254178842364901839781562056397909897654639722179733108646159318396095096847127592044905178122511607198926508868265768135167687980208507885203702537285234377865488496024936574149453581816106494230407608067219734861030828788828145922330566910725070671603386352944008650558802610862363155601382803651304851057501127198304093994614906003125626560408817663560614435283574760570233650552394548323739801819798407998634374738679448637300367727527909351650512025759456481058463817353508516912359604727254660024866891680424633044941262860043734782789728516085461886181809718946022315204190739241374712748289435181361151594493597135090222905011265484403562837653834301689645252100853031248551170938455389309994004881391486639740283800398244162836695200877244388557150169508913513387508998931713436405491987017662873012708651723553045960316671926912926490327358175955468584409717)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [199944919295826933116352995507956702791863706657740473331454382330154985111058,2535530923371389792445954539027,5296918240159994755270686128684387975292701215984644963860,613633754615549351954147415643344072647458179464478230,4090301387899555467252321828376,227302996751809671010336282,3723878398829110705291095981603,1257898213499792208667982183974,20289946973371882014636880677340999222417432235757528286674759,1862040760769246302469631131465,3783299521305050677263134080842,137750454706977905481740853226391956353606583140221,265994672358623471842770816,83086648750906405624236197271744298891,295012730825764712262680461,76335834895522817545884864991429680258954283066256039495352288,28123892538777728879012614545266338934447861329578418046943204,1862077027363117149589393522663,229723652836768020453736424,227304325025605711818473449,1307410975825811763841018511344,139582773647307166123072249124260756808947792232437,215211524946524076824805366,1128484611601241384918150173261882710372170371152265213,4364990335613596728830167833987964686400248217827969646591]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 367328768371622031326185391397174958854711082028249241858924124094242036525480273902654571578280860167307965488534219135069119297328346448319498397008462722695430358265034082871603339472007871753426351940716982795043951491370943549936422122906250979356171588524536728075020010137426847947157259181135814001181483740937277429267909883941535414966561607061088352113201211428562493064547400313451618435407730344449561383574363197688423129416360733913843622523744002665092748265333878570451677342845148693308888303066281126498558035434359549026781292816408318450713911452614047862059208191910014169849161933534507514596753591753762527324193915843531261187152271658905753440664488141870459835823395655930780879275867282460257040442113914745399127814211650334840787661190708737152385682144533675412659158991357446938335022835110129241822306197647537061774852641242886078263747415559509042824308650917859619105213349535806620137443155945137036451288496624469640803198146866217651324471337434515257035927969363775790964806698312301301873662586129558973615343886588681094244938535108449888424171623132162887383966969122122000488900266648545130812943033385770994894278477873646858005442713217589964170085299400956929756137553641777771527943460096695464153929774406984827126151581726277076099803546953548088129890678823810661166984672289002900275856583156387451627265781138497308088699440201100985450688444205843238604510119579581456258753711114440957232473271799550268487372952379225018473261701755167622376533823008293195097405526256130438873626762328183954854124331445366956388968152760463043124509671659221382199140469111049051642374513673237924105922898140922858685476244965624913973681569221058104273688389142735681706948833076529193964739602890799096576149425854261480064323016236569327084123859466362785864867469449968340164781819392422987787924309825380278261062903020875497002877988109294497813841237746086157543088697091752364205176238561387026005574206397992231583056752635851686299565122336437193022298056740988440491211144821411578799035944449360844358149447160355381295442317537512528522671113989795718450050997005747482247622700237609220644786791262305855732683906991442340104613009256529498388134008688938756282625838335432389338017726897335944791953965961048418128086813434318998868046000040852919368626969463020731332940793384583603568377768908944049431052875335092276832576336327268578435846655724378736612123613176012404691807907907725073505166962122339104578700951548638720353307235024431091021313107772805150485675131847206190264101470763565534921571643277900097138831759373488738317996906567648999966483542931912918110909193808362238675267426119485255806894249080078936398000482934981855920461831703180674428964640757306852971256994679486570962935261291260982371908241064390318194188857362053762795432563218932663028748518184288905124281)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2535528504485831964019036930049,309520136601788924071297026,1465880603761299216141966262354,2179001769039679858728206483540,2476764245399057028277929295993390309308938379543429169245,9087321781888836123760673639514300,178940502614072778361291116,215211524946524076824609225,3763492480381300654491941323211,4305947072536494540,309521022045592425207644621,36907198543070775512375475739809675120256714457550,295000774993570393043648978,3065293421117202406290024025935225675456600087087639085528,2535586537500866839592181187064,2535596213187284563296883982841,1904769033208432515470107127247392239989820171036934702024176223257976699968078335]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 1099299058116664600160365308005800076769335650951686771488029641287958656282378234190156543602322659725491481809567078106492092618862613372346906895131347186356277813677478880471168692764426514810934280524215324926864212497441585424642065776065110118643266492649243699186868201038445970840327932095448759324831902005084025401133585797368304172625718680304631572318012436553245058847793915772888185807850813018607075048540707741070339257098433189851872464742654446941398546073456929280629264788134838440942613387478647601582002894907139429885787458445078686056980112045343468066729530516791827185997189764332635430631082219940074894047861252618217480189954995190714804157789446137138210934981590149106713149342154934844728688331817688204704965667591207401738900962265962690718575008343124529783957314019594454312485932219430151544217797346589526494544175662349843241656780129021024608693447805026582350246030871267261578969100611757381142068081885246615096692894907850137112337721675831401022288671010621033780455249601484194547429681778282036220585672540949812915919641221230966065902258386394871267245394105307698513081847150691089890863025268158666839700624348212964472681376985140678016697486354744715483107244797138695322979553820274948878207870957987893541169074820501645287036762069805338065373618203269749947137480578547761651773684629757627687468948889227549376861154923167651558125319875236532914265022165585837447139549143287861086326108835331241643050552619385226784576459267077714402350691253992199417212168469612536657368039958939634161312144295648864562557205566554547565235522166597785712828439191867804153829319808568714196584074075925747582532496787660689031546869024935744162874432384627350847851369222273322622304395530106163723440011307141651263378441521671855572851176071582258573153182329807021811200803796945316303856340775390340396112704780419190562814727855622146552803795479470684727919061287046010671051015489647137962141640971912224115080098937728563950066356873652448408924215729817660351276440945243202525528095110228673768722845312239048622929259385684738521271073623034065962799882274413546156183779468077234797777626206987736179264124901045751383321643349393452339357867452493311321063919632725513079958139951776987698863722885847336896686242127206930033647154257671480377088394285531551001938207095155754065318216648516329168793780718427777350250002138224796715641352381461783393829174533365597032629082956727851018718182772437182235283072894324942214908025864476309758552778885134999601263869808699637727074113077649727464188822477725168694368444674483839939520494922719413369531145681826228705001797441691540583295996359862820449568738455277846609777267989475078642400478980209244205064452272701748929841763414023304637253227626700899375179967988788947053910845363320570585536752567294687040822534)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2416686253778423729694073831953,696978714916476474264982386881187235283474,2436534410725340066956259377689,85080896402660028639841881043818791452,1366659066207492733503746379583384257020461,696982703330590948569117677810396588458559,2436519902286258062873483035201,297427631382437072156181060,1214212565989171578701367990889923564487419,302339385424689573329971634607308219121842720434733822,143571390723706983691033610798794294017,2476107376105762890976389382914,166173459780890634394043350048433980165,303463109778391991545774855,288967364398536516628857608,278081128271184132114957065,2535528505667036210634339336970,20365975771641299059039754670261005,2535598632218290407782499500815,20771049441046023515519247469789970,3496253383621626832231899874071,696982703249649489134168797501668012835609,696982703249649489134168797521465664586522,20771524928510009045533165497107227,2179001770810855476200010040095,3040773492463348184556290230082192505313654825972845167519,227297536119247087384544210,113996201147313715930485858397802095372994609588292803538669508138066933892094,181358354451541800013251583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 13250277838743450593563027207217648968666576835554010506108687464605852822152305186063049303665086071680990264334165122183167969024293600660124782933673041281383010302671769768336736748296528273861128732614998763984192480238735511673781111830805377158535090045822923602841481210446355599013593909463842439778599094507826792182310914682799440309406117041560423760997359068209073507486902724826434361190461180937347567525843841597422913958206467243718632613096429856311887200585795813182566893095354267477070144736203643082957674537411061103751134645360678255762352464108702719665018549382922029429514378446310751103190592386308365424151646220522975491418732298259811437619079094598047849731967007897213546268795143404286712119815658802441542873710723397868423448791642952660915254222974013887061656811395019225416143340386310780948669399490904554881237245398569242434311655331727552966458749970659222992364634886316100739376708178369272945803966257519077568939503194033405160601503810645795107200392948765573038193951897720659842101394560331799439766762169724007439852930868764457137494711670120253482944261472357470516968126197770004514654675496407813468018264099359127139583626124052019671543188760593313027366989044627426301365242990124389045762274537808431394832919963198900085782163805322058585084335909266449846250645972659600548575790086860384709664763711165264636857579432967731561273861059636139626651279231180808057136687257531757747859635805797394370942558027977600516729827935084232048204584982524751804914335725144641708984247707501171646803187771044448444385766460561135628569128991313509592191473044771392266749184526445141858080982662098570061526938699331445398962423229410152346241899467967158771288845746651664143193525353384600074206221744357520543589519398992217852035130124195044577249742924900549811911825844700705955534971292794749631775967161987298195265868746533942770676323284698980740070108987759717459926576700113973652556373640675243616655624073907347546866541266700273908034053835512851892557915230505571068679403384614647725116392957463997571793415861927071449041290707693739621184908414669728789317448343967500796978623103302334429181568926458237287370608137716399705884140614373499589689953789229019417507632746929019714649570438840222441533556773762094723101115852395416406388322001282542960349328639753984580933092233587301463181480511855836526207804176022212095018246773930633760439511409818718893177213645018360382044486417828909353882288233041342291200769383000498757092844612016742216648676524331057952865240856906920452797879338392160240447215978179613486975637835014380786588919859616263985592696479736608117105035755467286629609391247415514950802991365182495359165067301651932331639845716909568844400968046952273176619429999850130384857844177336157552457384789796052212896678358378645582288268093225802662311871502471062092012211365)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [233956298011326825301200895395265823747,1485687639667030414713298895886,15416493375809273989673173392966981,22700476639403636699058492483371496522712221180126332371518837,1862006906713001397262152910198,84416120135610191504257982858781508984,101555229588330609163978105,51625361436065461658813810145512423368111875068216603406943668,25512618216856869681256926144968531077126076419246219833296374,362048769578337031735499648526584915364219562455300261760245253631]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 22758640315868197789477359352714745819526725700660467107728834218500437176479763551958099155361837065297812000057749122525179029020444750182281816499737235801988082212991842574399779424507071245861220268916982478669768385650380591552678916112774719861215022956280398285190672856734098946185129247383217147452142458690863814141512418877191132075491127260313335116356070001133580279781501865928921276341868394213122473847176832342969304672237060303083402841110438727790928665245614606386105924311946692067814405515438185471321031937012727890285117812205987933366704477863310210401418634320707051072131751566742753230709736516930105716285303937484288935432021285083825371581288377549437216803951934933419725890772181507531051608668020679980740016316347934550481442682539122130600158587505053990766987415288324489624922297439922061312656069833247750451136755912928385390238411789524124515730693142861597270730790903438692013043110891131529891834140670404670743885350633791468975251223467157581779796763748222213981379031038853152409041010713062986384202604863227707822488061614309730949928561016531285574402451162812674326651828399173270651675154073015094828605277396079349516242716687954516288736507312760554574991338878270045941915041027607856437983615164177875516384806918239889788142684821555834828587569877168000630273445722987128315733787217646729831641178344390520530451411184419512063842491286826330327189493659185392371080397469383464097017182837168653891628515804698118252150813185510212823219973663899804185856036868472170946185393337164015043582896415990303471121962829777208245302623858955613400307410997403446696491014062914707734506140579308511164609032856230613958479542584990612585982473108278112103721711634141089086070879699910716238475074204787346481816059871841553292470494677936663800410927540027279396423617899345776564048412122273673431244645389274473751766648413051613667410839780420408357760773135705548345204791509198069298129616785270401702444601239235016162478314636895753884438086389920751740421601680071271343787117887727954079159968703182517131987365770247496528120651687053750268349954979928940378117257782442672927095530930937656022528508752392495412948646528314656635956824219466224685067416167485443589603923350638603261708001407525031043599180295105233752846766469010169664221496842921451066196235207782722679373152600468314976747216969784252603199928929320627029688258596141203908991029378198177803072789818611759082451989525487954511746402755155479811416870016076175502128406646790485513764843533895745353812054403684388346786243732025927249943351817222100583459933398130875035093530687730125653542967121161512619940359322765370324377133768632094271610146768239847925395338699099897809141606068058604564857752211262692464787836396650958449258661861)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2476764245399057028277929052574762086103892944383572887078,9367031742828528622005308426086297375674746417,2139414284444898456829077341749,1685195793038322352389020408319501591511715323896505813703094574859854,506845536587875380283911330705976186908802289439050993912074815061,302343770464835792997379897260520858585156200180401779,25312216890861329811229743978775572917879426951639482946209397,1862077030608663110708699842167,295009779274655323624326776,261155132914114527249057402,16949568225922994958199660690055811638800172668,696982703574168036743981425088598362343039,1862074615857860480610784921216,25914941313973499024533406412955219735256842788064021975582340,57850827002560726189701,3783299521305122719465619834502,28558900489821163078034907997390471,696981373615817339210677008224256149931658,302339385424689573329728215979085014076407560578451088,1862084287411306759111644628626,233957190397734095791747765663678088851,28558900526089675608296515554821780,1862084287410189730055487112854,1881862310573683169057360004760,81488440516912331826547758967668107009205654570653,282921554708838226303338146,309521907597407550073161379,3882326258720210507138879211172,309521317247553995839915688,309521907597321788165473962,3451274714273353081570398567039723509792146209919326294726166383609516,3451284598550832662902215137867245473208989521541587697908829108225709,85080896432399607344208680686349731503,341072159919317604138189873556739100372999412485991728886529358770751192745668,20771663597138697861373962836723400,34536322565486463108810,3773510849090826670666253616845,30830530401702795198805484865242831,11195671072365865904995880461569725013209106128,178940502614059584221759186,28558900526089675536221329330587348,3050424500902124420003460171477,2535598632220308038011507197654,1143432118660357444349727765742275932859284320897418967,36454765969963087644390,2179035620733156281831045220072,29074789135630457390825,29074608980639240210154,866419994674923,10142403245063541571758180453598974,696981374102783342632902557384794052544256,421298585316004947517265709951167467521855545547317947437471581957,1307417024586530142936145741579,20771544740387521481586836091717389,32470161005284851631886,43390466048199816204704469712061180557356317043210352606136089,2139382849275256179978232547100,261155132914114519732602653,19482031696802539783966,550777491661938658274611920910220343594541956236658463,17525824290378285812536402321655684,17526081796417994928203347501467527,43389803959238136496661254422263965031394510544681224892762073,23964548511849875792343820306353674006896359496300493890315954588291254257,13805123936569936857890427108078681995547091256509013543865450001257121784,26947248795580872409308977451154424497081963635416005712838995371539089407]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 4814591217220714454058937221024676104219470346006330171499825853433192862210296717690639865329014523565040288138200165226163605726479456181745377833858981342708175864480228941824289711637006636424440981379510436062264464230004738410966779257945562465411937437977974509801258133675615657755535962417312589783504228955775521395274776449887796320607810783448028804225324642238565595556158116172254806911505854210109157117975348617573287473124868805269243052843867999249388234774236996771005485023657495371268302394046739870340611081914281202122568168853514702896618331497710992729268636274826767682230865578109415151257422242928384347302585949879290219985382833145157058318966619981121038288121866687208851896942238101627818383528410497107005181413440120159686769003764585590902886122940448298733299211137407346057637711333672009443508382870747324831205604577055420960110976050716562273028092289444606988311475603225437830481845449231449098131653391927622645620281578152840354280790128080200939706018791270038237884054842157796380636882500584556410423753091124998804648357277404964062995419259138376699415105161550790752358926826677848755023970947614516690104354661536091898973354878248959236847451953552524374597133286179007220403855384905500218051988795874863739060443696988026320334140368009745802117518550448111024733319321326814033454415484296107200777464972491006546294751051357968878267029195787396837325996996353600686208253751015281458688553699153628415584726516902075064732626287462501579145186371874700687676682088404012794470376916990124886808817361037694939127472049771062557268325730086973350847681569404044743629493701943569968038206890752627182552941955755304421993636887387497533840904123282878650936433428366168498132062180129088907415914239598889326539432649199254782730653641526890393629798640368595975776353288559683809603326845927048673857837438353951418211480877356645921597118781365017050334833737550420883029149954049063887738270558975202955770293633423072483364438551026106951106154626365429475131997466675365540844405218538409644803501152385650036739749104341347982090563250619649277512398436387538082821797873466720391764932211699906161338570019400436270465691954772081409692521627096081843815558315899643298949006788599152031389112299830881841598535396284868702021373806015723900454206709152765361778629053553435197743836837433517891910065450077469046943581756625954873905077848240183512638165301853210684711316628038775888510625746655000847387235325638996141170547011694080642171366423304747888202531924228540593273254581415667858932879734218754838135459282844406954025307269201132165002975845530870956915524581295065454645342972613499309741034239750183342334895609447640313674590404642651090775740989498646983872695228444860812300408755753553674762272955697364574638596955119341663744594028184050403675355162510967933595026318077516526883126227042568819450892004550673547054080054325453800980713691539893096209055767216207553867312701938925206195928706323776166481053246710126565928540337759610)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2416724948111604731999782225924,1366659066207492733503746379576787187255301,5394947053961003734836362072076144531251764463404065572899,696981373615817339214071695524770775615524,253901430926938898808391718,23964885522705764887605926236225397076279132434682963301614522761097070671,2476764245399057028277929052574763295029712545818339625041,309519841021538180491888722,1257898213499503969488221259860,2831055084975169947252222828545106545732476288575048285925943106066397241006442643,1393934830117289168279579051821067371825322,1938453072505124126963317885601132298520790,1938453072505124126963317885601134714439895,359215549588985771953249959964093524585762238476241112,3783443383182509027734415427807,421298585315837330817483503357284523315760980480359647845982750948,30830520495764186554687263879350502,3783299521305050683860203849959,3065293421117202406295341262436918997522516051074457454825,170159196122078928687156436324649289966,37782931523471180515568,386162717893222784665034645627530369142569109750728948,28188894899585663486198,696981374021416008849682349984063517509889,28558900489821163078034898870520066,2911873367197243594822033681973701867739981894222180465374301776169272,265995558306801545015478600,19797771170528532677318195191368024,2139382853850444941256790133093,696981374021416008845697781199944704379262,19797771156017880778713777266510227,2139382852374705366970240092564,295005056259517751550953908,128983229165866174076626465393364325508516498065845,646588792515158420909567342633931275787280998378260927,25111374155253224840862518099883364963619192694605591781755391]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 144551295778880093296097126234947998124464555007516311892250892210627106608037697144857719769997605754590324617127989351310605470726396349255667559583863820912672704537777148312759330927824688472911451649905566913198964051412937155887493567227889199879294921190225470116097384442362244323212718402773254266882516225751793865025293601969517339009549828751010016883153005434970724167084347695574658253238329779898048902340274936320523285781441447077550300009970629561236190540964009497859100657671987257047993520333375021439194816506527233503423563077866106482917418737244786379271293374370291859172272990745822983842351495433014041566318417408698991015710236040492676704787025749602904858902377575862168894052015475592406562499672646343342469267076974789244726884131908886448747984305964004110023523790903853419880521037374766191298305087291010320215869431084136282796510224287088590085676624353082088017754496356127823196011067761408000797472123142581821916950515060099906703148335545824048368885143356757774637873842708325685742520600046305240540208126183045606010814501098747382224702881288622028221825599538619343345564389609835225157766957177362447425859029300811066131464573318174100338642863803535265402813246886785329972321630141637681524200274859001948542259910942457127536466382754081822735100630316177062627440566227222870747956717755603815797384817311398039018017477414171994518361409865584857805814937976137024112719424701887113216951312997729235722438662402341895055727596605618934995234534122103728121943914087797752408975231912264555931233834105078339627398902778964229676940118606112078907298388875298302886561084049701162325439311282534053255356375747325816398701248441141870349222251250958802098065474660465303785275105454637606155640796086555564205463299313573201818977823707401005970721887239073679520087384187542463706302036967554082344764690837930344420483891626109234398329974592558319481121240816685647082078731786958744802151339101362574017353959159709921418535954606623951183804482442653294634966455236328718216241919139769818007648505168588940575791755443199808999969674085163909234304994240578282013529231898096820955315173254687730065233500695662455617841669404836413017759290823031848090104814323661819259766018682106406975323214894865515976668658806656131706535625329874071162131992178983139833116842934552672491680021930973482651356880015041242073342036646418251121699425516712013947704160892069877722364074998403358966583632812723563414970653166377370729426965333580662822060383321427301389580237645179087164731088215800583591875544011545616598620832251353830590923097375621609887616088853911070820960879161401031908820068335281598436417118656773571415514988351250674963635630707058682931031837150938256670330843419378099228513602132563514481301086922445681676708648493451506727365311607620827365978449348710213615282304516342984943626613553310484346736878296657104482418528293499690658850195913021658214501777007914876696344210562576670267530079748)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [17039370105012288577350839655671513686922775042,309521021180690184077527597,20771326816993160454655685795007031,170156112502482071718460618642266966610,277818063226809448945831058095985019476,22286134879614078044804,2139382853850444818098602658438,295012141034357510748785293,261145687928841642823142042,374181325819970996862224275199819213564760257456425633,3763491271455481050865130687138,469073844055673703655164579,8631661474948665881919332286806226122509584748165840259753,2535567191292615268062612572846,3549230175824267951,345591312190401812982985124732890689098506277128586586425179084295110731942589,49017397430244399458362390012383888445695937871324066058226379,18596551996449538067154,2535603466890064579184571402967,288967807336604443114195672,20320439907553755229313552430572926171475976446845263566409184054186789609,15542714821254806150402815387314104704453612379533991404728109709182399654550590376765,43592706479606124807830968884701655153858752842072822246722457,3451274701417284718251412071547748409885337959322492582582234428918682,1862084285050087471287615638427,278081128415299336834927525,34536232504480978455463,138256263751080854946814046342690130858,357098796353421296023480701031445317973844275305538767950602226607,32468539656637070855090,1393942805241736250372565635508344234363833,20771663601974991489778396503755706,28272923414879403580785625787375730762698808050440509800474171653265083330,309520136421534974927129539,84415795418963156463337834019505884103,896403759961715179731216682319555056379641190499064250226742588042380072180199151417703189503]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 84270506846412385558412805696612241006261058699142149833647793478388533108254055465897871888965689135801695466583806303156043397302648889846130431965966376742218839713367662348278661895602188577068080304765994960701156994371632365530505396583795900959884147134343181839050919037515050629479239529790714272642219728374295397533770295435507482250913698879410280880970914978838128554975162018753354362166209775125967359855916848594221391798957020303040661502568989588689770235299597019842872654607587435709459817301891035172095493904765332798062254823221112208878443936720134743831582898783585816939163580432334140513503414960596610828318112568246424366649690548785183423833670334882241831144371141541680220555100647323055680038405775127216971220262267306981501558233312019986352954377617224242142377689051172513653283489645211938472253734189690229117930833246268519108895232733649545047753088979490047403740202503361552865240098179787554223868249161657288913514184817880411155731432299798505313267016211175227623707378543312888376685643828098286357972158239935488442811472422210779565176662041204757807280569584727188073093220995322230786413628839909074228945456970869609610281703485061226048103463315819168952722826435579988054522729936946360801212614189854906429880906890428236333857326572406288284119612033541058258940225613270205319778006614541358003151490989612266168314069104594777361166794039319825339925189785876722292767181264494297174781256955099515434753694616662124062842854183547618688452331970590296612864979726008555276525758628603030520089760937456022890780509914031811033497634034478305235713609037843470200779897409829995839539728279660320122744439296331860388968505926703841143960914361697729784128585120592794373655374899971689868816787044462291598127626797566001679760055800935055967772870776239309891371916702369413740293033234742168375357340969201748789189946865375814079641580379935301646844415677886061092980002088362673633044188141074808539086499231831225796740666956432127738401738304507786717741194146693117523829802257272274665284056527979321042936823476162517898714164477500345303615934539228412624196325168679883925561916903891579842456209116847456170838195685652089924355867321198107215126992571946811779836240933448354179226427196593043229107813568512789229906277389696728674575200945251432760490797194271636530184921055030883675999574470055482844781325747618854781127845388757947085016580650856118155709915337502460138100695312592941131518880608178121829122034148780761573803229894575306432025728185352877673732575152261746421058672403244984214316256711642266156105223356030760336529726970601914472633214191229334540090773560541779324386902245256479649190761026450224428144962187425922441480317502441026113946560814479835932353624530084776495397672495425027438567754765413098850529150689605846821672428918048010601309957439481151995661394039928731115708829559109401982260814757)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [15254035992299359008612283017776245,19481311094466365246582,2476162995254988474420257279175,5321186726590773072460337177954923692947329971079531121875,2416720115655601801582084771028,261155132878006552507337947,265995558522947940997942595,2139382853850444910459190267206,1862084279737208899713297304903,2535528505666423584736448105800,20771534832029731627527569276620108,2911881598536998469508027624215780447971170007677405585061524619578806,3089873219090038894690583906424073521598445809180206353852,2547914086386897620541131003635721613195484009850537692147757049368016,2534434113053542988985532882592574736045959995496424954420646507892194,85080409416855614695027782898515201507,309521021829408666232442340,2416697142818636353835506486760,3451072299736444053662476009050879240762328348005646870264727992716799]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1207651170749946146268268992665648711715611383000897181157149366136649335185308633717802320543531548124819579268650051823141724845222954678774686700519037412832646133687808883014952845720074694628685137899701506733007211459407549122134434919403780977316210125221101606084928953214019140292896189681689679815595385436353535614798488634924202912037726648879201387532226508214328809050562904035989805094130972032831717961037583251727031491637656724460705278217506337245533101077141986810377138892520385548623451533944916095586463128701991101743790020643285551247207926122536202835635562447200265395715806928757005347440967237695504182592937418658064893774154762536883079294705698891330904239691520510209086276377509058183560547234840242638104840846426498470269399981997975864469045703046321503351572138063681384995471725413252909931759007643596325816495883166934065579661262078418767658064514500528075025923341362861800360058371466321609263633154281094894514856823258772260292561291371219481014586321834629002232332373834588165873840329679686724670210147036780330158291946844586122764811855133303226592726134166732902418226203702535619669251603180054935368911388510736166140515920869166616615416640789587155858462570865428229079132976191321696872162725593525252263007768115052578621382079985917092942903489390268248282357414804542356167356793662187634449156992406948387124636921331423228221666532265040481506045156563983823323662113810295948801923715643133026438167773980582481612686755808292080760305823918201309317596984137655900230853032023699282003530141758986862080621017070165977008802582671815877810510623252535138449221805688891857100138531381823021015786535328475459839274102080053507622495571100495315681157328364111928274047594524563854686342661459399572951303716908970545164954379307499058876522236569171895876682707138580577174169973163040851580252710495810639336350932568465235950838459595749635329016993057648055372579800568049464741840620957446179465165319550575630037832363919924773814020239310558305088582970943111195081854237503609711999808970274243218498299241241075962662562582263542781516105638712678362833575832177334257068409945592471267187779272495007412478890587082734740394088097689443076525297578261446450408081230245713210221491765486165633476822162150487120671600785893413723673281436723766739875192086977509395524682542914638513850639537503977976763951258533167215214671808665440776289809075365097889369872906866410758838355398347429628910822336388049868520622213042559404143955113135631638018564163463454559135449071933867598750164500761715414350061335525429680231216642463240212794414599942415201216242104889636030105605679859079517035650500006124562569726426815141910371457284968804236880600384816069275455430756908904394839811381860463544611352502319432097971170204017417001)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [20771534851374907582130056791608887,212794558606782999480815161,1128483881385618805554069287878209042692444519894797891,2535528504486444453575875579514,182568018140783022021824158,17525824338742845138919611322617550,3109858921119466429900986961615,78926619550630131539614981708730688216323542568657,362208704406956240156299689050207423067738858064367316,2476800167647934816239853598278513256274798953605737402077,20289652698309075175652796792777853415067749042864193809075998,170160981271161950318920982959800242094,44193272981367631634432235468434546332655612059602413251121077,22499609383871262914615747221828851198605871643534709974552510,19148753894433774976580748304207820,138256263741070937649150193036257939407,143572607906006375960495949711672102871,45311903486057776175945098270509997577345046237144,2416608881197082182606505398238,166213638667818198473629784544691039074940107402002068576980619261,2416692305048349719959364194303]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 153803254056215112359693125221578254686831361722942715788141777363633731506400725778564644598958023895157683713724093494822827094264693135695398144104407172397358068312226047038128698915178638461144824331385553978430912571473199906682873254767106483513884257185323406925256463985633685377346460080316535777019707532556027596034710619862112007588503206606911481743782966799152371788666570769542698944613308377668232309450978167830515887404905261760132108726391750489024720432451151797927957373459478155152216110534288539246115514811469358651747141491301921468079731815825773163348123801771189402457946255257529821164782955610301924798695646854857820040016762063013017681125323791123351719441133170249623481227033013313788276213255721545276809748871711422704700484599065824753542462564836527485241666162426081257917568822162940741468598116988826226558074834617203389001076718556153703353319964772732264333672497472321543708735709591244753875980948964390865884944443586262911399843525134049340689225960784423930070603860360644084217077938497999173782651957728326110599349571353784903543145519258038502389995695692017559346461245116160337368263252795935604175461211580417225618949479908335404737768801350595308883099457835734727197655775602099642510386259775050314013391784994829515706924605535387779023242120032090783973146422853866328159254387809048324047674721555348538147068226699745281112940549454148425497016015442019334362918231782230196778793980149153946805422000296159606525611935443407655976163120191496408180391717475963229836785786243760344606552568091497141109980576954319873420336052916153681867002266378234095595920140712740544965636573880876138584717462012742705181227410572851855130549407803797970900149257612577969376605311374281459111682830137744636276090400835798808504802510344308009211917316715012637791141821083192111898280185012839137843502054563525686591347441726380945388814113557582234770362785492508112772661936991896093034137312340869765955590140556464246356516715284222511854145511085962002005622963870577323732132971778269942822013677324503137193203160140896516031417677060088656895077969630893178463476863722190208961096136475730883654524833084592001223697306989012213136683217754549726060873880575485145990950781789459194405542259120727852753298146543807299962065998299659050332477166474437503063795794658225272107900010217439076401144111954833183195239444103202219667663749066046550560491874781550964194065233339494419537051853229207538724346367729512698781942675158101908462723045901102602386151145118341083366969060463929117001541470615095233327488200272216578437613451415925349305866039872153351373699040706450894565930082676455721946840450445792895218844060580095478752783718305930465865464843382086087954532358674912262712593814573672575563443263266277661208616163134778741238991902913039155885750)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [36906663259849802080958024450760532841526454571052,34536322565478410047533,28558890605644399850649522950131759,20771524945436446331783037396209712,213351479155282400882130539420792574008,9244779440161534910760419624682398889352559214151657869373,302267762383839047575392318,6302358065398380747788847981462787703270875671105916293198,309521022117447692461953104,957874756465781101858724820616612526772784206997016660,14005837207231804223877458999441037937976758360,85080896155065975563353879781588357210,85080896363042316620249683705732288608,28041825482103433351267,16815458861066192632015828911533701126926520425,3723878398533908750322634608747,2139341745502133229442694795379,93546720629981966760006938847089824081539987689656,2967213706501785519355089572778978873425792979334739710314,2476800167647934816234536118358192919929675183486746939859,76332622395723155290649489409987740218465819596965814167065049,25312020731427713937309654441974180324075681846624727456993759,302339385424689576653366142623256475682098315855843808,374181325819970996861980886284575393519672890440995297,302339385424689576653366182240964657937159771631571426,36906663259849801431851588864781975062971534463459,41291926462515469573217945595141340761220398371300,529850250475288132347591085890200336537745491858215397,529852442727744128701968391417449410962274975757029862,565743268428207104157017653593607861427004266902901223,302339385424689578647208166014818152919729782032617960,302339385424689578647208136300629546951862180664234473,565743268428207104157017653597235081715818702792217069,529829424076956166981006683381334129504715394819477998,565751672820912429807535052884667649844838560793285106,529825404189162834039243895144772489935918077957296627,565743268428207104157017673409111413560361617877029364,3163444977673014574648490569443076388809233897056496964085,319167042945930021203923446,14168612792238378766842,5395012903379310599219218088717418685148730445014984217083,28927161102461859156476,49017397430244398566289016624002799972686485186052067126858237,31879504871771583697406,261157641725351743249764863]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1132889492059875576216605952551865009075821726256349907750957680507683698612934245676745447085786335671076316126057232789679953235020398727075218161100482606846667869612009161042986605914380502021408549310162046582842203114584309223344757127444150959146157361540427649923779486340196709054893501545963009828789262079309129172475648284880593585690965038358657545038203647619841371015142877714244458522333443247823586553121373436961748117963070295156359741380318115614611963956200137198920584808571890817641208546742871975717998801862166188551144016904995056122219896874930424917667477876964937799590718570120728528676697395185524455688973055436344358146828683574118198300388911341831292980557558851691345220732443509548880686234692125210371804767064130306901710293953189086552128541057429801749331678899342866852111304197444388667856401583457357050239181105419319845788296123686909827414466342412081219853211767003834108441308569348306729015401973771091320990645262628082032586834240670924696955741114677392620527974973577150996870115095194590888178665965589774269496318397199022141381978672315432162500961908555645844105615858735049992906152357872467992357262462685117747905053456915059438552300425532529385586271014315212773409601140351179327313136886147797051037921458116209809899242598206011399939833346338715886236584636974725310006659772777662146824809766935405197355765820018781729907329973491555984609779889084525035485402768477561904458666546508668084633568747846242522791636774183970632240750480574611401893488981880279474894661250483489485588348227002622866480696514508490698889534590487589890094724780031703728747733361999334725209702887160248576132601351241788208029254428002942953331593790299080435354180627784843127610487419118447195509419629967037052550400892803031283466917003429672186964647744179640669955885656075835086360318280111467537143403800626061040722105712675093910982267336190388428971939884818274771358776634422370166724055878809061423027893722888602644666599739632226399842670636761768358944884628862410482512955609533930794546016911087201008814378450829795271569037688893239633686012745563528536341022790318553888565162348297510141760625509762745053354182796111768381437442983559528912051354681126242081243557360315064996448970954071026812387649690302044671784090941741537559293208768840540162108028493412850348721724351728968730007108824630231089345576135921862016452818625657253966383480603819760218073702083518360658690280851610190120530842323346956864495206095019854938924525306364720738028850512167896559181119942033677989374512203024900233131369204682405727840924265971114623208395894723074650518214524912187564168728108101376313713102187763859553854815083646344051612048537569178960965492019408137212456516005000247148436925193582901987653755093643548362321499832299530306538357753969483274233288585734479790684517813526597136909986351515233373988806469068116437212411064819404498540029)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [31878297830102413660673,34241048387993196057090,37966388059864044316679909771583414436234038953554060411064835,5394794403038523079909334965020188269972159804476079133188,36012007788691680154117,37783183533699854127622,5394686643233353471000028743705388955884949609860055880199,22286135026951052513800,76332696027351057605473373528327534971835209998355368189022729,2139414284150309039782274945546,3723874771755891354516119671307,454574852319145377717309964,178940503388830470720082445,421293362816406950878296077791943256491448692406144709504828625425,295005646213127108222669330,265981981647278481251652120,297431761831604795537117721,253904972629681872006566426,261158970269229623964291611,253896560373899528607060508,243562799136245948262939381786579974560742672015925944475755926045,227304325025471571130569246,302808194273945835477261893757991423791430509945306729099026682399,421284522401015794348790661929788049724159813790425636555538747936,302808193660839854941633281035842847001807770760534931714450313761,411402656284796029277345766293120103936354465775885397334864351778,302797748833322274722882753759788861726817180014642626490056233507,222465965307826231103476260,30506893262560674916348762762531365,3723985993964836027870440346150,41291926462515469573217945595141340761220398371367,3486193907448782356449415975464,2535603467923406563660082729513,1257898213499540007081870250538,2436527156283483226676721898027,3763488853161210035821708497452,2812711000025158366473415709229,362043143848350677824200337864136138429434607736026775662721684019,3783375683778881983151152419380,1267801729533547841065360970293,51428049965301943303722951225511490125560207349573757577024054,2139414281789306021509197713975,10385792160306327950535919768588856,9817835173803248191738478056165945,23123214749892437849155330336510522,28558890586300848794992708804334139,28559227342262408222011327688757820,20771604146999492466574563649802813,30831451421832417063107173733519934,38873021591049371391085998068385967325034382848961714123472176847857832511,26043852017422370636793523790074432,85080734133473633892225028234083619393,17525953113526168670173089348997698,85080409565396324542186070927821394499,146889511369403379688679748809947763268,2047223800130499284337253994523660445864517,84415389731118311823644582324145377862,148219307371725046228104183661603017287,85080733846231645060448787113307689544,236627572248052661368698637317915693641,80427462394501091991190860925938225738,166828499292906827820281540474875925067,85080734083962077540762162490191434316,1176138825676867330785133067982715604193877,3723869934872273547238477419094,31879756967793573646935,2198842668742131416351969137240,374181325819970996862305454364298315138841614188204635,36907198543070775512375475739809675120256714461788,302804980373313443600030558586661339839705791468291937408660198005,295005646213179889881764475,76332622431647231803763902209896562448304776832367669698548349,34536322565486464946815,855424878400129,4090296552196204942345491927683,111947928196,4248757717651027156438692483718,105503969927,57998473091917868847753,873017064444554,4144310966400308278848891652059999746734191935743483892364,32765308862096431927950,30937186603765718653688941490535808331328763756409078837334672,35155791405543300488621087582003667417837986032304678368629395,379621450313938518376632980,43392476766163994059182814107452606294802050448965008483603096,303472260372298475667935898,222464193483615634893591196,286547592640418585009410718,2979411472317904168335777889125234505633783872455451887577507220083360,2535582907033158461037272191650,186766919199930102154062224684907025059,205712377153445094807090978766699388118513010128703491699359797927,76332622431647231803763902209896562448304776832367669698548392,10142353727461674522191672728605354,41965098310938691258571713814083587226965195519815274493181868572676641451,14136461715668630623270634222809687059685456499576567187317621349761340076,357104622165884774294059795898059920168232688921193137806603014830,1203382021391119100291639982768276772770484,2535598632218290407786259174069,34805872744225563285568462200427191,10304424831359697510227923646304964,295005056259649692946289350,1339513579948089040129841248959328083923734,2416681417779997295628741399326,302339385424689573329728215980293939914038787285898015,295010369642650810051089187,401528424301377776766803434467476367763204277105755410367406068516,295008893182348861791982377,19797771160851812178944893191082796,295005647204031172940550979,24910286220367351408570383587189677389258766394983134641181667,28272842334264342018336157991098497975282280220290064457957677522139665407]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1100546167968534854378366546514644672075369092369617989320732643919084410531543280518174930960527182825398614523248931532871166203851987703983333700585866014854081455376200855524297846740402242368187530795228786912737361507043804326892721262754125184959793248151512411295799846712344492300698567343021292609741337521291781928222098189095523788436718167825790398358276023480154001341305372899232360386825610161727571004842819774062452919817925159523682986346619946878086021010716100260264578434926724645074250260116260282061122953993412556624885432782409800995718056904979110733911557663518980164980351317347753637263278277310019161619116417536860016590291627781217239758832752654869551713313764496391780634991717708122679996003501491557334904371840710835857739967179030537933581182136282194053956056609635751377654361258708096431773823599097852614839826572757662198892589659863181265579760394423852587202596702351070909282465811495481213622064141985691510890051060190675618901395594566523701973610164248859404188323753474848796138623097011737196377773159458625427341928468249690446154307065382286199842227418864730877107007648935811849743473443812195624121774169389464083737900116709082607004572966813921917726210212964758639178438113158684848979052671308580690741292486567568676870045939104481497116580489678316954276622898926929686881751355868222369624802923893614933892476170757635087326217878542196650006066588136183254575853861421053450396020782806245565367962250931197714287908216451793213256814257975963581067802931035031197776037828070370242439745867589792266921672330696576461586045484734942412147589591718684842663621319385065657885494939360516766994287559704199970871358806228790239723872360366163129408315151413565314030113432326660203455786927795016584726062063036623425993163665558720463992799944565319592959411710877383783931011210498101006899758424244136095831645345913057369704084441454073492980621290070296974840164929381338882208689444733195511902111452706913018835853532270878671615594450429710379466356142830606772177871929702941880493662546529485546355196401931501113514784232101027959098107568713706798372413718366102750865790072375496642427708387549715194801032589752567879351516744740493619589572602596620394190866476788533611832898797191809353430090260925315996858558700401431786334166881495676216292672510901733334737234587801884140401866672915754372816502212487152135642310648864835004951933023867383520291285672329645805423146903919178560807766436735440836927737873306201437436325737913660989450299605640787118510086742874904616419547148259519372572821104412190625982520123371339046134724718140868150186963119170653392492500302126808071305050025435697923286279756714770413626359053872468150084906013867948329183897532128686249702077141505121739704188481010984171358012238887367297700599870556230511856106606191230277820616161841613737230057754236159047956817465837886440992858691204801501106978835129747920968140181756249939496047400806907413457932676487716824030127897359100099744680400658934516853033362439046622454667976839824410041538923176848987771302462761471485481941774445315785982278945365342386163707812351396804651966018755725858381044282160225565996475393349164881681540768745332933629)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1344958095141238919487567035523473047606278,14026033772471463913893893583355767860932378590125506263268982760780780674,14136461714020112713813491792464204664569705553674124613734845342928000140,10883972486082852686502793218097122847910483097,294999743326995349807453397,2746534353002137669971155252550614577903383679750728242439,401532843282886843453841304469375335018542662670949396681379468562,2476109802223597269421936039187,1238086333625235969100424730000,84416120086069619604328332739973502355,33832327020620519832999479015527830,51425082742639726822732541216291767677071911103049953890981331,1712162321723702280001011396536940628068479318956536311865796788147668,87498173057153401908209506676329558883122813174069410935949581744354580912029062249143914959519274458,1053693725920249368983591572120345891794706005813024221,8578317088287966369490215347093939769683656690824519694514084469213282202029420840125592402056686,1047157847691379909012641127917721074201656565648803700626381582120240478475500322117564945916,1236028524121290710622692611059788112778751]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 30289544802247094549538680122268678668585148547522943649150735534280850620380615676896992571022926208967521256323683878939655101573968348053274798364497823077115534901275275376130578456639757190201027864164254900282447683707774829856617421906596839545579005582821584880845023123520620258838669585253857994339388268823038659493940722321882008217612206908858702291064337286119221008243784156511020398262786512674623815413825081820129174592041714671341433428472233317204060368866680165817274773603049892187039769901813828791877034814273837958420697597792646633314727603443418916708088837736730914588801456277907918105420566793214284201188589081001639255725286626495372030344173161292035880445169636436342376555956889913391348007174380938887576951626509881414097987598187381602096715706960729699252603519037230525712954762976289769854898883245426802218409012574043463860133799905247575536864108359798797451921009308146440981011897458637671162276519073154626448092341953953827345176445349123683315622703539879373277796203650667406742714388980946987268087595567991228108444682662664870678961391983750637933447936651580213089595906763661844526538790256217053769328808128557758563785605021976723288138445238843211841715472168656219019845011705850854233472962190766647578400346184287715862565937066732128244010638230633532989553479809112168243658811103743176460460961898432977262542293305339268874310433041922127624304622219510823797307564468031973174294262995685618083107948593695169808751474511242327133460855526723939439040451093774641457424179560566286343023868054994725496425881970397991497910594678311899138587333319320787372887319733065125331380819031960017211511598973106842127455177636449952282429377479893345647398726882479134660124204635996409090591905506533292157802681198437863898445411644281543136000932024200487430567963254442285619269308553301840149698842278058903361715283168233107128426893954893561140904698718303509417976862274908001320571936778694543460364680594465344443458039935179674887304267054309042596121796491023785058514060265732280254993363568212430450229716776202930701830301439551507985909208680690265051480313776530438964309706066039813302008559263458264586513652332254274984197924295035320658111182408925758025263813593879657807648803877351186310719333214788291181812308142876732869067243472334578145531459055362213087237152021141350644353354807529305256053838096034475621927667564781052449757288192692964256934585610348715874894443243155667653914992911741369993841409589825035717777849356217890412438756763096443333992480627618654140526670705081628292167480319467093606681391790822128978362368259641239217922502049303862327898928480348024858503882180881386062821257719284268774145426996347278025509368663428994610318829752392573804771268999623396863164822073075409813402453625536690188948398516)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [3451274701417284718251412071515079973189503548961985932456493735925383,33945450215193973839535,5709682305019911670406052591482955419031099145,335270306227673037567320263777994177823756215956985672,5983425358827978223002972630207465614473722687606072727383,1685195793038297826469671208819474444500748582788299216420088272312162,45677368207284253645249359001487049371002382735214,51424494180533087874371064884213196671019214245453574779099076,3451078885772361764057523154674748895297040204472254487052399979976658,3451078881754894017844529316923215066546188781517475299340116036081633,3451078881754894044787312134950107467238522061223214630699593659504628,1257852265168070866125126948858,6056952209849072999060974294388772893223327765576280365052,2535596210235733563870145697791]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 12473589663375242491796556454832720082740841126056734432180418010543145279563935233374135458641609900994669001712812126976814939604782188115823567971472698626454440821000722425449523776418094097140612606085673555672927844633246125273251914888987940776049758686459646822340215807175508270043398850107883549355653899770799908276205417051519576648135903846246620014502307117365183988193559538320631198027706063268372575118771791931662393153071139161141860357986510883092270830751402884500501063000278658742252549775052741701033069893891662544286008395810416118830209113746273052795629326173133973907022414331139507276673579434236263119580387601464795087202484869093210271537779146796130360222273752989222208543304083942167955106944163760769520989124227073366331457869537967295928666867207589089222727919318965724211706007597410311692112971074555622355669137760064379904913530925190418177602618143285355871262980090084907315106872276798142457172541687202159441982846225118239426684594879939222946685246790943336273883527382062229386195886379004558268998739160411547072861275865684047553859752041424158825040572103708633539656810879522900302914530831305681276358379501585763216838589599401071776978815613638728412202236759827770232266400188987466766078959494641077814614243014578281584882738063531811315491117417909093520714723687638588329159892816928350125409846495135918545113847103896180155072507152517672334867702665613864715153490389978088333159707300723263500548062560094032098093765521198263664825975783793410490965228851675113387345470535319933575092339442624936048518428176053719724434895595563287388650326920824012719583339043480871975340043051456742479306736078675199296111692987185624305828843332002852858355978858773909976605051899977036319665717856391699961767743617272445519782353911594840404647129597477492745662533361947767888173809537301160025181415785322232924051030935834322142766895558270256882738239178262906247609338840845907385953844740961513429896311554737106656468503115022768810873933763468345231301116168612562529452956269469635883150033764058507066314546282439765068356094020743335689433609552549476715073373352643554369919479971673062940344573903263893583527300587484962834153323419154366596110129025279351663976999532910022891428753814788058636400401202006267172422373380432118929782688882192704136336845222618794868154389444562538698972608078507917824551931736320003338689809078005775091496387266523507129742617388522364874853834521951953322606132284810662088729232980905363748544726915994271315877275302936882656961611493665626011814795841071461403431375569267557644407048024542850910229681112185389276781676006766687057866515046819079067077707245773955294357634806910633257289365337054617623426176244766588948170942462472926480485752136875706369131561100)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [84416120086069619604310258960319699001,2942693777847931297626673500294608450700970928356865792171,128624097981519265922258109448342886109845741787310,2654280067161604426718857287857,295009041476857592047622372,302339385424689578647208136300629546969878778196973920,2198831785457429230917679339873,155537363788557405020429339067459066211,1624356272192570948028753009045,3065293421117202406290024025935225674866106111748259371458,2476800167647934816234536361776819933618389012080516061642,1832367668261582994059498641869,2967213706501785519355089816197605887114506807928508832253,17038412606784647514757282522913279]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 706002206232721044652158479185994680044383461879543988377089347314245068238135455544296750869104755950508917007851628431691908852193841781756944377457707262667029095655788186010629903730129631044587628794492098523448610381477809117760970875900724702178044712721526797736874793453914979767362754766325287836985020234630090031341206311675689130585449503014555935526182868960143460245547083559803053046136276962841082823914996462789126533342862484073030732122091564875751700165689288588283679187612566850198974156083150279495179037352287163891638964345635464697641458030034965199694837126150083729413211702443745100011782137008650270184967223542118917021463134997102057086922986041156317991532014821416488079598353278044205865086237365076332949067269851627032004724289303481062820415694706315042548715788864559646254717373738240787284491094283821171408363818155219561051636187523525368171213962016274242035018462342992740235047498118480137019920906134883789171770182940899662346900909053194094809297735510584681417174512568703009187790636337189630988174956727867345888986921750863736526776031152827844533720539047343977114334403595366353214398348390315130920642811809508503504470250576745229711122857909528327528211792368099442330756472007368007409163489010015171551142067420749460322122311308902414872652532105631002752281219444512446022150298284987873763073398615192059549562478923210476111565473768445555035586811392100328339147262162169248457685975894953694235690875244373677707996668104659692216043321010641566354069504896760907739359034559805615387544696360040818705042736886921529371905912066629530594838084973748975596931323800384528976006778721247106295505628642592582775284841070710168253479037833833865802879115072239886970745902627651189507250488587895719133614823985473119720264373465624166168714348148554308001849548577732657273753389817122104895441639468693831998074441649140059077049513352211492021580026504773815887212485032086663595682079054469912410134938006591894567522377085875322943785613476467877239320162023466690114562810131019238246755330598175415059909468242676650384514275240824776212210143826100514451788752471654706925080749857003726076234430027483227480383224639031092358621734280764769111631774623538246926430942060638755439231754738945385793820456119361375304502668550763597498814922919753844485690942323242444544918090622603244272164333498393533110265187788260106083567582182334549464510865381449443984176235241565556927274165336697326635839976374410381967665503724024662407543841895857385632776781238612601696811836174268228222739434923745474862860038363052458638413561372413795791357520654230930451130868440973735159659579071066291780239238693665817176362969515897959316263408795966294131925557102027008612857395025627918156603901563564664086520)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [1339496299578436233903888876517266375563803,302339385424689573329971634607307628627867381055019623,696982702843496172789981111226475985132189,85080896402647935396644543494500571807,302343770464835792997379897260520858603172797713144617,473909547856602555566316330,649551618319310401097840650205303678370567949998545721,362208704406956240155650582614620706442054364589120325,377174481173224686038056315301635444563331113829194659,374181325819970996861575168764232496939075763981179846,10883961594386545200671010127897195249895693267,38874410229083011891181971106650873895893056189656346311119268278975421399,10680929360590592322538313314421023301409649379101098894174003980368721600431153138297472436067327]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 1202627817091859118571496319525487749543220783317393315304455973843888231086120167989506578677712862834239371734898583975315796268044898782633679749458911500255821156794464769680097011118551648896120899789873581448807510420508778343698728567806127822598994630145539314090292775634257525368740402660245107788547411446419859797084649081247846090584772480306419839540899974063480212091855083895907911779013179945221952967051380751122610406544763817165316427362623559294641213306530849382063337514569458062870896739370996599006861251332525789354159159815813007923210913161552113178636372091032154296423567183816384164338059938689256021524058366704452889758926542348739699978309124455663350659180193011442126731592967439016105153709706255588912354763697110337181872026201308414827443480623996975063482654198118537721318340430851523619624087074718951190467774842640431516802800882309757518795778658605542934111036420890234947445060586968322653228501203446619269832775325812253053484808247901005484968231179805518675021122188068346879070835157873658495880754238402618642997410527518207603920141005681841511699251511454967243939070388661446280205305769961810816590097531673972014323544988393330081852842089155079080672902670709783780495888074604882124610379839734554364231721609915171258283582160445241109189019372991437532861722626575076867187513872093953063917631722807399522844853128629008944798946823882847371553442984906436758507547418781562609858977377531973192727527406783128361066847773631699493342133453988814367431153122996060711350952235230985454750654872994997809684253319653779649047211850735926800778413243721649597935213741743123167203121181873699640812129277620139728312771471149656516585323784837500010832004961184662618071938915521796143726845163035727521234189330152048309503898087334117360929146958707237313528730951427294899302357930030534904114445459940659412799415194095774968663358970771360599442665395714356244667687394636251665412326028666108083943284338114374918862082170979283051060285901477437650906517109207620316379992291412575449300985396418973986189168439300011979397137839470604782149032768116643607175444284034905274363047818965687662968201214595308207279845680768458649460459622271240905504608504148885213172799936851797037357215826743266129392022967297633390253684324647780651276779231675086294064271348860791798717218612478784898264686399016983086344457538663843563908982270059509515006606640076514701153123509781213475810668815822073750885138758499384165818449039672435648400073797414871751660748164427592738357697168731325690649671119663006544909066766388285060926402844882038609643530844703343999446755493536435607861978783237445113093015310088775854117049498544349174173399659862971220664123246355805695002121681608542236753595656995646227398064862969958080633238)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [36906663259849801431851588864043907157032979323965,309521022099574049157307455,2535569610030743232707168853056,3289325788390779390254415303616264755290012347466003138668655484001346,85080733895791564791943529023392472136,4129919104789538490809800612938,377174481708507907012136839188511210331285541471312982,227305209928726561501764772,51426627534062784413029257521949417524440136051103740780272807,302343770464835792998029003696107575138761109385174187,696982703330798934589404045295049543507116,28558900518836120690606541483465948,113091575288359527162880269664652109176139892630428133479875450793644289088740,1685195795448827501485276591773068176100305874703652879177311758769388,17485831457453972450785519589814926806571310355,33507798554974428073376466390965524,10142403245063246333712832389963093,6277475916712500734832651647482866235315830108539687722470,4511969211694601488585620856096525054726487696694464404970,302804980373340381998209841789249670158542417996910237756315590135,295005056475738919154769400,10304702164988674459927425531796986,10520321574883419276034284190790888267075650311331389660671]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 14606335632082889158786196956128708196607710768039337262138982174141117711088829845206002112283678298555076917575339159259739407061198418625468688517355519219452056689950209348732017881415305388343417770471170676050667796015583936305840882524329562531011702894970396755031419092504287663222042635748712882604174267006145788985135517722975199783212821286178167212248881102829071441937065808862452236117141436048550396151636437035666540255520491931654503068638195682608380789270204947007727064987767861994647117634971849443215339812943809181932317010966778475546812116334445391253000101041017253569664982949736404644262531127035499588710568880999906051988583066819917858797132585926364464006268988769974554084194900850422853198989414905962092159211179054597747511463078033427282960356564007437888639468343837107116368622832575587404500626750542831032431104762510584254196126255972166195371137482527431974213869155541043654727070894849384768438939124566635776192022539386657479097937311841499302560026936105854046063884238838455734979629112047361682002579243809350068574291219935296509627324153617370872520780757830546510557898659872366657738742330496957356254329483808857107754468098835130367877574535475298900146134601817177057738709873615059153509887078075807589440944223144590054562340220823131977724416196964250584748263922146907777729441249331005657326367150141291286076875325507948015389482035133792315313096239726096852227628887240632300834118310705389571274844271183528317133380078971875768865868046312999381367712861596984857286451052151293247393832331744450564956035607121614400736686167693407602808546940706634939747236902979998417652483576620011489893334340759840981598758937712623402091852025965886068439339183287040546407318656623682947890456535739488420022279472481471299081575911739555156251890690339807513996835405932947591089422871311061433106903286514793432156904453437552078628538443577060662482589035770707402827018822998064233968745751297314023124331287168465570328949911537050267379875640529739261289997003602302928076777414297658567086243655122327845551327169681240794320057922773738476588448402327831129359432951061416346201449384205293205192212123687922243203005401392700187790179725665876362966976379615957589664330672761551861911600529908797549844121498279538626595676428618162606707913837485958339134258728574860212554553801775794651059119148560173233144070346853390265991990416322673178568597754638349386840966230553691681964092441055427319601195302216236712027634291275703871590124983876353371287547343344853118691164349972247890156620861210987885934674380789136699240581317263590543052544680345848801360070618064264693226664405105943256779691507423739677233745675663917259888109064756945656211001541938826654582873295932229555166499359625668880885752274074313156380592856925958511377534708692149108308456444890442102975982523122717648)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [227305210361142496621649431,36012007784290412420825,1176154114070726064132913324680281995108219,36906663259849802080958024450760442745344651354066,4512029081014119038468103379037011733045777995495872323562,79290969033118945446513751245764609176092841271275,19797771156016109693227671639187437,3138925056327248467847420269830230647035832750763166752766,374188633908085929525558226397438984655028531149496319]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 62060347032201717126523228699164519581410101150042932781305852537579457671545952964557719066553563783101726121268906192764644660270220355331823895528543734803064129154931704429646000881655031893900433618042386367701025346014426794770442768250547718797041415650408653195306603439971724041591354237426076058879843812738836269076936698985817965882148802982384962758731643966155842412159017542479136071828912972004221603816163032232339082003170607154973071514831553456635901916456769398083121769408684989161961917458599992632580138980011927234724450981113883007804781050164263815815215645873423529734627380383706790078916927587688865879164857790907894001014247035542270633349077235156567930325616163650255755908625245115942407580740791577428463247842525938656236279418789370208118228207686831488092238795758993453470199037757271122358089276326444749749503955832574278826698785215602148003749578787817732258768688552266519452443114171847216312701928591146302495575326258867697508560813328025068318256145851799066806276753525327205351595375033834116625392067264078323532460686210947186143972335313933159250438506246928454584842944243217868214974570400930279487517877879318226571820835809779498743343261681223122275915577390535630918623177257770321884448124484901913903157632885321357893463596594231769128242023430275345488675259498065531424304564265165672564640269817348415291294442383122112594628406405184585942797372334560914910131816847784591588267507000707145523545862690494078403450218685101821868929897659884626904971299797637620170207115382366963225303419047368164713110761254097938172670648544285046556710016882191625915941742988693401645477729144570442828046484458404635145945270729888607337723942422567254085796758881421977626912705245048790130174578529334970563456187590121420220733845988062240155060517076724903786803444670899512405168270936445969049380025861886130135566896221365109119567385918075129583797790396796097159912152826316262399496221951350249840436541131919581748908229773632148335236602477098236385195956744116311094411835929055012519452668477150158331173838293223357915775317537491921182425887000348349288648970723714829625280562664883945241277796635735434748308244937038417829809761883295514735359943211373527583666776508440918041269539071948118145794766413614167546277016032426367600045225806554812595576230063253271260618672648379405222083571776003649379058335763116552404337332830483277548388224727128325118702718472062969778044711412586379171717617597925093567849412354459329229381961301123256059622639842717957332190986318919285667018885559669217900036605415601178990045440395280634610450804692270598944447338619165044629559999459941077570815214675150565261360304396570128772685424280035042901396958626768163115940781469022167413049161928030614231542813823229)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [1685195793038322358376427776289099098465813175262164606812255211151363,101557443125555262396719140,2297877871588480788506247716902,261158969836807070031831081,295012731402225464567685301,12667324224241945682103595378206967505166459063,19797771156017879625717491373465795,2416724952244666249195367850188,253896265442083553451729153,295010368489570968790262018,5345955096275116910142360772721727248643017370496037576971,550784799928415985747940588197402936679688722494972322,27156273680172707111332,25475914766627096899830317935681957,22728766788543378645415,4511969211694601488583627014102847680917131997099160166828,178940502578043981342204333,2416712839667407464418580914607,2198811232538048215144958812592,5983164934214857979142810453300360110569263439253185421746,302342674338607794820191274211084927340761258622640565,2139353837859670687442161918390,18823541949264540235793133170352571,294996200885657632695411162,1725635713039023786161671731455448408381939314837524086883846581576157,17039175239502735727575826860630494,73611610590658987589143527254533824340135194320274528961627935465327054535005877909774824,521543382692756141991935568313610954444384544379915101880667487953225296297889557711799378431]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 3089737590484971429230321651680970104327682617733514869537997797999843434521016656108233507327990161768251299990070213060345781591559319484581501696681993789919550564361859152047305106962101329220053843996973790879667169526462647523812083976965433346001856786693714974874854984653579387050542312666458195884691330803372770466088756277143239601490163788993180984907672055905077412434563479863670862954304584005893983219749930525085647427147735736389290687083115602059682691261952172817650660097524957555291730601697817821628399346456229584486831184101744803513656602292871587965997965981544718432840923319789229601916971126323044342945201665091815956273503535984418463784105848586223667754888809555445526529767362425439321086395386209556378050891220664905611162868356273840347828221675852968901742701547618814178741845898216128668943305420721722895175043324562757209247683267309198929700138875257767226297410198560625324762063106713664853103800702964586135464664009283578130612657030826091725889136044390758168719788553781989286868326713567846163860446012158597858033718582376490720745430819203901721878033013850584348683917883790589427493395064944015178558626655255140803138483125128131890764001440112924210286662936835962431979604668075642145789626433049722169151091304634751151674330833626600653265469936575724876127187242819997023849574767605634864159713640658972058046383419712824435494731153936410928543434887022104672168817254433416149125582030082296925790714442773250761118282825825463036688286291828339240191169769805528010709085441885471347937860178496497459308266129713179327678801762215956273895411108161282241285398464274943849564256980593699561103189026744533630077838537506983144531392827215035705983855327962872434061007237525701978668067434627637841280563469584296026231013783949071470756721117741776585471743658208309316941300628218659854511806554416350415588202163428311580074811304762608545738252370301408037245351247810003514026957298882611132381778463846725703986481930072686148786084968209527138405431432198094364921960392787118705110060779419037230339095409194762317152071479802172963945965565442190576445527405714732523993421148118065497036117716806284748351357069970086552037906299607273440998443559959449758406919393525323946015557948377347175962079965009955989556945180619564838264973534612326155723963701910215595593497483578346858392364714514717459745076041239545134457788923783623336529358149557357039102882552490208229877660561231472144393642547517181803046492370773503785681005315257198564173035573954938818377765829856467023796460865132374042771893618509691766272157659241653321758376114058086421048980954830492933674841553315981615540911851829469604470039338515770400150550994090725858793018551873694753550172836327702864457695698143256438511339486811038475646004695793413435951771081581907823748555508149800626326590488201786390720210942782373748620448549574608)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [730366813258638758645728391752844720357537649617461774,14136488680551811445874047016289681626988181651669197324790842043417420362,362208704406956240155650612328809312391907567448023748,377174481708507907012136839188511210331296536587592389,401528424325864779250359496606368528336633533587212735915756020485,374188634086448324335552942490629026848623081462096812,3089873219090038894690583257317637934881838147881333613515,3089873219090172764497983786624977167718680419602381857747,18824235331103941692880556739224533,7846754351022790656808248813098611052102417184011353252855,10520103029961167009608935376105799057126872075231721612287]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 23068182954683483887450351002617157881700421199086221461118213647792289957569003434108779141411844089499982898723468633968661215497839378376785093004350240941991373413924071753779804119110219497126145809570833990777330290311280726566467399255706825485331287249781682749261905458229313617469472943201086688611860422672022727963823419012697256259064853702380016875989821444098801079323782283867994832913613374380206280476407524853231269680268482307614772785429690996584964747651366432018511850267842562434801067565279889588826244369269129269587575031651842111460929223548050786803192722869981755795895354232832484462409491201318603129737285415834923853645646437294346443348295774933438839542281015903405385909337594425704606968698243212680184660249095043404081807669064424186783192734389847989947248038012796220701171159643444051326940143043169349247878808219998087671036975697298844452429405364722327357889953080335558905369671456684887913070398147296381006834182206971951193548842924971272615911239939740721414594264195276256440914093616532087111551575709797620602911486315282868438445114188240510442094943331497079223406180495452220635274611918866521928241817323625575114529623143548593204224844172175004916967825098300176102488460059551512985665835060563739588637536036126305254324782086160088872598296045656629051720936392605589582251170587862258303749906113142548474324563591399449999022552177478020159522438952557990262033663681969254932589077289136046228722927904521536308471944682341622890576095865040784873147243129381405712976402719403765347880126847115603681038954204138764009221519204692842443336867123770576329019989477810082959700225337884357997941253749566782677278291702638677281779429112164646121338084227475771648476706229387944239013833706548538746244832773352916910881023613799892819029123286268587846431737604142270106715385987764888775334510306351455730170948810797054668519927068071383701274857962559900467420743777042982171014079451811541759886532117553343450073272874205178172524558656307298352280161407633796466339306617311852933182073046229274829535529963737711606695730156490480486591634262811099719543370412468043690990371143920374654380501365783422395639708208515664159488239328670921066413429448903935909665620955805614111398513448151054426059755889473027178787998321262808585665421414160730489344749480732570603528535188014496280349791351160940268748553053792980450067902949164049712603845392152898289017391681298683801573679613254607836332311045760048707969183734736087818678198120953777712287974317824556233768362490086965143199356524014583148170901070268308130347026425089951324919180670630662463970523891400811276336904294273518974790440482255814633630963648264938322045799095324623109678251306787803046575261675526885764365397661648)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [44214929737177275409625315260573816704350460241009,20771604043019327310904456863999138,36907198543070775512375475739809675122455737722124,36906663259849801837569109206940397657977635923217,44397009370880563365491662542695255592746920452271556755121430,4512044046790350023693011704245811872018131291428922778986,302340482086151798465813938969647246984401766467429837,302343770554104110000847958316682258918168791328679374,5983164931657140845496726878382855491915471177658243933684,3289468947889377661295201693721513475690721774623843768861420666938877,80753675112166974712080720858612227695724651668991]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 1371892193589455387607363846056791611679876942110607330198614078445162364296495281597177818063872325568572601291433075238568094312606040587040212996466297285276937439778606387817572316263975387243201051159611107159966301914919682595182977705760411750894617667486212713030048598451567212236547715573667607030491320383502681308969903780139967078589098850933777010847664280173940356895560630469602394160757221395373838354431186486495751685825386455110694879823637834361165633297168773418237207090336944598199680242612358579055674294774976731853383509196220675755698429552158486854535234631626825054316802975741044647985794141538399630375799700893307130269256007331999373574143337006822413698823572519254319552542826372730918582657194403580284400386209799285247843349248112602940786769700840331672510783015470429718867718540309100394629613097649709870234404649038446212647074784844777867193912000135171345936813933483358313595466131568765687713363064933805261729678287704567359664034643242816349527672361673897487900663476684817711200245475051529048557605680684043083891271007120107644389164337710150191747054639574523708260543897121852447372616667985464881541620131047666370512993048712407491059314899406172508711971183372182592358217519212783230341603868138609825666647494441184818738865369428638584110962361493814581057790257140476982274199033608815639943985383302769506399251939233697708336292147479101051256453976064515467876217208897529668548951276458489532468119976022707764767722367809801512606865618759705960264550454511160110114510456385292001012312053449898901475479969025735123405513960063421836553934442410735661012454969023832976245805552580596380907750227109714471842710326934153224104902724302399698890750467150740658592746069454087755810790208218254449177891508920691825117094467253553160576199640037069608700066808606528237946461888452402364259787639994725694394431827409933244563296795337977669419752208690214218455922232754000283576923445123193950698118345953206059200682117691708315568466515335058619662046439806174308581341463356013876291920623096004581756306401674743070742173267537418637907662590584572966553043337810650828995631574131621063623322028956953641423868085047047490198045518531841117154309750792953644858200178386794672627631588069681269627696021413240581964680444908229072330393181751670376709658689411941645281200450056921651748288446353726185887681602626946861955888110933342530654873014932431658797078372586098495255011839847328416239113596581457495187058934480581228763681096795554530649756034143135402663967326819403330239298508408360909404347223408126501621762559336263288423284784770764175955723008424976665767838647862007647028196403070139418302094154521565693536235413927584128628456196829253692310175226361951678446366614586570520580104065091513763303654173934413540366925)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5296681770657066896126380718066330176288370764252397004580,85080896363042316620231662709347739429,36906663259849801431851588864043925178028558575474,3921930668718287733072125716339,461828406732355221535450996,213351479155282403686107757792408135628,36906663259849801431851588864043889140435446589426,14136488680551811445874047016289681626987694804510439821672695102353893363,461828554846790351815927797,5352728799785711630868456305223968011137411066,115806115271088669900616311531147301370981166726592717499713481846063236573183]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 60713381254559753412682245580141079863747104181784880980142867193605635669350642122923843493015223317457538870290826637318241661422381211771896691500660414746557196558881669820407080447520334667404805162249704809609458839887526816456084862289854578903624924875951020563936202046394609998796707892243722362976317754878686054452735210638686808684694528032214355122373478119327581477658951362591177339440271165276817764943894690039358439528657636662107674611023948853418047928214666565855422088633726551566866004363692782767064773220075818740373292424386328119068444242203193011440836989568915350860326685515238635680555947452450502304138495496395344826752396156686589867447585141249954086062207406042028355822784328512449213829755608365885384931035144789732886331785839654464704946733931745235650800241724641028449795997940091580344134786506681418427532225367666467556401150607440171834511975035482090594690493045105794052038195400828377376651640212701692811443234085660673928596521345693929512594543498417142453917822199782848025091669384365115989831962823627976066063111314481426923857393059243832007478345319477624176411705525397443285565623301337270985433862909802791201878033375315578851611331542692529127813807228509784579841680841033740335050944546272113511693454222300625780710565135454736292074301749355446535427213793803664692818390454697701954507876650641217741259582344660606068738305829929536463744903173791992858062044391865700480550596566800106131857441046982356110795674530020814139078463254261699741645895936054066676057153436086768806508323825212222939146397008351940374609081356071538508250770041808962689672382602383976062862598019053764049176889593511373606737749359004901359858969178498183039988589136315301432728028418260810432174166447968584874681534251095337131600911039724806388388598869020835272953368595023785411196003031353317739136540943858944331087360596677767383483908834777045004177461265654163385775089857328852699532445095166497306578066542856896931162051955093552696315132139955470314467109484058651675483871271352384835084740952222912715264475107515885346545860471276662734458548409956585828071378820213225636627110795206494842807269115499499142558551526436725461052238638758182793984306073472364320039007025916721934224709847350132878727855443975552513215679616506883230072521628428167640403942772339904919043330407376859899296613348623452635071451599546920755326562317864171651915518380375065812863201602535169702088372049083451269447479163602566908730946508091254020106741287630732337324274120664192350905611112060237838972602505982075801243584969230176197334522739664544573664832539523144540913929061882337542610470572770767236353553287636186797195841971110884164002307211024088145403279474122285976793268215863155674550918610298748406804149520814201454597743739396163891059006269276293228)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [4505207917462133963849070906255357559477561670,4505207917462133963849070906255350962407795015,4505207917462134043085696344086968105609652552,5397330290182772877151527741769264731464853833,4505273259652194276413021940894735729768720714,4505207917462134013375135401237841508030671179,4505207917462133963849070906255368554593839438,5575736251771017862283813487950451623512697322,10927915099418367416252385873386058384947997164,941260335179215659837362008607236841491666163054079644307336883243127159833160191]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 44949544934931564126506775886313842647012657978294034302584578102495898858439079552219507110995682394009129889024285051043788980433159643582427428607736141287171052533757756615559673249248077835234903877748202361961931099762299736890688359986619947056821872838171580669607319880015725250135648085992186467762270731536394796755988579286931500329077870169170087123055857844469518300615497745694060589161406856942137698184342653191027206762544136208316466664233718855251826826457608791787441855829613130154157558126073850038339201491739335665833798962839206118276196566818574097237210447749837316092924577136234381687188007923033623436582424932331218904264923420350116771306179206718310186719189346661969521337735945768644866764627336254541749246601788205618971731711100602626991676870963392744600645301722861126906324561618557882566441713315398572269578744830940003002333023729145848685296661057811140059575418054563964031239591281928628519124564235603781623631468345058384892358457360181215052121470847247929114253920249413684197891502317537324253278565867447780617478393214973554050320018646445090452249638037120415005428867696948969323457636226756525371547316228397283495462578693446170557164261971395390528063778497163430646703723777063575969113674441101460412283293936262504060857036358021248811600947731659154068035910363616922023810439597109628932054212435619636155219051632919188704161543551065666246093761787671080635539592463790480163349931385291665266769397717968642148473297346045129078847096635101512018635361960734702557801330275412368462992117806461713990329006618895699407685726615411988159270796175712695259052439074004404981418651284352883516392205785127045689625047528576336453721488466759156829163234011414681761823862629730077153756278971725842679636484521102741752407388751898367878932325468819001294856569298523929468751671101969710186285960264716253705042583933796218663257760061808619552837665880198025637985240890434837977800476071122487386263332366095398794382674383184208511431437062564075053342399030760847767278299522433096831274979529010467596174469040865542518814610329020038375547514009039321622605876113733565369367434588043053761470806763653340707679780444563434746259235519285623875739121472397835759788369373325827165136638927048630795407113145663613183291795011095557231075075570892623919016251243832654116331008962405160445927936407158793758078888018671298370203283059570891051309312509264472164122032439537734835737295818822334233809077450304410094389098730545084423682804855242946371865685673195577942698004451008763937404209806575775398375359972298689863166494554004236826910075751593660033155909367045033561131899195952821988043667129369425743894437493837932924819456416674216342947560131637356613431462025750301985510060708016572210371822293070596460)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [549952138362076899883919788361247017593541]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 198 s45 27136 (Replay.Compact.unpack 198 27136 8929172974290943410857050515536964794130048220796428692199200886420074387328846970757879958143762903986877373541698134861110999725905674904704022743459059015124709824146984236389126828439977881533578898988419094046829166628481414653805304064166156772533606978476237505899332797185071248071557640412026563528911940898748299964225515777878094619490458672906173296578974267047431950133649933591691571861153695373323444333141426377989012450473246546657952565655463239945325915937075953616890876160077350430789420609698369479294780112626690451907350713729568649307700685182279241004960513133524431035021931223148008207445062803642286896616262395897353198951780364132215546738906131202479832002597836959907492203536677441868418635829891907461722770948404404141844878466291513058814220424815202470255870709277150500360372322949598314026340223391472494643054986326423920635282954674649233388162661292966409480945954424962967786872789517994122789899958902718595509273799638158747731987035022995329672077055892107363785797321149852552728165358214609247499857489178432088870720606063779324448038036777)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 2535320548582307622300800000000 := by
  have h := step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))) 27333
  rw [show get s46 27333 = 2535320548582307622300800000000 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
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
  have bit7 : assign z 34 = true := by
    have eq : assign z 34 = true ↔ Seen z 33 0 := cell (x:=33) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h7.mpr trivial)
  have bit8 : assign z 42 = false := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h8.mp (eq.mp u))
  have bit9 : assign z 36 = false := by
    have eq : assign z 36 = true ↔ Seen z 35 0 := cell (x:=35) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h9.mp (eq.mp u))
  have choices : ∀ i : Nat, (2535320548582307622300800000000 : Nat).testBit i → i=13 ∨ i=18 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=69 ∨ i=72 ∨ i=84 ∨ i=101 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (2535320548582307622300800000000 : Nat) < 2^k := lt_of_lt_of_le (show (2535320548582307622300800000000 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (2535320548582307622300800000000 : Nat).testBit i.val → i.val=13 ∨ i.val=18 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=69 ∨ i.val=72 ∨ i.val=84 ∨ i.val=101 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9] at ok
