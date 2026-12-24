import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151738241945607,151742536912904,327691245096969,362875617185802,433244361363467,362876690927628,433245435105293,362878838411278,433247582588943,433251877556240,332092513292305,340888606314514,393665164447763,464033908625428,340889143185429,393665701318678,464034445496343,393666775060504,464035519238169,2911758290802637288882579902490,46981746715,49129230364,62014132253,49129426974,62014328863,62014591008,278079800105610851337310241,406864673280034,406866820894755,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,402469310664759,420062570451000,3268289863133344099724308058169,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,178141555494977,204530908565570,239715280654403,204529834561604,239714206650437,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,208928955142224,244113327231057,208928418009170,244112790098003,459651433074773,490438295785558,525622667874391,490437758652504,525622130741337,455251237245018,525626425970779,490437756817500,208932176760925,490441517404254,486042933760095,552014168559712,486042931925089,490440978436194,244119770468451,244119232548964,512434434576485,525629111111782,512434433658983,525628574109800,508035313406057,525628573192298,543220759236715,244120307208300,525630184984685,521231599505518,525629647851631,525629646016624,516831405510769,31947657330,33021399155,31409672308,31408623733,33021464694,31947067511,31946543224,31945494649,33020809338,33020285051,33019236476,26577834109,26576785534,22281818239,3664450022650534889795930886272,66311590017,67385331842,65774129283,65773604996,65772556421,67385397382,66311000199,66310475912,66309427337,67384742026,67384217739,67383169164,60941766797,60940718222,56645750927,302267762492004626020765840,274910391472273,266113224183954,266113223659667,266113222611092,274909317206165,274909316681878,274909315633303,257312835670168,257312834621593,257308539654298,556419732115611,547622564827292,547622564303005,547622563254430,556418657849503,556418657325216,556418656276641,538822176313506,538822175264931,538817880297636,279308438048933,266113761120422,266113760596135,266113759547560,279307900129449,261711419117738,560817778692267,547623101763756,547623101239469,547623100190894,560817241297071,560817240772784,560817239724209,543220759761074,279309511921843,274910928015540,274910927491253,560818852565174,556420268658871,556420268134584,556420267086009,560818315169978,560818314645691,560818313597116,552017925607613,552013630640318,398064284766404,398065358508234,19797929666750622442888318721102030,25962752021862809653139989676855503,305892473645230301950415058,468440545136856,30506893365331175986269552153202908,2416735833167861125340178551006,454574999821002989960433888,468433028944102,3723878398533656513547049144551,3763492480381300689685440237800,27585315141255268490995351576252649,36011917996005155180781,28883389355891336869634975299932398,345287726633204,111413072117,102286266614,36750057930947762262266,102285611260,112484978941,696956778759917285346620280948422588240128,113558720769,99063206146,468434102685960,111950074121,102285480202,109798592779,295011403236843491831714060,111412809997,101212262719,3733781917667420008022474756416,236619865813851644096680911161841193286,32470161148251430588744,308312981921943310526550345,42789360248702305337908389752581054941246175625302612109758855,17282603826867026243898903331508629,295005647095979992025797014,696981373615926283982748220930853237166488,5223346499117135216590079530153562082870511374157430657497,250568889313218673551303019961871634911,637615539443145796234009211179630838297283755531833852,236971304111765484544889341,3723878398533872666546276143614,3723878398533872686337485443583]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 3251263689040343029423983915854644339656087983192598452503392849030013276335192467632513547198850836375343113615267413453819151582230257390588983691673913169276350265933567765934235400860962963718881335232957936445027567816293510379326696372520383114248577619601772280247311747765465080478444956391570326072854951325875651294424925334421556518304954157986857630212772611532152678974347482154938475271642468976908542576353870651179864378688343977432012754186958304658451721863176894549999800178551107636766646596101255982171223126871112177017315920959771814172693263040062838469269208488762489727691078268741829604395949557390033763179698159672446013432373898003305696860657681866625017590597837923591979735211616497952825740260143122130467395248871502957713820822369604398947064300552942350693105705667459913107830003874441744419623569797160368832265099915559440044090120324898741251735632311298082586754223778170203532427337185586270670383145174424738401607336805244877894588437464421388489379212728321867793548998787108072994927138640965442866962045506806256962777292173486842797593959846431241231632129655927750827992543913359427969803754417072679609338115115723987744734027910175131744128219381528123490389719093135325465430600565279398673928297091676794144331750206211111833907117419076747613721962592814182487708379520279589692858186246949138994759355382377697157084546890560983115112871895342532206303183683962914551678751548277669538843722666664901182530850107477370914292981519527539212454373519394749934368922586148434111417509207784633850587471238983297650955668925432541432647342118556812631709759978222788746469901516741168570964460100303794854509225989458257983603469742259140236568890635288302351226282859633611596981506225525195953566520234293333902591661373913624534682675387758326035308840316473886371449180653836286832488783603871005896749114335561888126620767279589386961565741014107743843062180237207312925679075118568203646991572322895536488333360371641956507186084513625285706026301384561275204002550164144409720169140034123538580217163973410218035439805649489696946120030408266197428876830104569044077588731517581271853331688527098812144584146007170852740589870743821695115708041937041228231644057587181250537189332033965243310659091278988955806589067972006721734356818598960956216637462493174830539075899024055585516044441876555804748926123715208423669975451509968533317520011370326546359202535678087841294027722844941948311631004748505960699929636383609053382319762865033381285087690961621941191566761507040328019479873992255054131310375002029645248632501411616647984249805272978559104441752955121673450327378500544915076514868677617798785567913440649229272094768322069663797020552749062708192742776170749057767113114677684049240543370355600680017084105505365269669316325207985029614227183237607987465162988519968069411224166613053613485440650248213267033231432479453894620428571986847683115835972961020097059615037380119127053489484813307413512171785590743643866398223751464284944752370790606821625166818627525641268781180330809058054217468507315974639341122200210368047993726142474283767961181691455322585625803021938184489261961797564212098961271517481844073283939058398191730719320114317652340547886137008480496297892252952484183184011645834103008909331073191626712318963285839363605326022105114937731178841214661268730707214963972102950822440023158654107385438541802776933078904382906802387488728428114758481929852307639901290694315432471664537573356297191369496577952693777110183890799272239893002407713311234140174267672660927755959541939812726360365836408180537109073481661432875451830781115570510901718293058976476649009163651192064131585487848496207267800166840672474284163074)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [249909873983393047769216939650610631169,2416739461273719718727813075458,3733781910583005487027845075472,42789654520779629974860058273059387779446230139319592386826780,33207976841616005435935,16771336546733791791863159814881778714424381992,2828570663971066409,112486027818,101211738667,3733781915305948501027127824940,28558900489821163078034899139007021,28558900489821163059899554081837614,3763492480381300689685441286703,110875087408,94768960049,3496085338062165424393195033138,696976719776319439693567222224401157886517,27747505070471363116819264557584951,3477194569871594040,9501211932943145582610661280288724773151707733,32470107067667943395927,30506011840789485334709264214954585,30506972598331164416485742591906398,3909597323735077471,3723985993964926163634930586209,3050483746679072898637832458850,3909592900726428268,111412286061,3773395996563080669823899800174,162183665868291610893845926274540933765,2228558062140731386156382589654,309521907741522755330183914,309521907741311623594218220,3763492480381354750475570647789,85080571636512317136627024050283909982,2972668251002508145,257530126738967899341624230,42789630000853533748487314747872082795206159958022651563185118,2468265072335000544,350531845228158011944636671636750941385454170463259115388475610100,3855294611787322357,28558900489820572764194748761084918,301055737060873274921718776,114097165305,2828570663970149370,3169355006441117659195662930939,1278169786969614904365816699641553492141605637799810047]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 8943340877733769881867384464170154775835646609804861942308662117031529959692008473215914888107402572995471661134998702334824733858308453250298802688997776261408886258351458869640742191657791006950207279174638168302802482326343527146424925308681581492765460177347941508927278935876587824345243509079669556562545941335923893831437349773776405240252853534310309819403939567552318695896852042319580928283568924025706651132948180556714566198452767841936328142092249691374291055511284544286309597341653504263651762052345118413555819789693000032958586272643783040026234164124529156800247176332146297012891966314952433532680090092471874941454022249559872376488713170312100630397734256651963479951986352172989190437467868553834029995739693218808959136564548059039230781939413716314503823536631100461796260627309172388152015332802971861652742638321668791651463661016407301827631949572918368445131916798930536950426138694662206538400904687206687361286582594277810910342657627453289665891192852171442719848002025866356436944651437771795452134281353775813498395244987062231525011514050907253860357213981783266801705841381146382662289109657901080786892429782964587521208711490556032115864568472645464358832058964493240225177735807940151277342048999188805890486369391515999546561088376917538357671841201807215951736748708300050193216087160363730901079841210866045939456408691644834262983205510849524314300884276218818097441792856289225618987415748907695635181381637667849954707401167181106625484255050251801228642029932698801530814800733983038191710262870512215503248621772170936915873608883342616701520267409321537806688533342891447122061188200003363406786152838042199486241885100999469715558045077034795512503341576980063659755046693250955746149049827137240730041740907129861103724492068019239733238671556086095404347924945736976574013035598717199265108562881064685169542927639429452635818381827395367864353211453206215436595726994792069270657667222317711248154833097418834952485123455726366171798460895751870976237989477898609806697413907615602982449196911814789004572802653448126317421521482984705953229568335830400619531457121746281927947338922955034867067139600099900165742519067002241528776077335015262164521581736898916759550922905666269042476691855150484600310703503802479213076965716703924696715108077786753747408908528032326639773965918038342744966958770588275244216862026941395407976964778565576293674571856810213053725443961520339328138886203581863587438903429662581899664040210527080235017357835167457367749738318535511348728660094656400525963482181237512084050415556581936930188112552877219737475811952191638575332467018056128838438919264471592004433410558799119411821478169987044845661037832770072060066724361387026269250653320690753756619926640766804319764459252151282525320607753505277171304973186405516662177042991957393302035089592763956387315110123966219007669154968535206359217286223175418451984240641429213181)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2416686261009979831326678324237,2179001770663443881926211048465,295012731510465797989471250,2179001770368223919152820294676,5223331529321640907885151338961037656631551920942092981379,3603145811899356292,11285489340842027240896070716863215904708170962,33207976830610420045013,567352831907033,39195907293,319167042423459685991584990,29517817253581004346591,30107896891158669956320,30108185121534821668065,30108185147923100734690,3711348765417247972,26861305980577678693605,31584104822205959607526,31584104822205691008231,27451601799733551109352,32173968282603196323049,32174472690159777060074,32174472690159508329707,353021097515452191935173868,26566410312165588341997,33649960036470056162542,43388579648772437710064,4143711926126646514,4215751927441757428,4215778316257694966,120960507811063,369939861064218611104158968,411265941476601,398071264023802,411266478347515,411265403557116,27452034198080779261181,391704363136410020340700414,391706724319651455163307263,31289353326164871091456,33650536567599693698305,33650680691583862576386,4143764709665117444,4143782303461774598,48701314078768254817544,4215848693592888586,191337842971915,472847183615244,481643276637453,468448598136078,481643813508367,472846644647184,32174977212080062010641,226526510552338,235322603574547,52243088967314674128149,508035851195670,516831944217879,516832481088792,4215875087778288922,2047375332365407694500056957029581749097756,4486062474086585629,38223563444901229499680,3763488852275532137509664199969,295012731618618168333964578,2416739460830457272853517997348,2416732202847744546635873948966,727881529562420,10883961595050997543516239848597647362413991221,27747505070471363116819277444060471,19797870205724148533510801257305404,3289510102780224353808417817903916044249761926745273523780599690106239,101211411840,111411238273,3773395991840137655824617051523,5709469936918560072515004891551619684361606546,609134273762709,101557443197612856434627990,1808427304619965539712574046363034993502370484968738094636725917036281711263552970,4060585995976298829747195680208,19798018802064361204413032713819603,123318403422882315544696279,37635699906033354151385,92082574811,4467854537908065756,20203696715578226576073568141579743,376351237688039610724512099829692238143905941473364490676133400976608360732147,763345969905319181662916976330591612372860204225795583]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 281593123894524347282322090686327775843820201221833781717270396088075731271046829417771751590546442442436394842232887196585483099759913166824431469798629069926971989842352528770351554540527309286449795012732254695983751814577123938489839020939093387200324944517535980198790107091632862019298963121237293821332405757163414704875190512653584195556199144312554443535584513569219972633028316776522207224046705795730724985393490827516378554636578482018113380893052638642903480607082516668625644444578519249492330780860475163796106302555352784629387192056277547339272665254944258689713028005873937107914622591370400845441248173857213492474831529193000824996267132993228470018498909894941641221695492894542732615205858687625860165337345287422518509313124158684768264884659434206971707057384462209688293459793801846811775565083387646169951553064646274365921296810734228846994052388764967900576200039126563165700869928054842693465064135749313949771553374671693157295219427512543169725997239040808860994920513268871322274214341025024660915421026442046251055227238018460732806676639888163125098058233905682501737341207132581015296779382644812455240157132497143437122683430330321521577823590349078304972238330454696984959126459089992908581684270324096025752559525490987419971981699784211583015535003147211230827099440734213250761774453161598713483560902280884293973917051140854095198697875930267542551935987619747051718022731546259520192911383268307137273306346835328997362622161847779526137345875995710582178193513586065544418906045506330516310356129697909756021857381384969055659313372395051857729872432123312990519572237141893600057490449000394885529848008141405125767250356999086710029675789000404349336954085531662711697287898032850808249832860702168449710612173637777408530712513463303580593704870171418360114824500076417989467422539141754352589941272097545548164196792441998860021327774940599022068812390124221301445769895593840203138009578323603426845138637184999325666024394881540032542161822648214361540034257902964676916376044515879206026891355014140414487520557441927739633843527629796135783609876436583945037175363956121990534172152022243092031854309508787083293273573827351159935869953902210807104325885818025568161898963461613217045664623147189271096453398370465637758950743828370878814080546589706987773723212759245549129167919151357950947316680598021730279347292309239319089647406269613373866453665853136636019731310651324030506236435415473249538035289591401304431947477967875916657103207785622672650672829115020231356872814060640890774397535579190969590864177391428934764787593378606290351994333704401414897857962910654557748230281411825448396315242567217049081395054982182010792926085825102952657183067940661711554526946265194638214155860238232366126820044280900487185106204149926720227515413685449120058975498964510086344029573192752567587027444438731050098681495168371741130676729421751373335600293626145105547429219806576784357269664603067817792902711936336254871756130181131728215657780908602615792356247988190822046141166709474095809345844768903654204472927551818589934269)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [32027385062549857801828,2416692306082340262381890442853,2466271571725911845520245134950,20771713129250330392972684065052321,4169522296563682141103287572131,2525698738683375951245570021030,301058098604371898172446375,2535609513438380746304740890280,1916635794394976446887844935023269713548971,301058541002038669656856237,3763492480381030438512956446388,459410703171527897864083126,3763492480381300654490598872759,15701113137996055841929145209621450079559751423,393640733710090,26417989447521752487691,1181601951116881242089172329829217628231443,49016833681428525044937697066110212779753056107430931576985443,2416744296976998177242364417892,2416750341606096250388237948773,30506893365320402961618717065877360,19554352559233979247999911381571442,36011990053599193241461,547623098324854,218002235469401622465695805461166823287,225278746261228637007821878225424618322390534703531985026724455044623085672392,3981650504696469465,275160580959274943604685319674409392091,3723982367187467326350918686684,14814636477637506306972594979526772792804279302616513090023653821588239367295753328633,401551526218289095457699071169785983634232706804005971117420320767]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 524265643831530902534334989921367526971604098273747558621873108025697421062185365320708772926142994284863160893126734395301610619184622075188513971807872115159220559166805822112821652722354400538600462840811189137123589006636322974018945959305152720023807054032393593213649612482180192865037424554852890550362429665433847577853254600149917385873702831548697308926516736740624644360151717480138731137583191395588085727649508424635364145098883589940818945062725427491242356522360449663954149979531993791447614526377020711118620984668152885944074461750902692434175940187413752391936676431642704843823888050093405582391828241530123680843114641426046039069091311241782532478016455525190045261412676310087233811910583766020022225122741337932668810946538090628644716544986238602074142130544429534232507442439378477265830578109161829801434130938349021676321555573528491118971836468232327254421385571634607065754352896456201496673968760157363567404291767745526564639344872123250429380251528968168667402198128064618896627514522940740648556752442613946785702048524059188992343976392581324437195214736689628465694688995174728578634019600388809915688898703012015751497247048558655472257689023212842835489876305549236846390713946170990403949732045879186499808598320015858083324012840410775806400326179767837661193157726512654289442809268723870151621038299005986585578345227316289277881883835323150580061633242560538939333757569428609855114486867494293950310848819715582325793836204778343596316383841220114301423025929478822595965265381739544282862305324707731460006006199156405834711658761551049654532257135743583216097737989997701667286615734114887068110340333643254625259934083081480670017670113132690851307828516587643510633560452314999542086076457919858713218912628114466407317124499576621401667218722807829861830162220461048925950686475821663465725282218424834844368964617364181695743274019018439430714260040564862725468427342795247462960153663996987560418580890447488663153204338988928317291466799355869145691138636591289386915448207773936064460623493152986557844101815865418645462859060798068060352846164693693444970960011137720024239496323877147989862680179518740826681449603643582611009176962221045845392249109221318516041355117563470341974616123563631197685148415725822557482472821641254451613771410210606220494309968429641142375867404334881159573194439311601260660923363805391346431387424320325946804067352856857266138318375433668330403877215128335528222375648178907509874152275866399832497117532216952349064601647936996735189015068922386600540272452726878954547338860084294374779669034221732062695719137575043306835078306699360531466442936019192804774746584112392841892203269091549674884275936675694700315556161552459250738593893459829443199215683851413918557873018057817778735327219127651115591350334804549526860795756062533158821796390311408954933056281582626512038946065394614970076482005244080)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [295005647258146966304593933,295005647150023187554441230,19797493833268793159431188872239120,251482546378110312668207122,2535609513437948295185249835027,272039746142385536235870230,113023686679,3496097431305398786334775842840,468448596138009,2416686261453242209024809801754,70524635696044376831553563707532552084804017625130,98526664831,1388496958548881500465190639003944322734216,49016833681428525044937697066110212779753056125445330086467883,2069121502376488532262019579972065099389237,1181601951116881242091386101238852461435197,13737890662200313272906749523541115590641064262,3723878398533872666537954482503,89527725405516081321013241647110898652064676125034,20284846161028591721209543445682554,2259616495039457495967058600247224975497598,257530126901150262483523975,22717170371062338806881139237853576,309522645683396082896181641,673537788187014927498771551448476421080965637514467731,297427631472515647007332761,8344701700634243893745798688954993207563742893276883150089941820950743401725271826353167385827802,13357427289136346014053175942745068917175164206503459127958653657934524146091387132415]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 10732948708434011418547908553196777221838516097916024425402400884163953335947398171586044874710837356175943552970694920228981031194259578333358094407819965132568475459969945909320123501530342543302876554079990338972563016383056963318194655466838060495080921010384214923268334204624858894743874017892392217872145738962181450460242869693421202042503467113644586129202357072529747901807939488306105705117445983910986979290016581618517570864134820641315186864184076277359202067205006161518294102592258836784220075263708270821131757091360790162149544636987459135227029311583855142799298355752991078636814448258391318882552321075578382196929540115252826261539333541285046209542866076696514911147795660605333762424763418560099184809921458509580216295232700200412930587186631432207077910435429353374169730075094796647504634406605877927852420827021591546343886323400364311920064318264992453825628993257692337184524727056066023137138952904384624631485458735251487843300164221556517417879699605603617232328579672292135942960476020536651177228543750685606190644290021376920126185262089361665655218789463108366394394618192675416287740760837602957800485071108923028756960760594652327613051846177412563773079357456228296151283806179377438435775713036659325864714238231314215268422444582803610109198836258216336002793134434415674298789773780552433167351278189605717891021259033886466682266512781651757185899547496113768359079792001264565228544418975396415821463593314416781586682195169217301876654283160218040213034258999013903968694107137306630574077169157194841603795389777443544419697614279153949597728451211768030774599859925912665299703041532191737876587929324643444610795586077795110453539813030036428112729652927624197992514503565012702827817728222244456876097718649768422708287589294917989868660867276589089217880972371802597659098731147764002238675653393179866985905469534533291919055708568002288129491698269320124896752692834119288495432812297765865452562483210524334013360182967045291960888276662951187270405931325126965703886451099716310467899902287403309208552420902718198005385096808109829905901791979742323350617408078369119365090994713782505783482453706782301399990264232251772982072983525795696120132541442941776153694017112594146926631022878493202935549575837521931497004830043227503531208656455068288296706878738063025614983888405517218223723259084552585272816116766401305352334493240036832940517364173188127093115755210292614659296995663330202634959263710689997393620370526765100729330200472096896862074519251006264368861835030668951065744228995837403800536616416582160597394399217648883416579962036045792841125948803513903562264987820004100086738627827689418529554258160125814898516188826926719992996170047718515887116578878668365248904558899797797922373402093015784585996973520327353601248673020464053258839084075650911819685433341)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [4233764126655846968,5223331529321640907853249704753402825864815070148609776414,297428516934245611226209055,295010370129103360006691641,3733781915305984529824146791226,2965944663624860491168884585198429549459129496254377447918780417645394,20771713134087215127826616226356051,166173703189637101787670385428721015639,309521907705489559727774552,20690533973234595540424794495196005,3249035627183524893656475405507948564365635174889281180755661244930919,2535609509748563508814213520232,890609250474858,2864634651268160363,2505892906537799543916030499693,301054999245190919690525550,114634300271,309522350427347328759077756,1808427304619965521609613606858068475629454840361864042795866124858140782418795425,20284846161032871924516318848424866,1808427304620006007606152639129035340720535621889566994593983848185107435519286214,994193424526506046459381371904389724014320585671607492043669237461254169787537476414777924607]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 365410230315440917118025320726988511415145235118611541085122354315251632244674528474126997879850226094013168495159888811623120341171658383818785479840861887095133515600182090381717483739568571751935117470595170957784011429892601332603475527678386095864975630879618385718639342758419735921728176620656905760064965911095941978952091914106046167557848285784632115256989806103722624638359835038963419875825468635987602433962583605338905665267838014734292794294207265999736635658952695563897279787146022049949956881603182959249148609938164723338525829202200797306726650715075045250655564767914420330223984929204469294922861655328412274257244157626451674390432953819289917704560037808525032849735428611955344876230143848927635047632650316629061014975935305224739884265107672214958607587976170738153985322175143107081180947275885061960716787243684896608462697962313665101100000792928905073705727260299623991345788676178464950190844902889053448878919321154829012840906708519453327298762036225879122831546860655625746814058837505995010914388012104898244341849063394889969439215016667318854736641423698652828585778506797820157648496853418588314866900289089129662598333761641089404652096370532539692386719908072890988853675519068023986949126850029599933006397310433625040267732519844799041151072097296761556719221895544688698948325756089216046710487605401433440269326656808777444593615908596149751130155921424604650906085967859701559187845795162236887323956463868161336709079757002211325118640633870838020546392227841104991594077170963603887436170003055907528231230217938309245449022375322395927667762792969096717946809081315609953444431570053133251789050396417267630843730853163264646983472063239184068409184565825917574576953527660518189639456915646601389733701966525750938002756685390882867815853372345773670935876139009437277652833539436629329250701623248160834246112796066516360010835736757105439370337176230194359232962296376617472256391587294287511895999333320216463901237980604180370435013803481506007985804539611726456206392663776560592723177531718101410802175696129191117602679303734627377009393234359888282467956378722415167726483225095731488241924614416331677665943341792202705276902828871250040469744792854826466739293521507775862629393443759768093043492265878181737024880932162088984660728316297833917572485467913557617909449855937707270391109167347861193523296253747219094497554002920505275317961202089484541897292640103851453869450640899676158284303312173277904630027199699844350274687338478261798058797771213641937659004198673189806143031056016004931295759217013792150853368489682597591793434651981094045604766668667413352650145707585827635111053003885577804515889847983806150775847989469783716945702622041122373692931510717465408104226080911316638251947097681088882617430692226588)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [115168025600,101209381889,114632465439,309517775202462680950512672,2535609512109710710468713061518,37783526058004213341328,85080409416844732296273599627350252693,112486947997,4149729772638447439435330886814,3733781919438559667069225147551,48414231881902310300906887631435053837876657286908966647438561,170161711675713076072135289223885757695,277818063226805817298431785350772956423,20771415992205140432098727211343118,396609387772739073080102390067175514978354275101481333142170705288,101211872672,3477185763846266275,14632303750568082588317498142312034599370956155164742828867650342272399416037789474303]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 44078076657127913875485948872295845318920871245010901747763111947053399307557549932141873623480039984929395491277969703244069650533675969925850065459148321025443955837413831496825279591025092209337017449477729090163038463155479568430924023228297008799161273287055554529030635887735098169128223157363134643107981311284638820679740588917980712986556631213267156654573509729779514194226179904939952859322375993317873516798923584211703363292063957971428604403497152395351667331076900712714382702996562311691208279631665407745592279335431968302404819359122511769133483193243355462031182363944830990212312491159477912873478024730603859884036318688609387265892577478887503344842077923868594902224096135606457999989862672032537761670471648538761385434434373277507734554164020331480154414707354708827222371573150244212257873555636276603351518762274231772835457567870305472066414681733257700613069787539736378478422576667405900412505226031015301077363665540778918602116838797914484178195043065678867431414329925733810397999150876248239592648641895842164103870638723860080718447456028227866509345221561153807438122721134334911430117526285668319078185337442655631210510901514291572001528337580642627012682428041576442599138104049328554915066868026308815407601609097389016923767467502537075678018881133631734723861423847853364645420489606855578360464427562336598580144679323881005648231507371467481366081174259895264110123780594486050811874931407275561662563231603863266208707128834867202658860478069865398782298967728266388899916289160265156249924694103128658278624506963476769919444840807115436338560713903475030637542596904559158336289293103064957323982107930066770226586250811051721298474102373931602537907513667426133316979666350393000410345286563354783820667238572164443600398675521139947934698237487570807146206989192731202809573470519368071117713111604004406195829868954601118885076961719280473021837954164486068049815320178807943637556685066354795950656480454486686213866672111543768985760774293490322509238332070520212169876848147285538430444376799763107058508370297870806355700348878907494287537656501656998346083310018927628871186205604445827337234963634885474552744822231957158463864927797932605361261901331155371293456406978781325031721552675800532013464713069275259843704249375273376475767388593886561053287264714377457431968406148856823171085112811981210284066340272192659579893633299956779222301721355846374272742262803054780703610727362369776542980930287554340816499358728816218058797948053689379626039714928650073688843613161241917781259688085244065783562714194510829355903309127195763707751052447737358341153364756317789618647252201198881358072972079158749490613044491259823619409883226072646784152527507050957992881562546940489439989013425315301462800063906077739992682334569553068773775476889548414645091952364318)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [20771693319789193640304440762834460,237277583079404843588110059891242180199,113021460072,102284041833,696981373615926288814909220071280999538287,309522350427347328489660016,2047375331797450693488095628601432407678652,2416724951801295813707712208575,111949291200,5909940415270564429113789352407877190235622537834279804666,696978713942792046971073328147257774087931,275167477691614204853775309866681638659,168167139277537778100984269539244154760,362053791872750504593878549368019387023019487621169330639702925289,4539912128724770794,231612120100759110435327064694234310526771138103338556685938926131800862400511]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 11923706087714374860965409010434265644034774033941529458088705606722280813920995829980467369582643204570464445576958080885396905715229396191480140115422792124830592654560605637496487345815635495517723529400898051651782633406347119835698251845215133510680778520374315344683961432604402002235818687712299674753908894614473845020102136731123987000913356152556880253742815619235384710288179736717066264689552843625587634959751321413676350774103037547142161563270635344826269033416431088711206044243011815789236442841912371005821987440319684332012626785051066460214598893267870550120801322080590415093130931597385933298932430572133035172141956505980950842713804844926892773860179677498950289795575930567061829979586754823575394977002014612593545640051430509608729922991506624205739350571448626976401247736935262286839118213039939247944410532550924420270880437003852472964334880744848634838026966025722792456859765430186154957819920363325986313438094709046130469294913086783323754684719916667750236111819728972098465605419434960414345425769362374323870910282992679819476898743996997547180284734333968491525372881511791099839908425435920624728664733402841351710944265961253580583546207845992498926069053340332442834312374030882548034869127462620302884632321156187529647548315876860753890486467715357143735972824768211985813941331240349129806326792332801193513635986553852430358099020771019841319407867546810813725577541938381492301361565833606146660939766418247377656591688305650510420418359733848704889945578809224421784000765326353192792191013906736994542261358085193267879272010897791974492471591743269561493148976395131574242459322804289141358799038040820517021447623820007999634773073379845753228698624180104518735705755930039602225133678784664996464742210428562833350612018837771930317575925277467870529550098235450942345532322303276509856792577180887411577336143638468680248683332308754547844960150540999017013264422319975840168603777241650727362631281256680842353459163578515074180600764114147404717425388409277568977295007152837693129090096309723958923577000870041368489623294504805902030135676030923694960402819676571605062088522803585373636326805426459405352721449852745928559937399346943745546468484317362412241193147780428759335049511106052570265602359206700492293120131163476390965661131403477093243042743213570992108463489186404705610067785519774499242557675928499630158001731021822971044793529226702547231775461410590882625691616242250462510585073772188112584058643165663150912092208487637352467711377564663270577201008000834697764336777179978337660732895121209407254783122636744157920254656584656532604855894217603372089559613464501352178890432444933892575643987793349396160276078951846854588884196350428787860875152592037933506561141506360733573332868279157308060835933305)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2900663432448319504,233964330687431858985564340726730334282,637609691696991284003215716284978201764482694309814435,301054408931359562184466596,1785945435263309837466267668918462792868014,20203716526246518405137327590252719,20771653708129330552812377542402252,1916613864160979947011366254238125171450068,1916571988692434345138632715137577458311383,302259202013680962824380632,308312096280054001072414993,93181613401333134115239829275640202555552254435606,1911588588438081488895001272600,2828579462211576089,2139403405146746744934171713910,376352120841972533446037749062318697063118473135008048467688983477845431492994,3621230590160052611,36750112053307322605957,2179001774795568617424694124934,309392423489837041318629628236232688139232310844609237548742025613,30506001942105612290022095569297806,3763488853161065929439659827601,231611678348548056914145419072023774162986114297626382139812036693302815826329,37044989691937404330394,82955903387,631625222361371146222838969051248666747293,92084543903,113022509472,91545837985,309522645737434884141359522,3397062224620361095051585003939,3377211657200935615718815572388,3909566521305735589,4159589762029295949455062081958,79295429557859628966097119335723319337217660690861,86177128878,3909566521306522031,94768898480,3477185772704637361,168163001349093792529460633233095827896,4323721752278639033,4558164037853520316,2535607095586705378292838965693,20528274693979708235415442967011775,28883349741810079809523764511777216,86177915330,115169993155,91546624452,3060328025496574568637892534725,631622565933907760608991022519300987167174,111948767687,101211349448,309521021829358088429117897,261157642067684695001965008,111946932689,2149306924869202491183758713311,3060299007143878265344639771104,1176144145753431295097907438469287382360550,322078112638690510083864528381247553568926168038097520077353898172129550410238,2812787166335804414872466629119]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 88928887965843020810346833251313785330799443317352709383667697625213329293172316962632887938693834056282283909495095247755928286501483797281408961267484449289957276621810278718511149273669393948466638829794865462947427842886431887472358091842984362864260483073324572862551541848408975232238068447158151696460972719986320676687197045301223343417699387469900819905875108520827228908843899568002700913142963680428950177420493589257077794484955134532881999233844104560220562849549028164019353339829675707138309110740089587440443716493633927460893240281658372652630161411189661067510870094516912576077497919685747749991629317155151928129381537208490939454306491266323918516194331153825811187549430179929034349474444585412238774285926672658745155219789121367986865168183889136694683138444853870406131760933807088547303851753186752134415572019437398099790990434592744342822082856778580490352782526046167495419360345664532453908376569675484762659431349355467692267384027025523408812999948489601926315460914813380388078100265117141518905447125952685622941115658625148153673454151222572136768608372419398957466732304650054975493040755466268588327688752500575963280131304913345368388390036059994963635953975854850061209858433989545081309321000791417693027579017324431363688924589944764366260688889658933296908449614139603434304324904779354738363760416795295600758475534719429406150153082917991045815707267326248042349434180035087436855579879447386508174032272205138177335245617991239493701177299162461186166261981145997258458235167641063514134593398048072818458195481761668073487419709271629052256076643439226206137262813319204154152436758782789627735398254899907042128796794311687482036950720436523436083434114321552866643905849559128443397232525440684189093799187706931708128492400725608430547261365932089664176305334876149520186343823230106283153202641683995477964724224908768645929307722627702245949558782484206109621629052745694421958568109031891709376735374825148589603788863664165194257622873126646464775218662901117817860136266808624867802731441719026673772420831469944725140240486381848343191783174198223626803664202529723969258724982620612133115040521745712346644113436599058507003303886734600374349448910766253085255038956715103934029504092081571800130558945996322647138436720614203656475575011854849268015416015977764346367723903641453958678812128158703808541828243649527262737287447525429208227264073758343642781585173136342964677776556430655850954199464129221220124653094682768813094310271227447840835992655987546576756456119746151314188828706931825269110795674462659350556895248893092215637274642401710055898763208081839716021514426805347325629976938699526541772832466786308978257207020497247601358623939876571031581400054817270176483853615071864015474327493008064989320831227395610969760647270482813657788524473808467384249543393879712898807740533313036733160727055657995368102154515944401500454725538753319454060936752196217460521408)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [467374118991754543454083559489157826990769399834972441024391422466,279293744178296237845062148,2505885650621626557101383459352,6081615845040383371038598973226614144078328577724930499109,2505882025614262411804075500070,1377629194592925852690858708091605994218027,228895150258443864507496392881466963496011782694555656977767307394155469480511,5296846404433568493204323799737378996062195587129178202702,23855145166767780845938246640012190395167663383421398100017440905002099287,111947719256,115708043865,14442650475251649270870194336473696,116243079777,543216461881956,268413411801764561581711973,268413411711560621195207270,305890702523649436389352039,305891440393412384771416680,413470488450011326327759467,4169536812676609585301170168429,8252261282886287276507223184809800085038670451,538817878434420,2139417920077911419181570368119,2139414284149948771611616125560,680629206267975747251247172039073990058618,2912019825740554068706831653769828015890016069532215953535901232407169,301054999245184305975665282,538809288499843,680641836124752875560683749268301346644612,102283256454,696981374102783336583550101968687838143112,3367343204000553657863777165962,2179007815440115920856705540748,4053725690921362061,18255753396360871402773919924134544,525612734587538,957900699458024567519062033086511087666439137073799838,101210301087,3060342537476908858991554863776,80426164181598482944800659010314969763,4053699314453062308,18256308046692092417754682300015272,3377255187533966189574521365162,1225163413347464398971616966073839002460851,2139419128709628192471013139126,3733769825604958437173826888375,658851137543780129513743149844033109107390,3367337156567550485514051789504,2505891693922505007149987013314,27499469378228610290712956157081006083235424584943143032369702436919190229,2466237717226872897385677890265,642530211840993306454961979872010243285724,78930054121324919837621354413115837227751898227423,152878096391655033524834200723002761953,112911037995273799295070503723747773343366512255730,309522350517476507723244275,2828601454055203572,2079929089491877701313812341494,2047364698541441415170121905175157940036344,205375542995765538274715654144714744576,112544993242351917377126909123236975873576147755777,26043881727981985266321210938630920,393664624468745,833110269578391778974583257748692143579927,528174731168527041710248818772874065486617,372358007887384040822154017,411048357058066173695501097,8252261282884745694512125211690087124576903983,2047372673909416101696358834950747172676402,3387150240349438969606266397492,4630195248981484341,5517537739324442155184104236842993138217810608328110646096,516220180421524912612189010,2525703573944166763373861184339,850133954207519232221473701397702034971698693872690022,308313424607778891958723432,1578658706054136996034843801966909673566054399906903789828043591802163127982007172,42789262097150500119826791773051450573668925233111096250213254,37164390440010002567768609148869720735762217345286434145575818,696962762638974782824964164994150900835213,27585225974511820179247453560251278,24849198840305625832787766709631827609500390589713530974024598166381929382,18255753396360871402765121683366824,2228549600396134266506838975407,115170386864,44214617548532536998367958494418294905372731024315,673538885071756865078252942532241157012266089699222469,3981650504697390022,17282197735385591222415653621638089,1600902550082625221537052410771405814825425637628949270987528338385901176924447718,17282197735385591222424451862406120,3723869932510838033847187842026,32470161256306013674012737445325503981562246312565714443857101571127788614086184671881488975784965969426634122239]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2010112923812731616727644592271635785641606275405509292605829029483625676120159587532812217231217412591329565389779430762912105836468423632985366532340618770290364685039330568654711045711215244772025189622108776836788583663963330772654953180541576766285415909418631435709134917754125094895327913026567697798617913497669193722643199076940619731742267598821707887595784354467198700912230280225998467278871262313460570251982900425934610392392777190491255370834318833099938292526464382415939206538034661747350047266165103387823329365962346999422199395507593087582039677643871576365443622162979178149806087572642184105222221208405690604237392797797402062953025689170037639878210141657119141615148864343841329017753949914590419965046444300594745515930900445521578592725740625871018586047494295759380257132596098287782958430276925944633697796583461652592172186624556929494524713294267386819101497914778851006917636008086646850681239470637945697337915061671882482122048656426103832806779949816982633492463669283800240868716020890077524380788414755933427447697970172505599101462318128598463990102086373315290468996542468334844599343111884577005273026793918627135378923992314149895871757408140945875151187273647896880678470276901669338960099578769545177350836877185601675016520830301762028862583072976721759509621041258578636747385743288955659710183511390405202271126982219374691709400591642575421049606517566585473748011382788684663299882243710108839221141239705843723640003851613658155429343626631960305655672663769934952499994215116472656634790673896686241922670603100098594767766598980037514511251219180923303262829184120076844681548187871805545060110687475850796828795334993478244113795255666249155568829779203882275014897094832395452756061331005134206556680820553120059093379045992874417308105187833332982151189398922661070274678556757496781001777986997138240466121816078445807687015316536065505233316346650714411402318167941665432550159824605040112560411374373067250610248253723895533028451345351384799074008305351418220428232242151403853075517393237630181736008453255176823285963841509897736627108354601970352346155205822288102074876070195034124283343602387696863657333865039304091375141006908894601755804800846063384639607945386851229864770890880676561743885345260767392763163173182347861220138389301226994714818624903886721312916825372673250615044780701053548512127354531024441678390660092036585750534045030755194755995018855252502039382993574115432786967651529513078965757609383758155081523121492554133453505439268961409178298325986498567243264653177318259442969722597475755030383736527668495762076401900181447943966109237283749940554285058430542119720771252644609926298421740065227380939475365712109026450055343729176905589465395406668478931702212294103717687020101043473459191980606369497167899785040843094269260862897534216189983255895987158971217779645799647035235372353409872168298023047047167524487696915109739386846564060412448866094256716139571327011522774752)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [1578645133907657439967564200179204289849898368495729914145359453810636027691574284,15744968640374217482894302666854972003862586391,116241900568,13114593690275982337408869301978765413804338156455405866951937554279018521614463935535,5296858389112950009561981892258307992474474577994323731521,553799880438115075539758743525581526124277652091708483,3733781915305984538622387299396,646599390632305072197142182776753785794395894417695826,18554916981897254793004451798469615983517803603,2912019825740627571621745066067598925755985205610842306089884766839897,85078462236196931347891602451451225182,10036511488801932605963576259385095294663402597,4159745713460026236618599179366,4149842193145743194419406185575,4110115687248740142191721063531,3367337155239348846021986362476,33588541916203553834712629387076720,9655298583894582734454872869577843,30505942512520507894589773817062516,547622561391733,85078462236202976420017857306657694838,85080733895791564201593695254730122359,30505942512520507606339600282035328,4053730104537195655,18256308063624138000538945099703434,388074043542374220093334670,9635081746327066922024047902713458559727838356,16771336546734197440055232848290257659450107032,64474698045630343616505211177727829147,64474454488311732681366376610561139868,6106150742760051676470359891590722543124451744311033341086,2525703575124884535462131934367,36601799413621196596385,295009779743183624014013602,102285092003,309522645737434879845344420,15416493375805878113242029180757157,568768215635059306869832315312070178907723317614355628,116241769645,3377206820907361338047855207599,308309292032646041167406278,393664624665799,253896560878414829542286537,43204453647691086552945014457311306954,18256308063615578206744832543532239,20771713123204816301605542233122000,1393962083753946938481796895512651570554065,9635092638687257991459280162681668856546632935,17526111601279579430322238547600619,85078462236198140273711217080625931500,696978714916476474264982386933970236351728,4110115690790947402684741461234,327668424647924,85080409288095339661941498308821918967,10385792148216774822712206363862268,15255065550300759433314986623613685945437201666,111409931525,91545707782,80425352865410923026498103261363053833,102681597018764892668892988883378876855114051233053,83083808856980756100471299484567348511,82219102154352463607275593171070841758973279479078,309522350427347328490186023,1225160094902656701037130306925262658479405,305885979526554850129716526,3763492480381246631094869959984,3763488851832684163550658045233,30505982130228542017157719531496756,7552811543808651118059153160727596360573151809982096352567,673538884848477163268113016315054440083053513666078011,479174071467806083448592376146240050177341,2535602259293131199588933608766,203564637007623472888026520004418268790023802775290029921941155495062738183531,455773889440793453876880748,309522350427347330101257581,3050424504443899282153278154094,658851136975565636971691910924628455466362,3525793482629349026009961342331,116242687356,301054408678979835053254014,4305947080325703039,113020544384,50021243569747207994394741404161753480908426383047983494473096,162181475338343851142867970945365091736,233350430457794278639740315,20528274693979708235415436524561821,15659604967093457588579049094686111,2178993308330280545306609067425,64474616915991932551652431732943758768,528176061775805911466235863845846427248054,166173702585449818063919929611138409923,1225159429233894267728608712877960985716175,308313424553731295431009745,2228553230422868340097043965405,696978715159706898119611463301403809293797,61149356139072222536005628371969385958,61149761787264295569414107316995106279,231611678348521727636024752569610573036881360230665805201824491252291559892475,168832158884061427044074326543539676671]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 939337200504634479243793105072293320453784323454525152084838032241764814165273377100839783519064187952831652098604722268713041189915912651273779512820114167027404372724388822965630596381497308176573705391318143810358620842107692288189784532803921727358746675639194772801687296910718998218433213994403353061397856015352858607737905100720385525907876319141797929919118278228351334529667813099504404901067086082080001684619923015921169783970604905877162545867669964659002479336633243044447617197195035207256260988329319295764817579285316245575671788809416764015164323512367428977774589758487703885961183083552839388632234441230230070307143876599003588344164756953001004005200404620050309085501050158433921430852621149233332295920607008396709351984460170561692366028320578288978557816426925561936187899006409285886919203055712698803999759988550047522901410721955887805416724229257355133991720582885015804896493186316367572727824910869498815318520325015455797901710592955155570867974291475088502326601254371164474394202521910798982189212960369419017498366803149659914802265694682113427877962657847260859444907819388920541698375768942624497161428951650796744771465959080179544763913026052350413737160372618036797500150389237619891249362820171420252181572220257388110825697266020097600328099168202417615876536599531092488987881583035222837592028581398974376601560784960770007774608062322012973919608876170015871026311057162462448772830665931970454665230147097016515578598061045299522878920309929582152658620031491484836417535195117987318751870198821696896038827629730491520810287935955931907331992670175318443213960357767221141080201972166566822657349125908715355279238205165091001402282078580995473728457609614029498982470799239875099072741472761317822376399163980709735703013814959959293472196350152238792373347122746323706380978218093782641089160018021165130222248378442015489055816418865263395040328864337934086802490943908321343408924049946640848408654486953511125414076320851393097605977504703370886589502805548835888355824728214440332027090544196104964021085000041035582319766862621356397448318626297432374632150658050811967618470550961915403767435123342223279857381293963294858146464515203105703732750982453294124769986394669108898284536265411662361138854674347311447064358020122956967126693706357626103508025270370885366825124109388635898701039024302244258753440009940059454155759395810832585977709760776358400656427186162132408024643241966325367129853851267093994219665970325952466905441457920399114033776874854744178236152934819361114217879020022606213662908852696866022225887080310803558458057102472947688985567301712478516438760743632795423190623640867421470156521574056503673254923755397968816987976544143787114726943210531631870277874205650507382413772057555539662209307273120900539928725223328342004593088103935204832724934927962689599808352243775515564189931643782789830143551774692165173693389317890403206719614621245792603948881816529698891070388516207856883786279194051474326004229609440826955576703359768255864991841159455296287216398789538737922543512)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [3356883641777261672922963162085064553482536761206757364568894143342086,165506411576917374084186690055894607370,2505891698054791874441326798347,115168159244,1014555826996644141514756755004835673961298348973019348067276676107183223146790080824037746295,2535602259293131225977212675704,2466273990020489103136084239993,167501226145666956591578086739691316860,5517624559100597844890418671166643060465605483472284690050,4110067324164306460788136748678,27499873920603384144374932220051057124478905378780680698526490792699504265,1014566270845324560611332536840775897329211708294906059434895198293507099720266001680500663954,1399406599839621940894335695917926161720980,90989360907224489785402387625394350658097997457053,3733733552221550857218802984606,696978715159736631650144885105955707692703,2399696919537717206709010856080794007512436844675596085085112988214960,408130330277129522549246171200316500527180788310815634286013196029,5296942204769813923716389674213213649960035224065244014337,696978713618332922894503631139159767918348,295010370147111160102135578,745377901393022927716449231198337385653635298772789048,2505891698350282099383929153337,225275653739620259529970590637983158307071878280595237395917571536233817581399,1867694761022316812593851983527176957234071861565037930388349119000325552287065952,35569466286038946719586,658849143133859179823835915022408790714214,6964426067684134071164630209905364936952168804350014400364,3050362845242548135563302152045,103778035609664949464366486879489684186047283865457,246855415556812377859345996969715989383146356731526354618087253910,18256308063615578476960810185762713,15057351516256981674198412300496996165581114290559110224816304999143492493215242004387,28558900526089675608296515823445924,28558890615315806407566541582215077,70710006754627599473759476568636826958241728706370985813518253,5223298595843566909157872650940959483878298745614125901743,153468778915926692635263486704038393017181957138369,2535573241236033216411201972166,18256347678913287934654244387071944,1125508632103991030462686182256869025419969172814440397,4070614040667678711781740521424,7476834729715045251837593325043028013882083111822022187039776350169323144241130034500115659892709,203564637128969568194587936820319017976022601255702244638789927855306083543030,5648479108685516328526286723973277416872794539402051133660257432512511]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 2786169023510469963789771891821287193227124905472664605230349269862640607737527231994595626601504049365205317615145372196414278329591447916557635138260088146606274326142999032392785982887363730617728144185300908725722428632610177356154668944325859033426036298692877831169288612664914540206433021143705017165707546836700069164346280599551465918544644548027234735333540769085996129758693662776327637804144385107740830309315240227282691706317256893150614507861537312717128063054026050538078981963841338533699463429098694917161726294225167378099463295192082380457026542918428282133062605240930968846337670239540988473219918881139508122825160051469130338437655368817073327736876160897172826494009952207819675280629427419290277523527335734388343901112980474378253026218832946005904569379057194615347424425341479741353906642788257802115166228877686897852908883350578530430738325125533739130189136547129945177667761675522520647688976567016787422802653467446913301811582703017049943258496481805264118460249598788478149354320517114732275824339130436928685674837364900444023885296333148263966181825837886574483573643697385041766040462884879907893656949194868161136955417387381554276796608194455267770871537885421669579004182590405065796339945516354193576227427028620485382811538823893918481474127524354808859448958282193775628789955764902719857827721885976272928720699605426755969705016192087138677153954078524641939059060965814398539765339780794312473253475813274884948543602763753170388728608184870913961955158150634107016020439021171840045357794971025553935856620372954601422026389224572238665833389964689752674215443262877500734681184906992144816582297637879029513704904446510739047162601992112069198825124337535068451847423128209941049880587258234087187428004624477827667621166611136488499401243126511453394672544518492468873092240136648547775042943493409302070819514729286364338512715042711222561009985464552555732839780801514834748880036825495053473161947895439600674227770018199020021179353262118817222473462043741768121081459722913300115888495801983582198033519212130329943489160019403258613249089716825963005274100932776740184627333847543199707407859555995899719802693220667986207797086621344069857358427801223452991327607770586168104679382132915643196865892829465655788836770916260706301374618660307439787323207729620570497694427620176838253808506563976922294329947776771405449167129979301829938913922512201227781441796469856860663028646087327629225107640046531066606983471538183806823994194470483641483851933757803953646797978051344876232106892367229382153261537345538652122586051071034399848175009773528879618570399946988540689467134658867691372958013584014500980291083896968227239403305886479769509596152535147906869382179614172744533408189078018837538938092145691572582672422013159775329591745016000197627687775219507739887736499106116452074733453235715940276920176278592032612)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [104450083465465749384912202761407043049217077073438663407210853101696937343928664221689870,13660761787838998919609343452366647066790137604824203581376447863874835828038368110637,5296942208058192569562072892771854515990261480788354017339,4159633288820155353187686033468,12750254322042708115978752771087908126846605565260970890448762704887397654281538906231,696978715159825771800767841024046118479992,1203380024952541197647945583918601238227069,1148890979368570627246405889747279896258692,304450485715395104205424985856656907056225218768035573385241700510,253897151210256208181930143,225275653739574183996221221417826586122339652680266874518347308006926086449342,409775834442194728584805849368274430871753090622503734747769481428,50021243560770299562226776398865040762384114313801508355451097,50021243560780530475406405939907250542880714102246056126982364,67600873695106973772102095869846329215369999460824,1881884071237157126516589373913,5517630544680553598942186921351498706784890368539407034857,310730685608537145383823851,467373315743480621723062391149999789907051941011876271216889571820,2466248598445738116050577992174,4630248034129553903,2466248599036051936410014198256,20431339713999105425174209945233851238896642477750185510427984477775342066,3855518929074498037,11419266598086192343862234309217447289505163775]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 50809179281308229601655852301429641087291403218432782730363911352464290610941938481639536223753323577799652875976802780225908571289688668585750552424140788275801993368071808753867806005653196041799057441082698251906357075985588529071472615855098111664831917580080463651190478200196865656548653898981591739228453520026097331612898482249060623525568643525291308596434342980323002143901853687803122540072485929668696303969397961506747736653793980620544797194473036477807927777387938567164151777781911566222212781668309046072810471870472558390888760039904521738504523304004264176547269781764155440848445419286628693227423095659062526299864892660030029086935942292633420395852456729994699765937724312291305386958535418966797994341726635749873578374629347266871164801067309127606782725341099390681003843073793251578401860423381466530024584727471882407219706414487910368382546491565107109115368869327125013929257885232348490509622971471371657376075581838939212722105279068097653277744712075332292199484390435025514847393934871507466093057640399970115657483118879844270076446151497518549413248007767423681757037472160654837164498324752443158069222938252271568492051391914523472555901545885954596195771369775832218274382090045877905802215997136854145684817419073198673998963212947561533246996464959137214732379824416769934515264946554885794969046570397944565266640206779929669310030797354289021151075443406918520020613965431226992935629929651805237682370059609201241503917645596631103384684709724939761498941403386404525455455413643137554450799680371803493989882613514196234840716537197914744130400878665227561440401917117656327696454375905977117785781605280476984782407860282570254161630098279775935870794216751814131364676121887252326127817843956938894805529066523249745114259421368728745717474027998736848791652066556489320748757301373852967954017096302473285619602778460706756248652146405105857483329063520326913137560340459616779558948322655362206389487996954423383438262182170904815634959392188763232778238952285948225871777013055189311055401091038248362188800265576388588227525074314819402324211440992323994371779029518862942758233543956958410263949220620868649888960049263936860416807685160930165749778699681550641721823972414579737442926868296208175811739382717066886315094286167542327701196768022400049872861536498430936130851568081211759921157930740419873859028590022386558159513809351371974290463134747358810671871177497614682016120107760668756187858846768627026616240100659360961714049062027539087497442856275723990451646649199516291300790647645161995182980427405946922095186757486974805417447122696234760013011225932545753742206393530883042709177492997494431312370297796887566138524981721253774850969304195389597495565983638837378307612545436245013512987843335320168181659695114890818471076334014013)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [203564637182889461529502244570342636767031848086647083501415003528668539136542,1176158104351267937225403544191090550909474,101209516579,33822976836914426191844317738569242124256283792498707567593837340519765100584111608239530363978824137940629072446,12750254329280486985462915376148320672295270105835111537167952718030832314002516093504,23855266499684387246725881449469565476173712432573810836453850995273116239,11106778446367742550413372968009114702829726290,4035434196688153171,2912019834781223525623658700081047388914551310289921321405403233561181,43392476933809927264312136073788873782936879039277526130764384,225276647793341525845941126436634387891298506228574918544500099894418315029099,5517630532986711757510943872825143252149206109526206065279,355466148575649112159578734542978668021865952132415825728512600716,140245480879952466342168472090707634829,1667573460429565297803874933063423235266863142813365852857402763311027110833171086,4125695326173932175,19797899898157845330518907764517522,409774026636820105779019015546113862020476342729737842306689936026,3367302095947641991225313733275,3242734684593891996,2466248598445702087253022091934,409775835202408298921850879136713105239094867901283613016517651109,4268572012277268817378808965799,18256308063624432968159386298985137,9220516915199102320636307003103454759391935595938707188489,1125520324340097137647923368559517553601906738110147345,18256308063624432968159386298985235,3723878398533872664338930379540,3723982367187467326339911822101,22717170371062338806881139238251286,3260977809439730458,78433863750121253229365445259921337115,658865094681134689894542967947734140201758,455778612383807453159631647,6646280934256806830871166693895619853062646566,309521760131561166825892694,3138904102412898656251250532858979309158784762307140004695,115708177240,261158970269176840963730265,170161387157154585189711884206973070170,2060181287704392399250813889413,23855145153597115669841344092038351948640588812093799482162571450192800751,5517630544680196787009038300557662390271913023803774086130,558584391511027,3763492480381354750471275686900,2535573240645719407059767667701,696982703573930343793219520547930279128055,745385575347375952251954957398470307669795445536074751]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 606140765193090462697621849700990904980196854407564190963236063278224986227683368680716565200609348765038962461290639912821304222822636783796648981264690682247592498663611872395468816942819494165693659654161141611151850657823742775662716680063078213694769287473897689132643380097711657010759382718684214691912106550089690458269420361978199083381354047133596505916442607308582705660451021709251448384683539447040126934766828848593840785580901693609901044184261865875591649197594931501390827831960648235799011428990377940637327034743469268924916197419859188632252779236349095139247670108645387633166974193120782346296894872606426932978249423418109730799741281012102573151197567373531122253988203306027297791872545023612151013588799741982975679473413102572986129561126121518546000136651859556440611050629630304933972415434781992994393619469791173607490255846144845481884197807139402207630416105709480505665106526241617322857383455176926904508621529499812485152580957881702437452686482220455288322607934665708642156875715637928148906968026427882750552069248059207228004023562001913045608109368620070715501272256177900668748863403239887077755570308553080445874649434545440149736469521097592044235150253161559301163856776997449411210402880521719993278681273449842599603819923296088596939044413385175672366392498410598037428615009364855199868149930135260114417797455746999597210626125245067402749575719866991975150377306533150555047463989391610569851040272120378817428744557735597352164538993372801383405024569887714294418511699798912594692993486331445970973368278532252769560511790843639214909143031951561898835126226427692527554566196224491963241207264268197908450250037756364146685879854107778839888675660492576525810146127362048387522876669952710041010058004668494334034127889506371252096574210370036750075079863593273195096859742884366009852425554054361597402185112699607969936917696369730292035887896754226835936475163036974151133960617066323199612951917954966951462382141045809094449286564710408913693630921128180828422752537679190185703645362194973847290248114988350270546958971214485137658022699211421155700711441272408465118185350953758622642355584900789220953798447130447751770451277592070171776288958115826906480470862780110119443363944807718797497734346112002509564359724061879510871320522770159250881476278632130193086206167721221841392584194768993905497183370318063445707401976041556267738613364769606544644561735688228042588174800948756948432616311018183498190493448868858285030257658232181409860536228361415039170424579912534010994612778023536028214453773221902316960589160300395378924278799830698728561875467270408264760603621219203145545961819679380558928139193867576490474247056399342801524315237223020220191532304388868477917953638264765799517081327829951669240838115239172578994907459609340522403950527537878302172350112069223187191181728610918640288214865092315337962688207602893992012102846911028)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [229723652836803212342012928,2466248598445701970702373596190,1862055270388235373560259292191,203564637007623471883567594780657082177722560195444987099012443447689421827452,128620753196453763107427412763645526889897198071166,128620753141992630986612081404247574770008783302015,43392476829037431931947731549848011723356977181264267887127937,1350402613336522243860871153350863326162307,745384844551983020987036015418909173191860624363826568,628617437096495623286990396539649522939713023818214796,2060143812922481758209747201421,76513324430,3356868832034765378644191231568054643953940830649016276141844015230366,3441161375345225119,2505848169197843091267099700641,538817876077986,24738770934961290875757133874916856279398762142951472693983054734964698587,1867711949794202208430819221887477534732811920219155706708927041166084732439047644,43391177266832100416575048054430074455416295674158314074811878,6106108834200333603862200499747366513481840137595135864304,517448143281023610044165618,4630261234711539187,3405119383649791476,14686049306118177408229581032959478,13738418830952308954814906403931992752153832951,3050435380791725033106872872440,3050432971794649077610860654073,6253339166026560654466931726576480195237189091364126109183]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 457517633306606405078519147568123040924898102843099746415271679085324400429860040678336523972574382281985762671369396012716208585649393840245575072288637935863769389513688367154020483992587417215716659332365090975181814215801417541681881444771803148102485460327288931391233164770871115797208932212915089708348667781127703477606699233573921238038545416723966769989577472120845116000568309047739775330916108745495690442413449887493836700412765949462841265195175099468247843678860116363000029980036319978662616620923196497342844435000264883421385349208086236548134716417036963383226395157956348796761238159432940965103948815125229790559994268089369009961121320887787284825906820571507145292774126091180854013769990138705825580913815137378865786971617791836202165860604922881506032808128308088976287130388640683434695716012209043467465416683333584988217626253639726687585283314322141631056770358522618201118755622697993188471788597142251678316341046314087039465086452483886139826523096713616181879338049509455365285955914427575100337717430533085754635157977934316821193573873621210329617324727659883895199706514973654834547422067964445846873667046815936525393167954538266060441019716976405495644471439529585054230992049967190624806431400611836489748016067981716494879304443258449019860268757490148397688442417747796026218111049104400739405165813783787959217376535086258857069825309451144531130750032350355947609981405794419391162311559732671367099411658206763011569468687600051027103846357883173586056675379202913501806657259730244818081012515072531841757428783031778365144032655149530969674629331543146891085586636226749543180781724473307777941128751788956090678076898724634844483076450944891674952227318989118749591260873267621365608899405070517437255825952661820347890078737651138733573218730272006165181487553125305494365261657594680614615990620540382296475398093904990812645326100070871233073738726037482022335508005357269311121730255031702279338843116402141608667647117656730327688851089911234449634583239986885677431527421925230664627363231911129470790069714106073678864197507241477255635636419159970522954186704501107809391547593178848443746476880646575229887367681595827574136385486474356275550318715415842756450149508767667814613750153006703311357548434838905986076103554419088356444643924894387477304197980086387351338221488453509304254392731893603095135588772008985247409613607796509852252077513087018714173855807934453868083495543085644723961297031634032963942534804060185368026944173675908192144673146400205773155018769051581512547818233731986660705899142341372359798113044816027108809789833905738770061222891683924049334496469090628697267229316276913996754679217908999780885406689874752871144657168146454551962601609518744824460274708528739624111803218648284110469533211171110619319331645015628953713391314302096859053026204209869340220696476892187828872861860496894)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [13114386138379360906791312753375914204903477192376977214238415414938877128168431595392,1600877214268091745747961145540948828995285231181624725259576946353476525141307327,2911978689131693006882618172355149645051686388285983781444724558540750,1600890787187324261365713048401226568931592577416672682987459528464956029220990952,916773623919718997343694539965665568631187046460318929126720821290846554341960196320727019509,682946464787890538132670611200665976645625843046883065601892691967]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 25479607610078648389275155726647934629766042527472306682595630217548213022934933638116511854762863173864811748282654244628447485843105063794725975796003084724484503218904217309630915173135494619761390280255243911751989220073213705124949780821981142674389585925868992997445913923038243625970145204585729187351895822035105038098399368071403259397563726313545036118199887809303484272318829662196486636928453073571366632414427050435329595451347267962886994503276725818861290563099620694844239324032040115596992596250528674835280310341243538441023952071104905502817642239354075496566671050760054709642638770876423048285980669511811800269145836435460426807320060243560266279499710557764861413654439441820177852639027863838302991985872787411406315357751364440394463485117131291682152844652813840818946776176896902852470768057133587198165475524133080234645362121095949933226246109784531760156778667631508275119886815781431617504100952372615380666972185725369711886901588447459489612173028007251949918797373534299180164328368800955772130342593497834636180438653925708986845570973880879142103490188324768916272441949996455073977495637888354610759286253743504421835836944976329453854964265983710600541639832666951998793305527115414297727126810938448831313837513543038341361474717730213157090680163382846565558541943579736971271993335284579452094087621852951515262893056458587358476254036651998578343008540344476690913531813073248529880638255991989613666130532345753819235578341467049002606057349280765337540578996583509155712101404678317961463798995102049820045346049600426504675670170273153615407820732423737160384093556703779410430869679277947556906716489657110254243808875309101694982203514721450168787193247451930102883188616073027824341462303230652481866803209414853003639784438835863189865163148090288148105806092040026480302386371587118639686797131203702209832144889310662904261528715663112322333876536284951640612191148212296710524833221084176102398247415613214910116637303890426826798750301362377095089645871277425779069927188679391614873731940112295201800408806056087358769367409548455361195010521516975661149282045365424161775161370233801948504468843761323566294133308871051358297466975771933270813934484764626340918644563634063697259043779210602988267022552567171895854381119246879451375660331873984958251776132890987597432783504931371574600184728761459108561954059204685153633274419563610150117545944604043869293900385326473907209242976469656914726021783601699196039727401571397301860818299753689158914079205980202584902724553559029524066444877476915486273003654358256582869637663317361010321365952272464287428384425313432289850464192545854739123553279496485130092703461710409344507090486293762707466900893550241270795209829354110190159304357678745255428093)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5296858346725075643325542398457716380270830526328368967929,696978712888096815043700384670390925537593,85080409377229438570808282338099343687,3387150241382492785279350124872,1225160758461533481169924152255654381891932,4486062470865826141,551988664086879,40378855015764081023404391254391451966710065051309249696805358,144237545560727738000702436825411236342,9679617844015858345427611099930060276382708217,4365017279858629995115769468314171371777898803007559709183]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 180410515013905866650992205332017308740505392548775274776012593690919773819387806586036798758866357246781406062858141055851971259640066762383638477190786236823648088448476952475638843765610918142412863007142019491265827439671242452149584147605556544009808647552268043888786779209903585223451606292627287541927911476529720917259520230121993390788896136509805844352489935485271206055028275448593636748721689484533890839417796432024537544894228857157147197428439553052367786350575863641116197800326249518110565803812443836952983868475442665560036730392384177736942642106920224856057082343830507349440300206126905358976719209712830605657596527431810748693208856626618607434473591279115561480070328650235700244484938882174758487297104479446529380823653652639882284474531728965034282128879549070298647404337938009983101373760125929076681242627807556739827339838483244760250531429085866946848482619075496711485519728880629358347821078323967056745768797865855519522270759160932723708630701306074518358579187772907500568649653950039354480165290378425591535707459241001541777111922766989101524625871654668213167390151545473034053646203358678031757572929888514778382942597583337484925626949049994937485793517070964572240070415062685801929941605809542898463808194332967099088074851747775712941017679189052909503315186708545272159317560655939603121527982714302740126854811761952562357285632757967225365782281366147750841098213043077826860511641768646701007376086379883357994255272435483825818235003467361473117314319816042808954095540260211103451304701260590123603585983585083373281701881390132140950490333053718125017172057053822562357901947101779931231196319354761695518972915425808676792506948947570620517958847658769875132890120056310388580411317656000642915037914222344841574663582460116370538393253198890324893413048445971971025951532241082718124748744341769608582143216798126730076013820035759355309362597628321550829462348112648318103685849222743212265968817176251224126860042481090327419864745615375563195363183039093605039187278027684155488508254978561510966732651194725985799797281541759555684292411713621705181318880439567656877573910122370543054119004194597495393221870650581180567469228102780080061975193525964407310188476593641418614951190223693609073018190472968652947992937279716293180718733304233295307592730928891613053273001172862848277909938825630794397719430850234583473366514987917423273128866134051541653238515393891717540593143652968047818315613388187260063909834536395990905309474225116760883438531149114976247958535676336515397732303566235815544787514548866627723593882030786664006336489635631717047043188600901153291569490025418742405293361414518795081854882019904041476978601280226590833686241995047808482078026291260718599808474058084539044189)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [149551131822981004829032311655056978514,1125508630542748276534700329076142948768657058819748515,3405132584231776932,553757492563748839095072626247841684468120061839848187,34399838300349620723728113476449023,272040189260608449105834752,272040189170404508719330049,2047364698541441415170712255066095569482537,205376111140952779020607747143664022319,5296858378881947866458591363090116364111615628437522395982,35274390528624593089359,2535609512109908829257280140115,4323721752277726036,195420465674736827075675179263780720657206401114503037039306787685453508293535,85080409565408419409273415886410101664,1600902549088773747597804933885770397210900447757149403967728143448498077388125117,3723878398533872664343494800318,137391190420599654524171460926016194129685206807491,3723869935315049426208776008645,2525669720331436369244125246406,85080409565408419114035370538346460109,18511746161762768426869490286668854382880584972160040711267604983451407910252657146296790091213427665891740427022069756244984,1667580698207207971092791239309936481515226996045430324990311665341851830501684223]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 110807264957857748765538148485959023853991710588586463918667476977988731226858130247498088667447097645056096166176126082819903322117343772845062220198337154359870839903527073616595579181353835548601464928272860569520850514768224859363873498993464665341558755933696374363658653562218935495642292704256820078497746152504020647677759667830729994178938917191480061603427862441192251629045752206905818099351961877822280862025115261688179008680766979270756358301176972273154102023392573774722013971928455796230727682642132123624927524235733403816734195581617984911571382841905350291749296847464025447491764676874325921025085975685631281538152930018076873998342789872447337881248183713804148870453271707660971857695002787813946212529603073144160734150846620379039497267239652898049977287191633454372023964356131110415091623573616102785789167786974523881222793373810499201505020179851912104093746323448632378538079831697611563074260075366169228879088995761367060475116993575828428203674532636829194018330104708200614200533345443566123668721864877488808172229439093197041760103357860492384680536473951069080869387599276265971104276050050227425056453941424342820893463255254963107041785490555336487720829400323573780798495530406769010525429960641151605382027043247114319332616222553472952380094356539291627367169006056311919271538111380966710836965784084621926922483952791170044494689504652414205592156795247781698304696508838928919755407866619516866806391803236332886995601447409008003083039746373165865908806764765154163842785296522132479199404169032901178056038086910524697304958194169886650131668495186655672399058229757384466828964306267329388425731882136206188688154344934154388239565698869153465425266053881833937012798626243394447192986769180592576465128015717928590314643831338598547753491861789614561651381880814031933844475504314618600941180466780148241838186477376440851953464532555696623156015690038913741534372053057006667444072869139377702942816631387428742298607911188828839912658186066003753691774082704790833308212154948555154685402478554169360355857417189546523029578370214485133902838672361158444044511885636604053945717222832301628911751146225852236367646235225708960320558212378071331996128291970648623976332446733664892987199633482152069160659213195802840444017501678461738329006904014813270867099637028355315649491410046241296237550040021731678136748333227279898506671952069755030415518708969509664271183684706057119432074655617934270315908858890577353730670836957944119573655287621137405013125891470402027462575902804923614637665569698190514822106755025948636060781030798050978493386296777967689470865033486887477329367617360323121557283815598872262082256294441457626464399859158454276200149334328314559134287450834219410976164042331472675279669339300033749467926729349289477482758956457379678517391092513094912578291592909580238721644)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [276875892503038181134447639,31878640050896728405023,16815404409903687393688016553646282997443998758,11062394778565036960462012813493161023825818784,298640689741153570307323133,272040188053505202720519426,76512670980,500940842727612975655387475453718418339078,261158970233148043407832379,3060299007143878265346250650940,168166652311554913960624999589125207364,464033369699663,10385792148216774912810595511842130,3405119387944760770,23855333891324536746637619201542240848541979179356440787951014474227791308,32470161110855148254669,3367343204000643734258934494671,195419581819832122350527832391461513305401572741811039913509016146346349082099,195421349246548923942166991122491636564596996390128623567459134293112131040767]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 558159521092374606187964856808180361062359242822964502600830154938247324990331355942442592176248332191658777330781607716089574428763921331852218489147875196766005073006717732345307638320862584585644139225856812469051859594517803736326571065064316142855240090027228944266839286751222609692024544231993058850830715260085915096869645135414301026947153724408007878353210917058468046215288585620811536299567313800977641508375971878310176361678797622590525514685182495898591019451795257713232142898626593526425716536610878542694501170221676216748082900284325534905232103700871072209007104425551972144759096311386779452938405978734788196689847029827975906690458166100619126547069822758683951146232724569937609219607923135117667217823745250366600946824157257539457861779892492384701972639485933680735814619832917820047141565774147329912873811973697636311942921812784906375518935713023928550167581965295540117839476186121262844591500739098627472052572811414946109868983551335585684821845478124403780085168393958901320816080037112196775739755547601990743935596200330689119732280962064482962461633782181048828951679231963316089629364666723548394278043522862101479777752302699869886192371400417709172683852233723816421757305310605891505022441490047071311785835902396465048249244173801163650153908764646748250362322492880870579251317752352175891371612957491434237379344381700180457144020621589457167388992471797311311958466423893259118585306742307483904007932770563857113874233694923856209074165246377555673401112032066997990706856985935435768674648846264078497566381589715144853333504473021943093459359358044056810430617066841259749435190657148588758389714769337019819613002070579679515711581739318748544183374406154996971092454837399399188559474626717639435048194031460126520354815094919783646472488281033010566383199339457628966880580325399490838570666551575131461997331612606310518303882494368061389606855023437194021440889726586588760628910190944350167818014030762995734200608186507994637026546502908130494251857108588538383015970346063236104135148425157416943401394148607863290056429267298310880015531266790741199259342945645510654194663858951301659731315433128338926836959314263547661312743479928455317979350400944364152778227322525158031629942616419329229658556071010010656359337570824840335300064769204609263407650832392543726386625927713887773259639000595761909724532573350056933733976913608638687864008122584975851104356379089229419574161717284738150144863824135049668402558534029208152414619107363010714949604728662203416250148647221497262000231088667123753026489397132745507073591152557659938222824081739538578995231206983174672576123832545726318944317065761659245380071089190961644971250615422217165681113067510279685450327539262048164782857683602280348509497021402367001199480058492307688991726505871668599246460)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [20430409455954125554624162905843557801729752224003283436305350943310001782,33945288105427861026424,3525793482629348993020049110649,305894982708768070848755353,3060342538067312797524101576346,17931789507548154728430298143438499,464033369765548,227301668694507496554772313,252578308395567444243251493329087117195,2911978689131619201627953380057435731477853913500404700140289703196591,2494046858839592949581423774350311091112288245228005768637629973313464,561154216156354476106252946145451231020851835655399172423322613692,2493906974079248561750528113978360305188659828150806618739862042490817,18256347678913287934654243311499203,305890112173789270858414026,253902021276796855387797451,20430800406449403295729358727199259276640975827567306154963780693200648145,13114386136570440944544502480092054328708782796696823283898504561769531189067686000620,7476708419059224335784789309697462700458262198331484607027827821939273875073749561301029875791867,124603051115736317051168016251306345755611787704319]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 3761949272750517619237924160937050264411062329644592119054027354264641287683332203384479567677433869720437466638953821667306668726151246330743445882670411755342067074623667118536935566248820831574883358616933107423525153902927910885415855599338185324230717749515315461776841010314693559600312441993444624173175347742596880695245408621997282751298052030811612833098544983922347027128204910506783537378736008585724702930851711556544904799638872294705442673308183456213292339772137710672988241496293210433851052440604418309777335734850075940644637101814839055419968395520316148917969147905031269094963969243848829160076864235450341266440453213403891347860989795558103993986407981687859296307883880143139998875301151408326255383835682670466156379877953348457960884486484288736532685528892908089006321552400106835528186693644068757859966691764682357042999440501268773000205119968287705941852061488783363369762878553702789982639596760465701746539247194286937253802472912038945981394427389665327052408281981913075332836883326453571370231736064902569348839814199106710224339503242823237393714849472902979710539831028337092178428374060521005201137882798371136793896990157262827132587750173317528369835991610714133329933853765235662688744159581534339673157333362306500775684660914578871489894776780142638106126097116183545501274355839276048378491822467429354836785204430994407809501151236939680534487836907697153843069878510012064531627123337201097796953802371273951213635644207549872270413268392446435400919389139572205755459594352426260170770149980908189092343129965039464453169862404494984165050731244545552551712038471596048194574322070936454087835711261912378523145023319384644964544763572151944717310641430042971536731714693396398347348101215727995854672993451475362200918514873951262507486328050666280472151962201492240613928515010892954587281581925763333783172816782850679679959303209404670487208406653905400534727558893397240531686487014260656196087488402502561988097730240757327209233901755017261970034609008263904446759986973508858682919316083363655890601808576562284734813631273303847424436724125737632482459200176026619213806136259959596050698437637623337880753328592748923792387205413675737898954888591985427895730013527304374753880888563882330446949100764522045562984601194473220253908188708140973645435586985941542161637163701573431391826599814487744363966226995793490778040101871746301622309685534515322032320780301258325538750016824499937242585407050513676361357091416541826192453324190729350873650265761936269790522230528156118567946545519881678459650301386747003175961954866988673045055874820058502755171858121303067113936416603505842847023208114941006646904203298721734631920827765187806812903298368900550132027849865250161059327830058114542448008223283639116703080076333505070495041959017932960617802632666507468366363857059391213952)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [27389041482754086839708232868120220933573940806304680037298437879540922510,5174273840196140618331341941049137205503998101,224371027826721495864064477305352601619163036724406784927634739461878165190838,308309292032635029942909113,2505885651211994240328923134147,228895150258440573296827877062092920584858508376768119851971615644178958399685,261159413819881673613490375,224371027826721495862004797310291174192949169582164614719457690998125805877552,2047288275071379202564536148503400390867263,253897593932113977211173185,2416735833904721923633762580804,2828601454055209285,168165922382542031209002784850960857414,276872497293144161027930518,213350911158652800849216742856032139679,224371027826721495862004797311022014258152888168970930954418693306221758429673,189823492438839490263202284,401549115516983574455215376619863252698864179625860485498812578303]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 2056630546452820349330100995147777981467369348736167722869077824433199421932331259270005124260557007663501868958522527977492464928482813077914122558146584041945472217619317859299183761136067287702010575306469628863571844197327896452617012385011873732110889377323995540586669648758854106764364564410735345930969469150957543597072440533968089548973883456270211136820737660587103055716209297021474681918401880918271043488374454978125355297861882418905415567756272660938564498115063587097575359994468198252887930420753593097810261202551146023775555913717771213257170813651357815502380162164568516398489653987401706716531097421615987943612543287708414368924860575953421565289157929911659377005353414594173276699223856072249673321189423065436189693989270607134830427818032162939116219745065831716500603721431743400534704011594963925737813012218879300669493289718446853314821642415354054570211661866073057911007907895127296622456668882080701653530507888520631128368540576373030570448329562859414432837317698555485646641259058403295162052836442370603139752859176884356543894088716553274970986842079490659650958390181132059064804057041125284007180382192096326245763144681741261135352794182501551845562129877794720135891015871518190883224126826367312598856120847925483588911311844510220681934046991673156555074356671417495789905806951424034408896483252445112025133192232958226868041773217014119208104385100991236875071558918368469702895214822835013647037679540810036691386731455986881447574918377011360142274152000275833557605978601301574196419522767417912575791010923200003463714138829790943382597289873216350704175116130037386853288242023929267675851163813667482252319073263264074058392426383983835155565983694352570090241078112557082872958723380484497405041122946327057892621186041696239038480398088130017509418498865544893669458090273676490414335530377644691267986314303191973976799158495936493791223987160907282812060553398356967104618281007695027407620086784947788761373542086028112701551452578415164329578757558896686438150780245122030736377060238181887488497446216425880055966726558289558242206141386816808299258320377475829685030710885818613825192583159004131596880678899861334762682538547273295046855734763559948088047216477698170701193796335291318124740106987203919484227097325088796344904866390490020652694383396572767107554302823358642636099987975519049601646507654838470390336017508694914920547836366552827679648382492555137151857957935547414759626837388078100969610005881908399339968827677234639893784306245186645266582486818452943497685032507225748952432410251765602404730072659151461390278979131009120554803068863277366708799531909559921670351915416699474664074265662630040396187694094927870047059560311224722495536780717794663355055223503949412018038848675370760816348897769861425706691235628068670156)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [631625224633317973171051116414000811096608,3343388852875254732195124361436127337905828338737203674552522116348660,4630248007016659701,2911978689131717281342568796944370665687591533288156299444109453736749,13114386139277360010716490095965459064507325420170009993356665125883201966140899375924,13114504739332270661014507492728021482144729775310931308181831512480504986900113832780,195422674233567783985284485101292362094527728089362735629913165834851486710615,1014551350237398680929899049383185593792213411400843996118795403607686627414104697110031154026,2493906974079248567737569705136099220186800456016857433698655828884334,90988468833847101143707278488983715768311023811444,169103561370867613518520022436894151108507189138071149158407737327478929707850542845934588,10884026937242680429042652199874438455802084351]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 207701057370612692193439074125197840729938978363260825698738787455802988290672071036897643871206029659530277290520830398895145984816838868168262325467779934683630841779432607786319617193607328966460713243784088323063550439550659203448931497555497524608103080844139962315702500076828189105393269423790283036903916983181411004984087024112802892400909871237972435173957611036899294242029026942393504830119942771723119976659273544490476776242926446385259246676705514479319935880916225254891381670252116704282603055052774633649483936166451632850043739236304185932716914359399776567750514085771588650793999885534235111370789599848656493222882447641831857769491705077082404161896978955010791657707380480314065388959945493349251563111089201624429288586574769619774106034863525721597138752200470551189848424777574013668464886341180387513403352056288928329927006533247852076625806321452176103549726369308091780199177725402257244914839391268555888775103550501386626556982028341536118567278709090471253734776433216505230108908742071418798666677843876593510054095670524735687110107144884182133222361138411178518340812470084185530870192905793213093831295308743015726398735444042624068592478062707770524081432213685350755015442918518119502370793961605633846434470500675871402521225793759047255195694870961518969334016342120640114774179370046572818501514894539023506295097156104046158939142726995104931616415937757754443910925538905177745214743804364112533668872140636701860878878322320399801693478309800938531616696862572005295876020151670246294611607378805268531200979870752604370387866904533785418522223397319707459829042783035678057371757951737608668455040666389901010672806377303581866793373201877826217153134089196283414762851581854628930585284376703326450446751606089678536160290001330011669271229747666810862199863116359455835555101543385076924735893393354098070075772225791278993307273123603160089224428794444905485698523435328896386854335285124856460408836466887924540525054250064801067218760910718935136727883609333539390823094319403610008517240531607495770736807719554387555425973977584997180052025957219069975963074376464417764968496375100471090600443580031737369931359611002329072138917927839039322797590633725718164642079277167162163198564325325945157437192899424490126958119804124785149075141513702277941473269454403712572057807193496676314150588067695742685133943293988255717064095235881731360751938244027146506512254806472747031584171637109258997467608850931480773230625704524853052968602639129818192156135882381654246345486677740306287342542444306011308324293274005882521577115217056761131513426495720472506110433582521124720357362401887123444589100877166612721255911788123839495652965081486277611191147047885584777462819874953263019702114328232583427165184306427302043992716)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [301049833021617679476112524,355466148575397656414490645693134374822430342172686895674445446302,80427705743796209186721612236208454815,3065353287147984476589016556960155513324088758784483540264,4630230441943579945,3763492480381300654496773193002,23854929426304346482866063959769394566505584319831245747436370509229636923,2525669720921750189614031715644,195419581819840349873240872648303892750739951918434679479480527693067254414661,1377625204962054981138424988636404317830480,9858089164411542059226198778671796567923637592,3477194569871605081,2020546654265352713611666865499,17850659854619059009275737274334556,3981527350535798109,146892432085930503468685570847589285224,94768250236,1377625204962054981138424988647400507850117,7209771152637936411550755568265312344906319314099102827641349726604287344862247685772494036450779,189823492438839490263203294,2965949602749708696993255009522294274083343848828271454676724168179192,469980203374050115545602713439127745623586449039048191]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 156087741236628987528646637571369942088297030272762795905726653532957264046689099164882008544259344814083536984527516033952486569243337432860332120692316935601405773811154353987598890594745435633889689220259168772562533462074346618369091629293734208683903275690129183498332442529050551773646428043459285501536973988684528507052140173821548834551296067276301221418469763544003471660487972992958296828173426721613569247922624335952841184984255183458628133848320410573251270202853395780693895860705963071867935136579661980704950705657340142677446948566047417817214947846687508865585613293291181476903128176871377260848269572100165626142761134336262811379628608429081244309280046593682290417285770895184408040821501903359227423641754005198577500662503482830241798419050345487044914974245563313725087981583223899799234921520474630571890156496685882441488907981785715668309570414789429539175304462220462276745380222340701377690221632704787903996997029662618389166176671758046484544234992568757020290542573695993991634457070565661022840978179817820575413168106886419265081022579766706262943176367888808848715692283829659697979468183073720610388992238861901780119967124917171557130555486171327710171984201155567485584556118617140777995765182826501768698709247164101533291417534907933044881718445581631305356069616858850465410040139261742991115126531967259021023978903800275414059741555798714678942274348108082656668943035111690332192625044487271873625252323815425325701632000785254707564080204986035525740099042207639311888083569902038702076036711057866085160730717724935702546254005037821514880953971123643691866100499054526052357039000670306942834202143262893637154665565403167595990942601814141719799990833513086876338253282486372191107364649464405423440384794875372430760925019375334592383307410287831168356724400595302921930112374136658708156596037531403023542194234838441217572491159769104395676908435967650127141005759493260517404737114379683961822069948864871804799768739514410441502411645325533272832566616143238938832571215878323689736758296104456004640572339682722575973181103237982555140105515674796076770615243661273940265309563150249271320001683768797003435258313126552595879876816054673719103176187702695547812903759259134941987708751211000911017572539244914712889171924123765780608797771226741984652372056083365321342085995933319051315470255607426117643164945305056239259871744485133730807292310620635068331877539885828882517368231709217084585912279815760111418945897928890160176959629305688635194570713849532522633278150809416199759543293574445711736423252861166026834126219919249502323665199634431967747767869914782638245570907988000415462225560529804194207362410443559425898792843732410096080951327154673851365431438457785240780653681667432984348240429908719595650835156421103148952206751256569241058075337476949042123114707219587923223028878558376589138833)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [541818489569212424795082836063683639720634992314564254,408128522079498868676162641776871012927957560881006303529117335252,85080734143377154207030551772196126461,43391863839770221730284502648087692239066203878497418662297353,305894244658814945802501899,2535592586410618537690994753292,3733767402735228284338795331342,276875892503018377040215824,2069121502376488532259658396730630276267793,189425375231147869802389764286326652695,696978714916545807370400921198742957768474,10223433859156518355135774653366044,460778438650219344449923171479443102980492245778986971917988314910,3723878398533908695342758248223,308313424697861878548545312,2535607095586705494855033208610,4594091676042870563,2069142770024421090913625362110526580735780,275160580959274943605189786606227832614,85080734133502650473727616095751126825,27666474501114692461457323891506993,3369037809536089906,2179001774795568617424693641011,9817686608908242480069699531587384,20528274693987530789730627412213564,295011108088938316237160254,309518217924320462598324032,170161711527160271948743985524848082755,3909592909584809796,4125765703511392069,24989127030200700483504968248901447,152007544974743516958309778583180425947716474683214,32470161148255189778256,37783490024808610938706,4053593749522497363,4053593714894323540,3763492480381300687475947519830,30830500685096632955806379701878616,295011108088938300935815006,151276125068387895212793341085016255444863584649081,33798488866542830010239,16771385549389606205713556529441638531110551426,137392037848919196018428872005521506458925913653125,85080734133506275479650433580506333071,10884026937243248534600095947478644943449505681,12549856910423654278839740434754568031949341802007278817124883534397409608066135060720813867417550,10884026937243248534613395312752691284942176208,19960208737324494452344765805182931,9318321265368873911149021615724841558600435135439221637085,2387020436816935488611519840223,119371237707656866954278324193815644475013499250362159298869825841962344112594787280240620,291385068013400438760292333,24339961226686310250395827815464942,16770857370669050256147540917086097514274013167,3367337155829698741366789128176,37635573774458804387826,169497097727333383856858756505645367286,37635663831053085720567,20771713134087215055784415351226362,27748544965491805048157392490774524,302259497341747723753046013,2525686645587860542718843338751]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 37279690011986370913833853152622905766584449756036680328072469821578992176566245750372911680536818318699026042263755002054444253501285829234367838727305003024886345059950068011190477171970554918189284096216116231468222597786667130233208058157653489340963926997529850135861043530424836384678243345511687942463621169054871566814152809475264944122488678573808908931765286288190915816323190673988631542417224783015187480220265700493103505098273090804473156730594604929498653535081750649546176401198164737442952524217344295664186507624836176563938705628806598693389830991443213696949054573538673149316414722608404849690228239320934526964193119930348691479073696429588602516041886934393455201586906674083257189262098151266709626466784822409703164101482742251313945757944727767030069438793102745907145160279347290966647890587402536081057698037273239428097373493585629928769362943284530171101526515200560502843628741456368029661467158676234686272698100798744392925624126520572825854389654920878449724893222633535988207725411807458622778642507198695918431860928142853129111338069274344244260549676120951611187789802339321646541269260807052631868940033063853401008661444560729583931529602901234629666205002233688875402911516999641178413291230276803408926391815056642957400847219455579775590415795805806407532977196577047159346738222600360988484102419433950318078358997723001600203090219349564432758576581526894735392575056625663185068634857119295879334883711541345988941120168695899908449738482017709020871945203021138655037755681188936996942671168293020451681515646505007071625891988477789172327163384577282582865971801077997429622577624388204609760986793822941682611484487792611932619404829039602364905224004819481991942216845657209729099957389144463201473298581072176920789530611342848704526801842692434637826078320441562902198385657491875141185321486057771261872800934448716876859088733193968173741661283443579410742286379433654257419350342186785522215826988943556189689522923466138119169773026419425593226880918338049840927364883738721180882756241942469727841136521724241568603075386476862552076266357350320390942289929378940211729013605100098576690680887304489447952518334777800006212395969492749684589310105063064341930850609062199128576149579110762243608481452832563715222072509938939145180193102366464388001197117563463600348047732603650748621457944113520721132824616232151832165124028504039435605611078412081359196643413490508936297728829575324327043087645849500067838509940744767377450162969807631326481548669820657548834020391531256797376329630316132144405298913014532783834933892371104322242888583684802880186829625582077726235516112234883004531503177906401085607406355641448720159104437669406271453469450656183604418473140402950027854964621581473390903754712291312540252763954292985864630711720769440539802961366177129286268321168951073810064017845728836348301378207489331296163883363400995792415190857058693044237278108878468886465087590258874727031579877373)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [37340551996411657502754,301058541002001273374523454,3179184777706134175467579654207,58490900147502390790198005455852814403,3723869934872273547238477414480,128159419940173977735020633,3367308141019678125708655870042,114096783451,2436534410725430145578361471068,28558890615315806407443396011278429,864220971417695,1377620552744614915936003632091007737118817,472846642593890,225993748123297664182642430146966601829,4269801720039981159,4558164054496526440,4486062439458422889,15165900697084577683212991300057834766845231214,22717170354137377332263135310561392,22717170371062338806881139238256753,696978715322035523773821349377396588560503,115706871928,3387157494051966750919270121593,3152895787706761339,112546777481662147083346864021991273999884108841087,691534195341860557127450378257168260022402,302259497341747719458078851,58441194949686898081926,512428528091273,2535609513438380744113234329741,35274372424054317793422,35274372443847674577039,33588581533914097254983533853294737,28558900526089675608296530587435154,5397422866262004092265109251983708565042512019,696973397598874832533676277728827463975061,5709606073129982796475721409966271971029729430,85080409446566175637804836508893462679,4594223630059454617,766340221563206817309468222838871306996746865517510810,3387150244924393752633693913244,308311653612226236653715613,19797890041791246993900453969019040,2047288275395967057894539212131096501960877,43391863576371819670122843328165652202470745301041665424933038,3723995678507222218809292898484,3723877190198438995841274101941,3733781919438559667073520124088,5517621559733148556759698901560651355114733042144471761088,85080409416835059856608916077070041281,2535609513438380717723344650434,249914742197525363140272459833973424337,29856974738307892383735692444319954,221658144964200915928035639619998942502630722160552031150848638288350369169809,27057879023950307120025747931051396003130424605376916130765439945673359783,16771494437746525994705351590124802179783541173,16816095914856094476507806743348192976239477182,14875226304894844135711369487881794598443672311677838687564884933880988014966234038770,696981374102783347463882910898697907356150,5608287663891075798923027505068660847673502716817827677432155422376447]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 290843131893462271180566544690825937316687789776938486104863899562589763030889645250187019328848363463416406846172282027991131300377072805823296255645367733077136685345559066356241441904265353298175923635063671497389709127555207708838673050552695485505866570278908639884038164093476737226105845735839040354402366669171754594123132790074493055827057415060655348115836954894770807834675242552852191600191813155163176895221040311838035548159232638859352678224425685606830781953340302518696887258338601414507233626396607879245197559185529074446039894302312245869117251188311263072992896886829174989814145374546321841413651301526421211651242081404121637697249724283042123550501082892812975357376700170191318050712002642846518581457372802264504095374979045031705245203726252784725233440275663220298160299762516366844619678672266199749086825968466009992836529739224271061566945938033054707522990865597564702169881599664069874247436943187173841014555461534444445718418154667837912811041880542557291232093225283529485421952569179452744781069432022368494061380945850087549998486209916761671489257751297811724359228594227523026568256932099315361738930934117913069055968019531007599092512465531117196289618525917365406593420943852764888109059060125063721264063913611073790757893025415935782514105723204834040023963290467402200144042108113617239306443124023840917569057123323489373246153576734105591166969284309048492069720413765332584712349048641442859879829023277297238167647025049584244653220434438952184789362437505575481505369436220481849148273347686856934963501220153783793984968047690703379709594245828982550884874135500647896640289590704846235948653853534348328072171740616115268183716144558735827477839281847549523356806607463065006090019372985011688796867352652915417987005208730293654620950759872799629594412023791463427976740297926222491334242779142528890687824175871034299301719607024069371454018539844854403523646326771125375949808302570263065109772667101091085794061678980857543871559232628477516197417500845145715972311367063880736918857404743496675033512305248643208828128430911112785413509678778849903154716593804241611019056024773866199323457403507023334863463870085642895327220435451198907450726613293482330386118741243564617979929283026770498317952883678041267018065930437955118135587999123584352772430660165970743586330812081647689035645306145966106153299734585830380825765259066020989044824195616958378987740682825845786058198625388170540043310029037795809395214633341345843218826983530533459727163367705023792025167652419426600850959950903108179004346144901500670110007601553292201030181514136694842735375698790184189335238124669796928804802609247346329641375017176951373204854005357442742605157752045532975868480312640169234210410036045347372946616313580757695147705977544692233512967792989535830163379508233775769223815409675653813475857025315932844253684204572580220798495400473100071439548485450870748259763131926950439293463851725377)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [18256347675286510475810356862960329,5397411971243194900738650048891019547103511253,5397411969249352907061276239535308956682994390,403193816899512814280944425179952458576671388153917955745931215582,3050428136091370625695795004213,811318243473650799548487119374744941151041,502932032605588156948693826,85080409278156758284847949072724280132,85080409446555289696609179166680171333,2525689064472805861821340205895,696981374021653717518251031100181190558566,2535609509748563508813944898407,11374605215990840502780539647811508465249698665,85080734133502651802055275002784924523,3302963748643901139792944420316563751079070266333808961352724979794942,4159633284097176301593143821311]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 68217490349538907687085233516316262827328383563443728598066106423191641030519493505582966147850260598449394305875024649977931440127822780694644586075590798353951855845369759843310974758741361198718808718168267268752790293517309165577936760841265578688586094911368300033420742254495824839281142527541224391942859797856764190578109451192355211051373529167505608434465269339456011420507017763089105003176041460453591154393138958926864201395060358846958734959473860399310258184875164508378781486827020979275449172576882835335073886495137092879337970655462176968509714641819096689036486732195524896026842449307508444523652436527403220735918426870492135867945756516796253772693756940767539782799863477268762327369668742426301931653117778503147264437559610435031635254607872870116214431594652475267117298534590772939402758480876793590364201693295401058859240483368444343902922554314993476873122551279087444412117745681844778509455469137617311911356223541849965900929776960565888312106132682006312990995412752875877668480046670662658765271606489727435540939741489323077739535586833312185555060437414844393374204575123523031281368422258545593955292679492655425187405653377863193659235514974934032092730984522947030154741961127223170757308441607673074559655074754275466239585981799658166449717872418118195989692557351752135474603539781265492001463182874952385501088258030105527802398636721752946635808492937750698127234675303192687184320448819129069224058906196288248783007621428324198588580102942610338073425569295815734178428305258884848767824647907498901433056641631149803015793689523017590124265304815012569139086787937909990881356105578543834292771397976775811925803459404058230230796529933936015236565120194982728932024442929757701654376153748194264414440450088301547283319226046407424663860622301392977008322396731892544275515954178685403339929604909753849487571510396626006811468521156023879273476441209604388800369960733223105576850002729508371403899455917977943790652497662626644635881207580295904922759557007151688608026307790531611418566047396771970543665918381765438658566029893997765762933889801558909696647009676111050678177082440510262448548729148549602845274520311519631062529565362751428020854489687225001746508274207906096252520685415159274590321152831170955722649838195530962507229130181081729208711746853367831602789266156814702939728460198917477594192401856839862041176011843957668946459458095334541521977366179091965389657472631845120021834736171990198552672333392392281964527249253417105393419425478383955391583910276531481910318407933958380015347013970654808744874986607417365865170434580511572246773943072135254927519668715616797553856314957860791464031852440471433816888305314012252459353062823279800781336076834682366157561412536989845915979005899929130161067188960040162180900)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [49217995226988381981564946964689906014828788458364663822173306,548798985469971783989798106133411140562356244832496082161695932164759922341690166770177161138822734824616,120903798879048162997322924,151279871043618473493724145106590477321612292146355,85080409327713050205361769213288137910,2290135064251514722112862451877706679494582999075637436280800042895174321643603184,15482517843998119363170944780521945962506565760065786328254388498454150131711364973842,2535609513438380735317409580321,6253339166026560638129387751669825757992651817328377742714,169497097707537227839052557058704065977,51227354433116865670104215202167027287220359852714213427791323,6277859092852466849248583525985505798355584898195837175269,37783526058004209190374,127330231038766566620323979846443648847268186626861270343745953569098804500003635623249403,763345968968568089974012751026974354206827351789946367]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 91003396127437156094622476069477204103118428458237795746769771094813572248491377599059189230056790286646940283314739439058589824254330134387049113586906604949266550300612204265189505610336768019110446522141321377741865897255086130761254210451877483799527185073105301899282234434363827085559890666939719890732674613789861155238171117669494124839941353951975512819644799431354046800152517002219550727884806925544462263940857481959531790465709924287903274769404035644783371413385792173711465888872208725269919959915114192977810594459404695292835279318622590904743684679196625718965955504239759049319829670123170467790907326416995993681319534926284485924067082402317884425347837802633019459654671997926039857583155501288485310647699856882169336598072680125940939456411570183174394735322944907576756007986766832684723364494679652751172651877791649310772248615487281024166384310437500015891624720053920435461604794423274231821345005772382258397735353946687172536975052390471448549479129401464582377992458675084491938381559738570516364473733323161916355125823952265662411845964943061374420678196801883593877725503326751735208897701646415820658887907172323565433516446372838191694820183664446058737317501559081680792687837045065807687135370243312345599777700366805733188449278247178454565631714889315745676522779173493296744318061371808718255025802487443522773617207601739239216468071386021234272012033284707864292463689677715530482265552980455428624263285111177473766476979861507984862629796543198943331511126865000074119160607548939395991297891520065079808026226266994929015686130519184614750454690710965287661721782977857744005619248719464159627867149568252275783892348092777604826319385950852947799530394807662617055019148635502119065565619937534922435289431916067309076132421116951969581938566735103789195973970922814925108040225770908525241230477215823989158913989953832875321445682897120848302061556508737128246632623236220710508990120440549145679265253067186694594188827707245419966668949602258355763859794536809139030097101051474152662146862497536681973631784878601201999583647545314961878827968307930116605409264310488750756323103822018434089501176629898351730912012900899017817463728224270076848668241459381288867001728770687188200611867689771806727628963257701665109077214300765558982139793991089076340648489713684799156050803893806217504568913183325959949411422515912787112256901088040317609686885755413460728670517067115669651534490040985242569837395994438195581676083202236145928751878820683152653493649473889440985327814056945585787250113714775850319687245578965399860439158068166046839871936410850820094200119426292210417229902815968825698341724735477936071031719694489111699858242336837172855209796354183859846655906295078636836057512165137486478457486055916)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [3837508939080615477,265995560126508718927529527,20771713134087215073818610707613292,82218076064157724510445194916814339956953588876917,658844488645086475197946986103024988767862,295012731618618159744042615,3377255186353266526451082479451,2535609513881156612091100841822,560817236559719,302259497341747693687261032,631625224633337783838457141342288332081002,3723878398533872664346716030861,309520579431803472500279183,37635916076618324101012,37635916048028336605079,123318403422882315544709021,3260969004756780958,37635663806857926166435,37635807867068273149860,419654487050187767587834009528710853278827205570887778660096821227,261158970827684766871898094,18555613971247211487010452786848028030181099509,252570844993723508733944868938359687160,1388501613280131897320932553352704697354239]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 68684115559689262239877080162754568524133525712218324969302747779360088168074337034026688073622931781484213091718826848150511380696363899134936523549127698401546421489775973787921462765532424620094093875055997050659457491339361005858508817627197334216456038153618552522655856552677828989649685950890703012067162091615061131311933611039204069556835171105172490745833096898901452945194557737568839220541964463993610543858146892315900869476304963942393038260677933799504471342529184294598832446431941821769068259607843308140814106785813831043179605021499170879310171902277609118997942517762706857945184554099989510998709290592949944412248568022463202776927268847605090937192614621381307284684916709681578810167617883113555924715268802293728552009947735563107837357247184070839019707727813435491406548368399917096737045100171515617956641710890905153398531412599569045366824166033773542804636289443840786963355673948907653522345810573310161125980451691084278249761776087144276347595880257779865852905937978189591785543704948834141537934429897334608268506202185104866375552185891846136889725484660483798164934059388747552219424755834140560052503346156606734001844493643000798187821112710958538584697186900803610811040819211216182321925238468948850027848161527642328543968409324577423571169339354473063992196930851820681351361524275754961076799219824189840786629226292601674349844000596113229242987990787157073931100663917991191420476898151156480142182449805343931631436937573329526208690573772236239920787124329327896693444098431125485230315398795847673009528994746381919746312503107030776816995306370620458119187846395288010875521713022112532409045592385390862612047798739933571427350263616853279626327359440770455947648987006359795375431649715832004368923912408214493912997460549652473258992279215116193660234229476841294046735261389307206421418580540702506305833736465688074112565843031459916825911528966040877077577574310366565106601061548109343735871520771746401948704605577389232179675425388180602319816107921473209320169568767264122428414120673292378830916713237836335925640743422008892160266618671146845780825783131883500610354593411673196600876862701977843681168133132261519345043865785321519012837825188043087691041821123073869736858988577226825361673507482687562681776751426860337701262346833308624794119498198275956452137150807152015582612818797511250886228022973199869108285949084803863778807932586517728335025236638342820353798995712086159765656105026575716146586403365693580783131738904531525612713795800247531938601867169175164147257211383501826879339391643937777831394913506409696689206447553413555220485044036812096664443864887206841120728529760486273874919236118006583709821217191495672191460521103480796761465841074571385923465154700525400617978909481193115067361196194712403421787472855074797801533784880922822893303179924192005462445)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3405119383647635456,93180765929396965399372434329674339281044310214659,83086567334034467470276515978724132874,16771837385879624552580341709830894660703012879,1529994602086104729265390968916284338391061,85080409327709419738482046385229809686,401548312415811257311520994887326901431767835789907954482975164441,16816155845763527565027315323481456398024198213,8544987153392101607847138509925000884753325887706050863110183646932533626900725930886357034879064,275160580959274943604685319674408880218,12549966925286316304021663239047395785526517004023715801056073281446829879455108261612003816523879,1889930461542349840121581929007481246497366991226295255075629960158737749558839407,6277865072216803399581873743125575400640891228321907099768,169494825839859850747184156176257075326,766340951198536282652261830432811559242895852134123654,146889511369394916912506330647872030855,20771713103860527412232169717483660,20771713129248412454085742837123214,754356637593799092552147627984629292107465206495004971,126832482776823173317048161465416748531190831002365183856486437273986059746788331386980667,2525686645587860659281306339646,1043089250969532924581923695146104961960363345193048302248149340553815154289239114803126356303,15543241085455704942577025764457137369108779132015120442931504807796084970519156640243,1393966071437825365387176421834016080841214,560818309384703]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 7933783979406827535426303480981862919365736919241102308984190012022036101793030826477196426956811344355665141526661174282743757358371203862555628581755148348558881369035712934920187074451505090461874612593989093431604495214997483740899639763477422823587869218185036658040119669499783769076347410869255175083805718590395579645955841568337654322834609431388742139965971876366182887379242238139229592934235808134327079011745091153311607147970638003512388448329844469266715037873197398623856816085045669765062052478904643607367130166636160451579849266026229913344760063482909498927127490865315350457094332652344527815855303439161099414552630477087032646506350086693136776676966975381334494351050641949631561824537101778363314053153608703493946935936969900747794706469064127723798006111800967854934141066096873683773860505881879263642341877699203758779665375069125355216493793925667132872127413447241516767455535599776805973795750898251306991192272030031354386774930482294651741449299447445835414832668649371085692610625568282444096229888712197810308882754957450741197517793145087297659727732877885626460553106414048593242433191805170324449683854430511836169073426308862992680512912121636291055817396924466594793057400942268558136787328519505030927361034003177663925656141932511920760603000054111288084066804528878654177858302866436961618054592892085348963557987347466471634939077189699964787691598051966717382246885082942176936766967003093785158277337067415712490018472319996386444841698506346519274875275689555005245429892283895440034344446866243496506134997009853736099331621851332212489054584902263824336647027278984424638339424306786274496291909429758846311430717800172169488412326772247500802425663474540159820164753969489607823728183421453798719523128827057965752146401353470624226123674971648225448843523362721747457539243564939779279284238809903124270041920071938988283438054638844004654716910627877600162690710433566615012600608680719439260099623045331192183774686527134758284073785215059411810585151022484700025825722542243179541463035527621238902600297716298210060437091555427870415107386737034889407134671573896498722265101705705419157927076787477609956098396588399385718934014485507405949450026032305368583818196639140353380040643294203474343233588620777394207423367839029606520333648358904417868489895929677150000761514000235225343871629551970656741161103445048753573206949308707959717552790643247658959871697828694746977868877956320335489317208776229397465419570822033734320726824522878206862452433788178356133874202792182630582586035705153856105648883175800044727106732195661377822633660757509443025802369487284370114271569453165087103000239563446944450796713774114876516639820458512297301405214798005403080140789637560899593847998047007037436546984430595286078808341613943768384047154686)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [308311358410295443220351488,27585225991437814761618774327347714,170161873994446093104884662605880510983,11374605215989866659952534544913617235686869593,1897368296564417107248172090387820997095759836712101950368333055428062339161017004,35569538438201992596141,37635880019229707389615,2810521070353435312,560818309384881,5709671415985387214280922161650049456648637106,3333000207026244276,1043089250969562568263935066465198978278782574615614712471553894083420111093168261841792944843,295011697790203145453456079,51226667812222849636602549785046032994735013359110864618539736,20771713126829232270789476226222813,11374605215990597064382753547841892118438923062,20771713134085296324112199046679381,1897368296564417099017636294948805179554272745002209745574924596646820285851781999,20771713134087657903736380098136974,1897368296564417108893676647709027039250729019269452455351068921061642202509626311,763336834493799612300254847609301294874300129536363477,4136098826668645103512852963047982028298558851201316059946452006263554088762256804125190921596715619998132241253714512895]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 35316005949833895507494808026742847167592039313656486668486816531576432865934120113804785598029634548594411033817276580914180896350581961043700654976387411103933585993088799965349228195878920607041548654292512440898784787041007319908170144204731067962444679189052098596316457038310046582918479785059501916785187544280561703809724838005617945144720364742481003021900382496634968728001847616639933155337714083059830251278963222489692734415204928898000343013320861453657359134919145962745216994580442020475390377033656159957770988833761477674936671556451596048031279380624385418716003041074703813116501632885101465576202816744977461726941511719700297805667842307869018876769395960359469891116942120083600261418499239906883857597979525349672372274389549290024653054336427265277453117872583111057150389937122214009133222700194964245731870095067868929872975798711807910321191795649920784519812914735159800817325584783881738988761900129049879467355732810659662328794426596605924687066987994536552421390949552648826239123933126326435777793237228680168501929401563368564573440770793438036134391403529442528966369469713615288501616198624805135043354243310142547291505465610199041492684920731749347767828021080661569416759071503377714967918883937869928372981781786942844375012769982147261244506534275030973095316758430462359974956721537402503704364937897701522234459881715907237145385252104828818746554565204713706109596897616887886853546488948977714298178699992762791333116586031697876984941682433773109526451666385808333457146891288364564280698487164451151540743438855351703280504080563041618540466514125191665482343611052402831907689856717314411100382438894711169012260037837814197802590297878850321852859565072925994849918246057261959502374614549939356908179049701046328882354772725603024781477989291279142755778227315592585119726331211552552790554814920961379286941862247630206122388403633465239083290637525007595996423784064168718996766557662662312696828196576636146388769574598741971544996876013674548159787742842651760625062723870049245405573240684394537971049772944509961933988570151227010454356868715481138318008794885358325975197318983474166831472776893115375040583252125162452245847687492717604222056340055856873355961258413050446554020727674503958734047203510209227185184110527457567269306717898070490115153268326425641345595178484178978671565250028128370697707326970900299369504518976570856078028712885064287548095187596157677487618090014517856650240368655978608333494445894263136353681963365334000862046130285703045005482940143630771754894512300402652247258352325556493238286720480311651440829211111494406376330943529533811147548234446080159874137661021643091096043547427997917730422970046109409769427833422674490200021902480733096971080451000686084934695932646298053814547829045599173318318554432670764002015117882)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [309522645683371894986722372,667516031248460165039283364100076107028929202350607484,162181069709958823165982806009686150270,19797810766472360037661335135014023,231612340889211071657205605189232226024407974198901367712188986282886042111373,11419370059213399892184681947863272733923823000,295011108016880720856894877,1703089406446602421254757723266679787526443403490919385905450014894418772022553890762797764018,1043089252123059280110904017464363723165008542184399078030016534448591706014784522642564468161,2476175089826243235139169111490,15543241085455704875175517810235415231510206282472401566643658181501784337367404269009,15543241089980931613219007313883215314985057473112470146741850845476217192121499012574,1262240470789382712849984377027694126493135203986395779010663049319481074859530855109050833903984647690655799663759595806165719591713542727355893,343786037914123534531434296437362228194276223834800589327071524638871045099007]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1064235503242770189462400056867856954512633019250222959963923748994974348307721922029694455833921835019099860757095004803968003355428920285592736245917593740277407168517211726358049826051719070647626850434318179671240247910258164555927901896085285829137009251470956860191268710320658398673353307297319773500014737557997227973241671726337349596298168170252369030609719004524387241094850853282197695840207700154948644703564134198236190773414612255243031788327518989968486907613083343661942400061231815248110066470558693212133069840297851367613659219100711377436614612667085140087750573221158389795607275240970856963507869736180028214652029702017471520039984090879759575682136565896666843247003088688491800738674409246969079093206226496714014987091246437692945975029467939545823238111392462441910172096795429052646373082261878968419567158196334194148177459028378731791390474369516300369588772051878179001800701937897884221834837585860239954675701045550580128589468736185099525658281863142718156512950427338555303390703670449744488075612677596075535444016398268844134627152493073095415133155850588653931618996515734010556108091597536006529340363739683074762358398910930178262771115421396077003577426024927453375751581781104525837618519525099776139021587040039654064187447711958949285564462745002857642074760283482138602474088536574682495355454432220425402572801326282694981568278554462447119347135856895195220865779962919938846992863898993535320700543841876442975871517409640870646187451090340848148636611878399261497098511351301600707119431694739582864321082413348934890425878589647126553259681867688298783435262896059689203815012256998022858415802025400153579094469520837259650191739812077889452581736406002368105681114141079238316966801799817705139529461210851691824138893452661706176682742782086592976814038697886433165932211665714550465921876011210921930763632662890540865046259148796450877906368189227704663993508479101297216087907632260697168299595465597893113476595876263604349631260324546493455943177449365878872403349848662220949853776631840200092954542173228174192967573121890509008905399065640947690351296509242853328458533575097937109616526974316482780677273393161566456514147882976201501653697256750964496914571394009217908121204925467593776986384166374197558874132756174662313285609727144996025385517645782545202285917825145514397633252772863007500590978282179440200242065546565888938540836962009511746423804344429023427389869164974017788756229644521992428722310421930984431757611474077482210448082037179176212066589586904535342863369350121693214034126166022319676107291271846960066540559421473268411179895797813837541124249661146804207721947019719886878503331997245099160729995772041273882067762405045986085388715204178041442398614891922818094501432579342801725206788560580512060)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [295010370147117771401088596,2535609512847940792173610356311,250569863037253999955964889059222507175,3773381483992360453135567310569,1361274370817997264504687130654354963320614,170161873717110042143558576968635273112,170161873717110042143486514976281907106,3405132584229162915,1125515574459775812213600940895481980455807484165902306,3333061792829820899,28272990831202523395654981101309158765569915314289867407296638328536190948,37635699906023689310182,28272990799937334204785469179011416061195627783641940134135952377599381482,2816273508262525306356039143515098820563947987174424119897641281080530943818354687]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 710049814128828928717212540773194984561962383692327742912919848783284901520457431910727039339912108491877676007145291104572062140173487103812234717939831183252834808320879935568888707675759175162053621216757377045306805885881259598523806673684468444614703936726200612999540490002870735707366588854613928559763533559624413043069281983618555851520812923939989275684875525307171442212630217125061450351352904954990244791697359720895681974983843453957673717448546940240689698430718550566164857489991539145215102632105928014595035826216186885045117957465765087455647467111643050818156423519910096970248542373621080276761219084593201905157905532989316642390814493702429971862647302292610889386991801981953707349799172330853290761640631482327643689258323977356409302814618062342015523105054536807960358042539569656759176436324690813949387382856668035974621203609861658740657428098312870188730601906337874603164391296514163480979970020145452988695818305881261197078465537892161019536222747462613852374989952486441861421699435688638547498411978028503772070465144507238427475830289187325596854628537353513305300587528941110709561337508057297076671244745353786528638826213588792549953318932449718145097794415751611538729533457721444845641329544133836680776399551794274470904710857628500219641041327363195036713989252351924162879632418946546185877770201779355411422788497127687906470402428861695765474443210025837365668612145868921526009843466098387486188606016701410257728045564401996319838082356691730696717923808185470162038330696573439437515445878157283967312954747107782484129904258946071637188596770130400569811756248801482603375870459529052189801263197520572836112399621122147676071688230677602017930122985415953728410920759686273376748639216729893196072349202236054434931470873043271942314485721865869054554594748821402178698435961518799908360352186424968196171698789741825536668104748313430933330399394103168346390870508054398366192033418729520407233555504110177846500569597778382170425893752052404864059257492209996616733225220417283119120441275125010548662421787062842948874234925138996299464675315776780560771967249243230490648741148926854536956517462442731448635633386035699814161042624324071387983118626416536898792650465782085646143174174453645311189834013525494387295910908195179383865614377423257395363167386614038321453514292122625765006821251086005679807378379435511647252330113273191606728661449947543281313560808412821202303300379424547020766617402588432970777752185853310425779576000681775294929527945290613768429401405635334271074480747298085977485815390452472145387757008567397161048011165890683138004803548317560028938943482891663123392134967420981450937990048227254424864743309438244581845308478973403962126576173357670879487641346353493600871583568730238816882095787428405274490311220)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [28272990799936128412753033694829024824882827256524668622641985259601023027,225978171401102459143261777304692019252,22717160465124173262914251029008498,28883300214535773545686455465169011,166173703189609294426126588039360663668,9318321263176219998173639959469907978578020518729482948727,275160580959274942571667651546674286713,3367337157157936372267916513438,3451292822257828175384886634667030276365337662269869606558156494098817,34075715935860355309302732318331267,1667605126526050290641515089940070383029393522501551796622976636204240522017395082,28162158455896463017914706050952140823690012446347649258263477880990618079,205905480894848171145503744332314304972050883227334465484026930830996839701151882378891751,2525669720331399946787579744747,927358228352114183816040789960202429800719576584830729628779718243325073965930324527444898803913438155263]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 4371265710707835368821133077399710991732658825254863553763522101069528856729678211715368519697780603943224606541874539804387209125221671266985642045873076596284456812283853300791905810837116055910648132966741218185552694070298280142199291738562484842485712132560208517839960874562918770761768839234430186757582611473612591328790032434670612654120010392356933017821956559509034534076601842600832030064797303054787101953759999740587122607451379495996491582106045381914477356815986528718422399794691223915607236650570149145268422228310397362930351092360561151599791497806413899533390503327071788749586165050797660644007823862457214622830222787985782121178938433287034007769599363489336327969436539193418636102034364646029629201984890605942424932461023461366931789618098770225971838730183370152692594255686938896825506176169470537132187982478180193238467161304077085345641392134892623158582062254732291945662663813208128526694775946486346845448211284258542153415344210649554157174300080702480518576600655404975108873732633248536956658934587176635263761011519222609141024174988289457606964935132136089707744319370556487148887718835299677235010348164944354066493490978071640036250329368006192374308753807103102031400546040221506719934420275388107501417200467730578978857492606529803880097484244271703781440896832456274976322743220606675861581775685644416866734867789896138485088909454119112691023810298312491689597723117830775953110469566767597294787525549004349846947313887364860608083247193175536984273579555829524936421787905474112127527459773068914981855333730483051542216748764742344458802401192298128962633088208968779228192916055848904068638284131691979945212883545687691579472482062900671407164157441255119485791757403731395056411907367581944193572295339377853337660506110253761195979476640055750972670704167187426941218660133791968051973763551866988262985440614397487815409346956832337109987996356459057258941753570607406984355787802393459311599729675014494895396551598001296265873734924736271053280281508969170165720105384060476391178611136486011881220372064626472392754262362415871753236926286859328998814976085868936703604169896971585524703317209907666956958286507065751814221486111596368877073172920388312043856353976294681982928872547102768585388247330851762242851910114875888329636469524151725224441386956403259552638382267980927914579280374019871868834172619413005228178567453321742391888365802971623034728757093689423770599321825625347583531130699431911518160281287270885743971790808474095122506611284584363522040131629859021921512558085421256707448101719260232195195952866908887771934236639492836596313340429248992635698216520225400208978786401786598935595357687178399427050633776191215297480620080240168864206861959069701308073587151571195722752783303494435748013919049806357880107109515292354663428136418)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [370281917947764946600447565991719288070995780767903172446707405319,14571684293200659618669632842015912680817688379848100304107515609875222959146249114149,295012141214655439283835458,295004613826075077432398418,3405119383647638099,26713858069393739010646,71516589888515712203701161196498006559465192470927030321435229,696981374021653712680776631060791145681503,10151935958488848824291386932072658566431872558221779194523,327693661164188,2179001774795802811204803121823,230705837755278531844204935842870716959270742945626699427095435755645888254750,308309292032646025866498855,12683873523223107887848460958951869662607999699100387127338744599387273794727158145380962550567741,21842746550680366240578,138857820750152151669062098935572475941899816751947,2069068997870655035339776343743965547025238,3621195402294612823,33797804233620110857048,1239249992925435925917335544497802065358987335400248170,141579090559563139274870355720207618936,8511518642851238059917353448686938724839481087119215177779527342844769842299376072627591198430107,62532313728124999154629552877777284206099460011430227138713078843158805383745760791440531207797901015223925887999]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 39292103171757530809913373907615015400350049649788714502386234103820318867744075558161909004430070664737726904276870428097696852529049514563531349950968705130763013554973585808103981080090015628075783164825349399206380646655350688222183063176581215492796920517317611830329973949286992937225885449945703332075119301870985921108127089082255464549642221333342170326868028795049366455526017871438328233933908757716466844073799279380583612947109323726863713466333483349419774683915952562083398496520388904504648905899094554799935552220457164910181478837879742739642026066814070583776984959016032803202693600065913503150341327192975761916738769174456936974363611290744959011893828165600899253682154570298933471902449530164797131093500944799128726790669802534903188064748414612519736446221460810094636553188831108312646489713146107238935077088568947415266140097449287399946491565309959321279940478861388370063586689869339167808054760419311352492214288133305701414295051031900211052269033914986161544613387463356812785539936228998553533220844825176185559464189170663796416446864389339381440129822068734498382434257906795070275142460163332104440130321363735001451404030219755852602482536625055374294197933468725990273146620504262661312299649251662434715244745396396094259094828554156034231258428754982032629236211720991225572283202691828213172684083066676796438909697264955807931444054365751001883019545486473838840198145871966985297819565196306768495072418890983808901580324993808018619375694573525600215843604000833703645781553546254199090660743079865750751218601419888803662834005421940741718144238089856797750592896335565568777325800856931503117125606411435929134661268565118809584663088209560143544205120305694241789980295690127211852977559971675431304816227035925851261222236147095945821296107800317298343569458651196754800405078196873121560241227267524780456174058611017817471817506389844131888557806002860550222449153960335618095384922560602262783617844612897990224996413603386735348079291446356037244203630107418697953614339136669010334216471020144868813859321548613810181875607798256380803685147859907633858716614294640804971648958033461672259940494719917833438826446802348404579402852798280302867091966701328040669088665034815563677474015555518695475784204822838523974909913215193010854416219644397008895174408595211906112732070812967094149013424410532193750955055234826275399814640417134675138488347215506281159948160818798457369704745913294070736377621782073892959643530879153485255755697652726155272162602693530661761506470873165105532541222408001271819783166646861790021516148784637869140665609786410103114889022935044193622423802927628913717238099309283141284985387444467009231151108786591854457332265566805687839561018412736277374332497634397268468130884406951495404356250130610655545628064614898107228076)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [327668424528973,308312391481982545280455767,261151591571659518334751832,265991279761195515935085684,265991279527001735822726261,169495880515330683609313323183099532425,230705837755278531844204935849812849736592531807094202382497780099011567834432,2416724943979461872136325256531,538787542881621,230705837755278531844204935874658377571217881416556844538674591433162421065134,69726560999544940200002502460619368997327134328344007078741029586216063886852977203143089928901383675,162184639830044072775361050140448839167]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 2348440744216274045094952918691905607189700787997065622271655726878954926457655954479802571740911506633771328478567971058076808893890004544447191196540109101810793029906569007350561396021638675460830641781366157610898616031638023242410042284050696463257588841280984714811157149539485710509207875430992227301815188526428761646226497349016607768567671283279267080146789309686715360544476955418642660434099391141999925553018715748468719032219712130385457946580872792915478447720778568003776028726936383393085379534881581126508859560282710611085388193411574354564030323023674637074539597988213158339744547235170107654290725440524190075874856907108014183758774576344033563175564362154594807604000160489808476732225369675263224166601039573053804875853266164004011679455038698078817128982329425630197887651102017854808369548886476449903235567541742508542890923447834198264146238209524712308705093436472598929047244001539226596586860825942887222947337820441389038835260997942845273116182288312869176189993359351128911420599769212431281042927740358931869937719150953030708041223795863408949605838206927406782148643190500818720242459379575516616484753983163117614256910294866815357583789836868658511123099271626617949234573735611218318420328684069044868245439935523186347316944562163232812380344007252498932163124384736729857252051712796443912797630761762940666477182227705900040230944883784336543776933306676749939702395468685382392273059646029043785459490788015772599008738224080564521183460728567655065416877670010024781796895688447525366568270730796146958769292052498968446824514407937850845468555946429955516198604886655664586610526041161113880647506829239170933245763109294603124252830323975916686283204806706324408394575131121024293032721778777371292149416938819733530498610073399342827468129206373514685431087535177381039710446384437101842917225808488910892246285684365712566708927164433988045151504415866528166678666692357359517521389596078805535394290639735761886936176149053560093535687808985489241047169893789978029323673377067935264264833669153277501209011203309940454765545718645250439090002988493224649107205435820731727353664225319596867523352577721219860091494299157595050953338394795732314471366284118947249829479756335293659808713783005663682190970428299400252016140540610853494576869630790469270651938748733659240890732011146319863442678882767983192926911495344698470867538683354401550370485678294174194037427750993163978072530231727666238420593053906704643821518839170162623719903943636246152007150873984687535504708186530501759585846825564385261659407104197252231977055768779497810037421242929905231697084783246767485908393643891668450672211650247567115572778215116274472739943029438091737295309863507248811861690296474142208203212120104362385488615215944409099068392004)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [28162333710361148906763297832024856500781765595214719239944990200084977177,121361441368284760179981929098746497811514415998611190984304194281238883725701211832604227,28162333698840808611715815623896166096268292578818187261478197211670402700,76335810420511957555970106660444129889218402785873544995493546,20690415101969076453852086120830641,20690543876752105810274801710061235,299847991454552811915335646,265987294813891301225682911,230705837660913781995505732972639731993772421900455442394932191725311857416186,116929944185584142575588810561537953574643299276799]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 2158223690309541406633402530770801571221838436022497685330790139503304021986233311749516523081027622765541308203280129019724528236632543760730891551506606231024676011613350002195151789665634263385539378414549304537573000018337312349761817270094416651988186818650694591613069826224047566916952318724720350595886750700584530091224042740696416984013428343969400205147773000003510259243342597930179914006988285131000875296754181172051639932412141881450001765758337901477558076063494258577796379581773262866973082438775047458851547330471854131416897383129501484165500380394971668551751173170074436160764211552175500554267081652199713418690602109035852869142303963301688069124168789240205595630280067670975865024197205203050105165440929733791175994453156455629883773419865255331394950664031919874033213309072815943554774228239784060606785580754106510533992483049869052159981612931242337876196091187897143873332373583056713364592362598943230874438710104341658978473582380454658637121515712205388976259312318561462062106292249414364276125820185857973249287445782328868461934389605490484207108807447779451623281492641990706947922685045203878000707780149368841871641843415017218523682321738475013597973677956416330042042565099180901640785647756072755881075301818243892940306604387542848604504945369366723314398789894501338118091059428277806633174509846447749235071824299043429947311377797885522683734133288545239940700831012951480472288621660002389469630360797529029040053644871007738634748769799189978126803144697261442664901806667523053019324943097065239986161370120614664571582846989212472242532092104323456713102327951319608518727802139416670303059598732913120901464399920461631226366477685287721587276254871718043302845068347374958362135686513536199755140265284552856765347271494422207636436367138043034818724934109171669062408566268870731146115915486484069470966295890724829481341651986426029524735635675927661577829167899410328309902196403980711842200543048866010806094343059519768004799775054832921365983522767380417344356984875233281639444868917914724067575465145046816992418548984305071758578900297112946565673849629086975320862503508495511186189786240945260552546775430541914563884677391423921155793341628659830488860488165391017181696091097806513669229977560115293174471830138341062033383244575880973572519762411770453358011180070537025351615848592416924590522550903856462330379097393342933666025333576469822327730723493196435094456273045227022445785506120787743463189727022672407485687127220910739560079592240145393988046325217724771597889455360486709719298829983037072725635311744284466512819085609382110733620288399906666234979632768165893556030774994134174046132781741967956363220973813694251952855476053642037633005436770666595318675829433825757181)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2069037098021378679838237494041271326300184,85080734133488141592878647091749607450,297428516934256610372704352,3437784875346778394984836492647416986069934383548883549459927762622674,68906742540516142022593133066105881210721379817685195108177764299396887911653145000036172012743710978,2047343430893508856515712272018072604039501,34831632655246777538895,3405101791461595473,151275054371217032600449812827253816971625598212443,332092512819548,28162158450959949909993296235071281714112848728935819822462435416366012770,1039007719168347449289225017562247432061527125704666959765626080715670903257060203426189040001,4716004358291584908461681931115768769674593807439006055220683660093743935067263283632448958583828852179884543]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 7814794824117157682757609257407545264755806692153275789206151028181584582843016745553988567077332620770968907333453871354168460637761591833274270742433972063299123606710276685629946071984111554450817783731117729889594772426105149741832138452200662756590477819672195346623382974175989144960825509626121672236099171689318227795040165571772035168968246810153840514187275880719135155640463071340776999629817311191278295052401957835567403763683221665865776477901311437096855529409207300653888144683549181921616902934092137919600974879486897156749916013638582858327972385280607000882651401190186177821889444215700862054218006881738511615618349245549001995599077756609613735900460770316890535304927343450465305659125824397787872536004500546512278467987999617560495528652556866957343946346203636854687946206588113878001774067594068392155648529664191649104342288269864321729952466968104542619626108183596566463423754952552491020369038100490411835268038319265107608447135570624575140946312338275704192325419058519711458865877810461586637124736179743663452670358019505533642040044375156028604025926217348726088472586983307318614350593082548681023995507115925753553653620853137737236553383303487238561683750683376672830470295771260153441716198722533506741180432533809843478644320487696863354289081542430526574590439790994685759207643162010260618745846844583395331798500880371681455689274614451188624630476211172563138722320316446301110754026904674244854161674156823775802914467241511133303067281541249722627369029153743426955947154651869846320858069413591128682780363648881118511967940105470185856101165048508414565285724354975145341143144687932853277993058072703845265921847345588341264175849900206893348186613654594695511748268761999086407625823412136573704189083217240839558176361290657962457347123291797138961960547683312247286085707468395602653780638901781876515629924109914291643339101583679213615543055838751789651685522693242617888623399101511808661566029315079119298975036319414373227790378503358737556802469050443459763741846988611336797006749803501312872533665019660693185851248893506030796425961687103316281138558399750449503189072222542540599493211470897916637223336395501562567099614229062075139660959437430477561932747811609600075220065066803246533014248873384181565764829637965370008162767700933596204235030825420313231692610575819460546837096662940451481993958754774691742609613266210610166540725469386051367345950985147241501231975103610695813540956470400463350222674983748830740335621802190871256653301625696032742224602025924919004503027763299733576960035829153994504508425378921986830824293807849144961532818109904098656933942256349493603911037868693843267791248290810459870341586571740456624220769810421346968532871712596821427355058620716436952147985778188)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [10385792154261403776670171677907516,19797969280835569518417393873246783,419648862546281667508703528517550139783176184676328976894382201541,295011698258590702987827910,3723878398533872701730648808147,3437763481979654338733030244288514033194159561528515307029807959006054,33208084960996975369077,1889944935995297201709731416906844351228429759606570186738934402121364646840916856,35569466310229545769849,4594096082679323550,230704401976339073787080207627135363717929290983776223361756399574008633646038,230704401976339073787104727555789217939663024536210628308694299399963571280895]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2331938788027607353058770514085296493221242918444191429193619139398986577596860260722217678925611613405976089000873962996341562821029798878794900243654948955706088690528079392924772974556534541869100215903190689119020748604840218510910231937586476956386805297632977610854782575842969669434770066675181500389516326939302804182999935786461319603696320761041078932705455846508084856798736089773582720733368887408846430275198027497620914359962844207789099697827682085431519703690295217760306306683098700518867774854141103588788275544566277346937024804964525728918365244473794555050910243290570749908497655815643750194755453658973834696832977221534370091813767672509529052491114679528521239070566243115661488555321829629270467814310898583404167012191877674960572190156066500608456970254811653675753694823645687758189637906884913157313559451000911318463675873624911713606845806804095697618876689709934940859449670840347623058288057918176337119833024707430067585687308937773461516400102443039149571840217835472410276366529826301937449841253381361480148418178365079527075603522597420459729825104440183883420377441455370194262632616708666726472613628730049612269173528152998147870772694324005078590568923582868285696075070953813071234050973576543771616116627228570629636915386590556914753105677586607795093796901388898902669651864163630009714331133496735528284189157564734537673709731303043011481721107424272448143234105426321484797503369290759056873371251948576146528897886939890899942923265540028119805728544289602661349362658794113741521613243905171329426805359813329349191163460551098950313853828406156370145142444108496875414110579274753313287911429483773726133386592296080607843562916890047244676594806470730313827191696949011896969771986823131722211961099165848840485008632318955862592787983933499079573153684306241948785101378679365201361228784662466756685462800043182739781492611845640187134441016788570954402664745344717299970006037651388876642111911341744984369558496810250840509517031912412732707741774317293216019974051453210966261850820186089850808470523700178340825224348846861998537152627038049526697257161652825764579304808128203917921496298723729418947780384872910736419509093758441771716120494122386132558263398473368326532161866759684457509108889120299040735271686018030474627143540010811083100646044289023114489497217916957813387605702168367767075032039825956623123919157284824559864974245321920752361390525943559049055107551578413603278881931317352458219519338878832470105614815941734383038591613942171950211178361512149427257423401897127021379008972482302690996804596334505008686456145497583153278067888873132163836213444574958244810479299479350162379210036373328334924538965720207018882630166170774243080481778986487844606402884956583869135662009255650081525943646612551638188)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [3437763481979654338753491356425016503912973746160244347336253621296330,4594096082679323851,30506893262560675186602127021333708,30506893262560675186564740404763854,1181545458683631847794867498575861078482127,1181545458683631829659652038791913268501712,464029343243473,464016995146962,3801475731665149139,36011575443127452589270,295006827147071980487466200,3909313615108529371,3909335605877955806,3909313611885731041,295010368921859365391850724,3909388382436482279,3909388382434516202,3909388385120902381,481642735688942,3909335605878349041,4017487970317327603,2720464469087771894,543190959217912,3909313615106956538,3909335605876382973,4017688096197532926,3549128999011900672,3693384937729842433,3549129003306867971,3549129003307261189,376348697252219077331674550959059762597384431285703123181982940674436624899336,3693384928871472394,327677014596876,553782339028252879061172786628305718472788624563330319,538792912641297,538787543932179,464029343178004,538793987562773,4197618765568040216,2416732202847744535641564798235,4197618765567122718,3332927621004287263,3333035391398337825,3909388381899218210,3909388382436089124,3909388378676419878,295010370038993982719679783,295010370147111172987051304,261158675986180504375549225,309521317409705596817268010,538793986907436,3549056431244467503,4269685152475929906,538792913165620,4269863279803915574,4269929250501582136,4269685155698990395,4197601170159852862,4197618762345897281,253900693057180352771153218,3404994012745981253,3404994012746505544,551988125064522,309521021829217316309458253,309521021829358071515536718,393660598148431,2792522055609638225,3404848873453018451,3404848875600502102,3404994012746767704,26861179837974454263131,26861179837989486845278,340889142713695,393665700846944,3296967015183113570,280499716879306876570197350,166173459523378544448469696753676836199,297428516934245598341324136,4629977527156759915,4629977527157022061,4629977526083018096,4629977526082493811,4629977527156235638,4629977523935010168,543192569830777,543192570944890,551988661935484,309517479982482315373731197,309521907705524752689814910,309521907705524744099880319,309517775202445088764484992,37783219778036588043649,309521907741557939702291842,309521907741557948292226435,3404994008987884934,4269898481625095559,3404994011135368585,3404994011135892875,3404835679313485198,3404848875601026448,212794558642941571084344721,265991427100947728428850578,262354761052225871796821399,34831632582670418075032,30108635455098540711322,267204780931709796950400413,267204780931648221076184480,30108635455098540318114,552017923562915,552013628595620,4630252431102336421,552017923628454,552017921400231,285334240503034159461457320,4269929250501975465,4269929247278521771,4269929250499747245,516831403204014,4305958048057810352,4233759698275687857,4269658764196863412,4269863279804308918,4269685155697155512,4269863276582690234,4269863279802080700,4269788524017245629,4269924866682543550,286549955228785302863797697,4269775323435261378,286549955228758911361670597,4269828109657071046,3188794838594641353,2540322667446689226,2540322671741656524,2468265085219921358,3765255598414257617,2900529273775873491,3765255604856708566,2139341748600321390945778556378,3693261764239580636,24795396701117885111774,223678138114639618760302049,214005550966207424289496548,223678138114762767283838439,223678138114762767284755946,280502669871779273676971499,309520136601859309996367340,251482546053851139497549293,251482546378114710714736110,20284846138062690803795623184719343,2540322671742049776,3693261768534941170,30107626648762680139252,3981522957050469877,2540126954376945144,26861179736819384507899,280502669691635288582151676,280501489100014571170848253,297427631382417280946888190,297428516826132819005365759]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 10740478617085358322448423745619367017630004399304156333009795159860318449694546189744228310097792917812986254977164011277911432244420394888892371376571090418135504588857987211901908199989825235085570062413720625235167619003823144737191886180197310243998937381484947095960272716547745053708300677234670513114331080844899765262807384695968781502039668427771118435726326264163967355501695148835472557582731501125835833863087493168943351663332007212618092702592176119167278288224642772017023844086602892044864616641497553380421772927994856905021772857638485253109070802085640758377453758786398058101367883554885697561373335783869244060032092413997055765010051585757203492920310381581135156218158096320326303934543054995869420087887116583804129986661160140517445616455466758416796086029449343048449032933315926893402108965508352653681978425110433092210741741397368691459225358790542634790618860435212953161035228966690752114644935780124779496986578600933042066652682888325119416507099565219621158246775734590538453904702600056774116923846230002593345907709023791409033371726903988466675793056525340225501099817974131109238213256698548561718672400864258063600879672105508660429049169262919954902711439071086771771033548265087484588723130355441246418407507157615305327416659939330217981331939912972143856326621669494879771515311811419109747165975492504784766959578126981684862330503791667430642154181968893026857106922197310842043482566495980236814378089034101854815971293824573837532099377354211511870715633344385039312859230754962177446712210407532477262950320537677067800246863152575428192781517592337067593307841989010202554098172730759687088067928331990492131663506687948393485169139817093483532387778534924695446324180699417787863233029874584183307893871806788489400525412412930444130190744928835200243698228785838372074986647079257192249344814312663109248975012085442221708780091657401607969414071821839946121710949550249843209490542997488002908964092983548248306792470651332418584903223369031390954441660277953614500021404595455889156899922735387104635673895900349354745310680531882495898219897416610419862105038847393252968994331575282017177599729708474459514017000636805466081358926304325316739343876528343042888528294493162952525157650824744191573434416126674867036276908946526824261801826375046691522569455529205456675417143048980463235757826690572196356027284948344296771941099789592635725399713532389454188245104482109958304276523524439806520446250124539887201586678525932060813610852962728875510096073558161438570952324479862055576330257695273961522018548291765357120143133218389613076612837701356101966736026258980621160661412945512224286614434653361643741872693292090003163726495309933167352127892269340912819295626818283257104842735008764243072889287619849445964007929563045005633474435807274664720276742554294885447872759553621086064969518854506169638007430719041223354784323206283086749527107322816971272381740171355579188127127576539369821497406577800580909852478811777621240832907237829346010221913888644954396926491093617380855396342481151661234047897412444590240777575808466312196941535857281541694788717051650465387949716215769378431312698567040974265906941814019105853436797100724121623095230186816079816159620642466096651069450483306626406448939761073402014768853224690333734627226001596816701385804508814725587220245060793088547435748346555998793461593)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [3981663689977650689,3981663682459229699,3981663689977257477,3981663679238004231,3981663689975422473,481642735623690,3945494137751363084,3945494157616569870,4017692479480094224,4017692487533157906,302259497161586142177222163,281713661005971689616760342,4143764709392571927,4215875087505743384,230931693140550127528697371,3711348761387064860,269622632606906276981497375,309520136673969689182363168,302267762383909433500458529,2416686261009979831313793179171,1916593254474117787731016725012141701094949,32173914188796843187752,267204780931709796948565547,262351219097215336421580336,538793986383409,3981454772028726835,3981632903649844789,4629973128036507192,4630239236962803257,3981454775249952314,3981454775251787325,538793985334846,262354760872077488655490627,538792911593029,538783247916614,4414040056906145351,4414013671847124552,4413934498418941513,327677015383627,327677014466125,327661982080591,3981632903651679825,3981393199377571411,267204779508510738827107927,3981632892912426585,3981659301863251546,3981641709677207131,4630186459330010716,3981632903652073054,3981632896133652064,4017696910007623265,4017696894975237730,3981659311526534755,4630186444297625188,3909309213839220327,30506893262559937262784987995102825,3909335605341085292,3909388385120837231,3909388385120444018,3909388381897645685,233961733657485314798940380381366476407,3981659314748153464,4629964329795477115,4629973125888499326,4629973128035982975,3909335605339512449,3909335602118286979,3909388385118871174,4630177648204603015,3765255604858543754,3765464512067821196,4017688098882215565,3765460118317063823,4197792511221325456,4197726519855439506,4197862859297283732,4197832090420272789,4197726519854128791,4630212839019929240,4269924875272478361,4197788097068687002,4450068853925109403,543207871766172,543207871962781,4450033669553020574,310712384565024142766694051,194651372802360576362471080,194651372802360576362208941,3981536154948099758,310712679712929322119519923,310712679785004508343492280,4630177654647840441,249909873458461736281574923807824305851,3333017807532875452,3333035391397420734,3333066177723915968,3405128181887950529,3909531336394432194,265991427100934532141833923,265991426992848141084942020,285334240503047353600990917,285334240394947768404565702,2900529273776135879,2900379739120754378,194651372802360575288467151,3909478559836298960,3296967002833051346,2468265085220183763,2468130931916431062,3333066177722998488,3693384924576112346,3693384937729449691,393660597952220,3333057393710489309,402469307637470,309520136673969680592428767,287759176700890805498830560,4089701713528905441,508035310182114,3765460118316277476,3765460118314442470,302267467199971058545221351,37783183744840985632488,3188911412866342633,2972668238117625578,3080825021809450731,3044796200899731180,2972668251002789614,3044796213784895216,2972595670350192370,4215751927169212147,288967807336567059718397684,3333066159469387510,3333035373143809783,3188920201174736633,3188920182920208123,3765464516362788605,3765464516363575039,3765446946993757952,3765464516360953602,4630226039601651459,4017666091201027845,4017648513778933510,4017666099254091528,3585298547746299657,3188924613448326922,3441152570391617292,3729418120178458382,4161763684406026000,35274102256442300456721,3441126189897178898,3441134978205572884,4305949251964788502,3729365358919311127,4305896475406655257,253896560878381844193468186,2436561007091750084027724619550,33945288105411482246944,309521021829217316309983011,2139411874859382312565744099109,227302258882196275537272616,279293744088092273029701418,34388009956585591955244,253896560878381844193500975,295012731402221048802205490,261147016238585115716935476,309521022027578026697711414,297429992673582371053264697,223668986674087209810550587,2060181287704068120257170530109,261158970233207414619791168,1328608592659095868902732495505557891374915,2416724939404651450613618499397,261149820359863701973786441,261156904197888751336841036,33945288105393228635982,2535569613867719950874770693969,49217014079606148565671358675613741898780314281204221802340179,164177588377520222639748260990042169174,32470161141624292925272,170159033932141251440337205470414135131,28041321078955369520991,287757109908769475543457634,2535603468218824695829374132067,20771663611648611601989458031828837,170161468177813165923924059079623663465,288967954964510066754936682,15165900695090572202071140444275536405828624237,35273904049691459280750,295010370146974803480043376,3723985993964836054261940641650,1125555037457071106449221045326632173673062644692180873,766339125169244630901430098103930670780161812679417739,297429992673586770173779854,34977260795473318567824,3050435380791725033103919603602,4522067079435607955,2179035627816958242905461055383,1465838286044301806773513772962,265990098719082874792468391,2047284944861694322636779961655707525078953,2535603467923100116571523145644,35124870803259837341616,18555613885503892755397613913760359215444844466,309521907543375366842179507,309517479982480116350476212,4269801719767424949,35273453658931121905591,3333035391397420985,421292558537987713145591465148775795310221605508201906078256357308,355466147177818593827485663976464608990308994488251190959304761279,295002104780459360952934336,297430878225388682912554945,281707020430324315832639428,2069015164136825735363048723402710308249541,19797969277208054009418049148837832,43391863758966353919354414094066034641223906005461061012447179,355466147913452378249573367785091170468758941432591352417516675062,631623377734134099387619244503607668382683247734775799,297428516934113639766056952,661562240603796441632314197667851838949224422409297919]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 29015003125928096423291482442873293907849172315761208359122794088694000790565971513305220450363555814455240173439237894687802849531657678736017009954783025148719920391883131154979346105104144487229566953393140279545677600199810114646590134082957894452590633659762577289972860779997512046907424101478453926378708624241387671700623529635839599381706362337881538558007156892474106108654704416209370680294811933421449243925358207640311672539321778840016957912548237793842881638826832593828316817065248308879339157235954765684635250320031797393770284988952568809969824061369297537377498682069943359916535547929531135036089941521316206365161686962685336587309548758430615904921140594980227859957222768860405274417848987809537284824450405522695362093112140585553169236127469522477509224928427202530771031628837012851827360992600566716433180402206693545812377737956955780822960695997996042540348997390522830955878673541420715902003716767843680385118241767543121330941637568078442074648888444467015315118644772280083089724069411119216995426617458813081258488054163759932550097061050743038784936190982505109598220249410793565075039408402436263351948809981440456458131893873308365503408073610556220673694307247103578943863893489990883673315577412693831610335982737870816967480355405385108258167473620400415493917178073669801479057776332787194235834416314176879908773835224179208707514813151098085561860177981372499123808358137702200827297304733370609443284783740830315165687301237978799567576339016601565961792097906139494917511829861621777826902979491261367709125269536029459155123530810896972205984591582234910375209119940627196149491235764707477793546297874109598758097460262932616997511142142967725239331573686921672440480314078364969416526978122187327165439858284111989302922877524879420091678148239860260311224337581090591244304215567518575110965360347920340104264624459846093298767685484405352850765218508346028037989388269134359854477102054422790703261461585645839240162357624299613298373710017499317884267273072237885560738540350312476159132057634105291647827235552016680575342601548681272877739983066968347548427660099476972779403433610880191983967404392218081521634341369731759328157032891045649325442904670945290974711366286409691828408417773382001441004038423315916079567960667341335881957435924563301091849776202458855516912682656155483437553535793469306636967334889065949264734317711120722868026570603695494833950819987184858919907632186658330492025639665947067839584117873906375270066543442266154638992024086131662104234480511687609040159934578569828377845248110495533393692814663939713108244985053033920957615760969623755941186072324316882935038796885450226690387836768855123720081865090467735309080026175449496154601341305749975011916341301604607058053288572086143880141736509480730685805935135980211636996348720033840446305630962587739266405259272520747649827532372866232621835626783597942314661055916831073824396772576350456303083967723569350572667311147608902948086829719046523988197156437174693361794638138728895969208841117683894837367331994865007300468510530219250619059061862975707697585944800185163640732276248523200687088014189203173861546203424190887836844109120764640799720264910763471748442623266856187931026548742410612257444324582872550736853872191621248142776314709061491451683256742300577643363037131486122381928969675536471469200119742437628748016624185653676040202614879861532566899370629907679324376085102413191666217862039040824671413939525188135574741729090309802842115519593983254926072434259175335991312638544184952040063582333012137947034429575628537969692563801882464062348297702248826412030)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [85080734133488141592428278340436254756,3723878399419406515654096609386,3141197484412541467719783716138139977992487134372023778467993398698091,2297877871589615669211180851308,28558900509164714133691718383460472,199944919295826933116352887746690477571413845821811465716396439082864153616515,3367337155829680722555200921733,28558900489821163078004112812990598,85080409416855611595542364773040054407,3723878398829110705291095990408,83086648750906405624236197271744307338,309521022117588448206282891,30922317573509712689603516551478205027796152890406452848438777224809046158,20771663611646397596335467165933711,229723652836768020453744784,304444057178412703196333111074846412593398865856605792441597518278,11419184925000570179506708031067646754269454795,226176855536965977548947635068073125013889854564078054728482925823834177561051,20430962233603127666393095309785783687690221463452964839570511054783275510,167373866045629458531390993569043855326883648718637436907127578973215167767039]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 2172076223485143691411550675598525290666178253016884602489181299681504970619898587893099290445659319147085964814132373263698390356138784269609762050150648544068652350209648432790714306602333124780927319528349614791974248586530693354500162014016962055912558669502431077220775558072282950162733880335069708963968686371806549346649306036626678998283594016065120162904196395782587939517778894586181017885182144122877612850762957107888000402662848671103505200411683724633884140514798088309698616020079925233725549623552923483157088995999642105903014910342838419002437812269848373568425563169153724931255950036548963672383038759896545446421222021739616411364692251416127011480502538521081759929849737950548321965138782797739947865713721968885839162526492367317950032186480310236141242439407412425638605206140885653718286728126271130502078898448444636009865183722838149851994008803458939363083901819889635925498840896277296453102635157053299198782556648148089602767043349337493956753861818052664702925532315506855131819212176922867647788416489577008401664933291182900917910872175823179690881112004078361673640581028967988767061765935997570192991423303876926655478953183505510761908226252357838535330319149754926384781233076736866774523976921517313839637261175063035248206087118177592850315568726820765331828744075956964175781349565077972676467282480047168343251154349093274494918515501491477197922893810018287413495728812283529487469522129319689162461081799995365828423940060132290815252334432119218753051816352156519718948399958269884506179612641675120562903015089439171784138091596591562569563749740404382461721248686707638796840754452681112165057200150091337207293693688241218550018938924177968799686933148820144049575806394501454011642864082151779700939890985886104627014481142724455543705430559761178394339133326709193044804185783340751268452493573259235120608614661228792898478086791137110089771725949666712604085871374822596422978156298245709301119263173047649440966503305386617896105286774984352121773323182861584591726417546846368483383620307949043995338808058010608578105809882078477567783110524822010258516334474012376787688682814690093391662319797033768588901589135101293081546210214805095040132916434172261973480621812097172622929068474850477531402534263677135329230136999862498937919852072731377371685601483987801559456176795477264745141666866897962672632476295145588291112383586081248719660154588278764542529902796386654247185683899781965708975708819714728255673522229157445628041196330734953231383683390452383088365566924340373751203066233101582563882662549145311807862008884077311028167858058702164104703279761124082444769288093180712321105118357099738677458563218064860122263110406352889029230376614855244889946112408146976245644673070511075122448080625280629604890123761444709079805905144600391754292361491058627151656919027757570214202458)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [215211524946524076824617551,227304324917462142935261781,184564073386412466785787781607196384637980640776935393248734764949094405661289,20771663611646398244932978344485488,696978714916476474264982386881187235291853,11463280014083619186708474530286310331066671823,93547078084425386124579238983620977641053162791685,114633663238,297427631382437072156189448,2079918205322091903617055220490,30505962323187913631267886192157451,37162036257441632173010891346836117453247409574594399898592014,85080409446566175342656931329540645647,2535598632218290407782499509011,24407069081384815759027689991307500622761586315873414157264035319717978978,696982703249649489134168797501668012843876,24407069081373768010918585617580796241033987085778400536761057534452065257,11463258232688417329015929795711814926282515434,3138913080782832178426912881901848727871158276826075816953,309521906696472113339327482,309521907741557922520359931,28272923388548516658386664314031374398714739853959809141884188391524328447]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 2911937297720069007548712813801863347577029433366985118902676207528298288373299043561212036159156416040393855260414173948131023521313628746558605319241150040287020160605701769070685232629308851791236523552385746466896950780796183630367651887099304339400873716355119554445858183389935647026228006878387548761258935739001844213811566870039621590025234217711909393208050105832521737991445422630722162755424967612913821488361607096000789930566582910640696652073615093035686918586317825558074032629349698492919553142046236089505420458532854097569705711799417395102872086011358790743733814135556620835981688116031722757533808813516124013293345298030091371912198553749552276980137179391857766623564712418551688620637796918920863414233492628400500414532060374245081228672182541193444578939554159317413666844992065753166878835116005785273809835913778347355925110060733794672339293153684017679190767061038181596516241639899367335552852572481822916852152455104364155569929846581982397220388396148115198373379558344774920626468135320658755896641709881111878222527534579751605675466209170285630831979100588148857802291253509577677439376499982828794817338035900194191909872018024500824724456783089986760269687387936023280840634383513541448137848225464015955818849200197095754778038357922145524927578438370041401941329143116105476403493600632630433921386626449827416398267998145679296107337374917265641715815622819835525618763565535254154824049834663264988773243355096988390277543155863139298172105682890504507417455041689945244443929579407164696073688271813621058719440634834303779307792057958288003741050939219587990046258569646142139525573754942153145273411774697980271819998831592417578125686030466453605322847124501183324260502258593831294573253264491996270962238255970358283636006664600266431741855508218374100139119008052968421521002824808274322694506759453380680071989245178093954885930978711378477697145798053970731956517781748940180640972431202708438153071139042584615032956082301468561080953765753490352419076998515229407772022341581126520480524111269126527908322512587481712823225891273216361434917455553727060810794890264869012171054663500815326949412552517423450890434121712710074599823661624837452653389239015998276598213082832290649339872909439041616225230241342405459627026926084224678998725916130456483527008487708977287420978906227084825563997724649379125589532092838104724715428826670103521132434189622725996760850984170217858907501286394023219293665436879281002631778849332917119679793736839836350233420792965012394846146162925503959259500344107988695184440914861628492540212295153795078158859335146796067578769973981266134663025816359193281174270663701787826051183610198779104283074062487561258023448629523819609296699740000443124374209617054616809630673596243125614904365016049482249346585429821466077202643740767461799380616636732895729022077653923250604457830535700485411665066)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [302263924560206647998702625,19482031767178800030816,9813471342456739109941762838562727475481961575,16771336503528364846031643914741271408909509758,4536635804960452897985127647550216295838696753371634295937,304437628420822810724929897077964095799685213371928392630247253195,304443655321299002024139863226478759445818143287617945418923926747,1862077030608663110708699849970,304444258045737078143242388671166697070716494546221872137277695349,57850827002560726197622,3644782009966909983647474410871,37162036257441632172989111945962882706087856015429716974921082,20430894828793317988801983395653761472828842728315886881553488132820067714,33913100087572523981766689873880452,85080733846266708632088552369308722573,80427056746302973590760540080161875348,27748544975168081707646068865164694,309521317247553995839923608,3644784427818549221701916845465,27586226269962689858565979925833117,93546988576486446817100950461506796562737336739231,20771663597138697861373962836731301,2535598632220308038011507205542,3387157494051966757516339897767,24989077542822864854470064651560361,866419994682794,79291638120817755065834043360287882895715547538867,10142403245063541571758180453606837,1197937505223938101509312914254782700905929,5709671412660775642841675329738924394325796298,83086648750906403705342397664388900305,1257898213499503969488221267411,2535569614457565370476894119380,304442449529251602224692840875186471389698689754285730003711059413,28272869465360357254990158648945634661501036164512037913029931553924933082,277816521605200270749173371189756323291,2535598632220019807639113590236,4129840511328094432420354745822,19960169128078940508553665413703135,37783219707650662983136,696981374021416008849682349984063517517282,28558900489821163078034899139028451,696981374021416008845697781199944704386535,11151712112845340789462122867077162191831754218,261158970233154638063101420,124969809334626825328578202991967367441302611092973,83085918346450797260202215567088707057,3763488851832612105955277465076,691536854203569667850731926251025759364603,34977260815278487692797,5709649635920062280552767619045855048279680511]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 6208797853594412918247775557259444933371866766161790502172012074730101125516193270204418938479955594494714614044598111326071294620699181600700455957058478064610376955420224733012951108656867658250004949259649505814682007317512215167454834836310904202057827745293167413530613187068764075861587623639007135305443200218409793830182430116374308410223152615261226037150624234850470418008027718653849422403272256161657395787345697357311536844655515090194898301103971650646713970690539723690175656124498891786909076853434263173318658952365432334789482613419475931713339676378818417146902361659141268343520751466416527639829643087579036018090615093134726787146180475489368517123751370697534077216299952751181375778263898957219197419598886412342238679695867243937569122663849507045500854693892475891298307551302956688257984460754238198427521263579893404937384274035863885367977936907061871178251243394173014591220220790105288348299940491135219529363600999417446042050252667091801990776554051457139917062389285476297911800486502456117329604978754638731567560401983083645890686512475871570856048768821519490312769546884980822275263688119238804583259341610669731742856260345653723714343988036275540270077208425087701388913229920363201492885587314683585809313679549553886296132584916543580266663575852532069613319221468154543345606172858433655413301004469176747298806607689872232408509722281422806093416431958035270332746203346844670725268317278206736856345324299807773843352005065368073267674681689640077633583104643330753406389577141800501547352202783931920607678722557734325746082115440794294425244873745314392188769896830279468991615649203760394074712272883931284541356740389229511497218459735078817628719731486046335483520795257618277911949323935998208446436993806863486601575390109162175452109363419426790968307957193736796592983815209233305911143596138256446848959711996843940862452896652716610544488571377282245758141192256062278095947111719354847545419689271798120880970567998521047837927449726897191196247349943668167970608123269885311226701861627967444504307428924982765839914192735918271556827287620269501892275329199951513688480262621423797628330252745695692552563892167829700695844322935567627859539547391574498998591164189545119975433532466086496829338807507490769470450278489773439472054019431764590373719028179218571005349746357879125229071907288567743931175648863069061108620749443385666191515837370830682285661264468267972832458848119179011349388035563817404374082434405469308752284217817844947960690359522746623273313807650966783638544888850353700188655113131693406680656239028337053010900529242524817943057459775268687579294521902934467917266127809445765417233540797000050113723121397358760470790323627497665406278580347358470957979890699050503452609583486941988109726212325342554406607163148302555109666925989662332333231978189758637772149308723509719793693710865983213708337959243811309103431059271258891459652603563846507487317163991996549206472009989097594240842786387405110588209134087417354300604178160263204841)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [85080409585220295445897991634620671489,3733749273570877078898041579010,4103816282623949518489261861678327824063555076,20771366446794585816978292242802188,85080409535697858466352200908467627536,15254035992299359008612283017782801,27747505077725803496247982564271634,287123064924724095604334960205500671509,28884498559839123862979032716600858,2476162995254988474420257285661,1198462580962195445604309558815,2416720115655601801582084777504,658865095573719212306296994030896693798438,20771534832029731627527569276626472,170161468306633891232992272972762736169,766339125169064921934856523704126838155473483633550894,170158709324407545182366215014141847090,143572607945603528713495913032230299190,84415795379343029543531424819310290493,5296858368283161463370976932659805970693198400665244231233,20771604159091850724716283287856708,303476393019532904718558789,2060182498991701489093278459462,1450477545524398938498328278349915613454004790874765290779515199223525659549369676801643963985,20771663611645807696890254180509266,284130480582260752565331540,9679204061322215352506456779446945222878881381,5709649618637826517262840260381927740719916658,454574999820965605759805051,1181540805411843289944316802091537627276933,213351479155282400882130539420792579764,1128513115254093617036184036216113145672915427898975929,6302358065398380747788847981462787703270875671105916298954,309521022117447692461958865,20771376264471721525814174469318359,46772379136650417340661682266801398224351362705117,280501931785632422989293287,680645159194544252935937494902690819139327,309521022117658816411428608,696978713618273499355357021874203723982619,23965357310249688659557600013968008540901892049838410920048149583798626089,5983239774426843619267855323379569271429461493620719675290,28640030089544830149101026846631837,233961733647573330970902385238375163817,28041825482103433357228,1921997227969749834892983769430552608401330,23965357275687062552813816230854223082654324170343312385401547355693934551,9679204060657601156529083233457181149922486238,196324206964245695723851956565827258153974747683783145759136042696787928442869,3451284598951046914440431172529664233763256244107905536304966552676351]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 158260816263789855616850613626237955884221065747540363420946311230094008098552772369199615937804162669875207967882007087213909555666895413863173828498646850689835850937230318689965835232297252905051033371849827311419630504660714439705079469795628003162337106147482922619485881979145513087844640070721192460077435756202934090885346366752315651626599825820070367622341919157109864087395800476304897558302653714893683306331352362380779661090144929079151507614767173307302629389285213580501891303949127183599293493306324650654672802918882722200194072884540448502506697214993229680884487921385957262969235784902232139235094752819972104316938066559240609698522579875150741956090611318160810363653001181419737717349751688768385836370498212669544293486512130489619005972959985108266280535491308616127550665944416779762593145481774429138097571662575922268454827990806137157420493995443670700259202280115200349454484715128290433989321335859404737058485770887856006439507291814944894001483154305470889750843063496880674601093608083108150231897759490963517347495273862825947269839297372945263736185092348472203708432117805167871449560557331873160432966598353081722210305387283821628667241847507134673754000904925843885776240581499776242511929855254881932114907231264418540392136049362813220536580703485638038870675062537067205784281364543401753418135860109383747805043921437360180751383235408923100816463193242943712721383533580181591396636091674764414439343635012107832491629078611356217031714148749031955847679810442484990257814322689249416066734477583589856393829516711672440495440490242389274810106077271850003440764034270586590545306271217547858359483003425278658953981744583689552551507173080416822782373050820596704821623806529679289514410774339131416316362698540515420145302075089266323790696475775146898287458549638549060451980078642904217809934055773396727707158070941260231741939419496697294216405439229145440673917613432468960753547828267188251023278404782573769656738297296428751023478525254648157854489914262240985301552445940244877308225427154405343137967700403136085573326745996755994451669764926510781040549975292264928585370531696263398952397688310961663634999225907240396004376440649610128307425977673463697464303273866585104106399403651249763357151152004783467778801836003296792017500063762896494583920784603120045315920581576483687434897221626973805972434494997839012497503681363886710461891697009783215937151108313720969038952176286525169366666995485017866429661785649467596805704246082792986011752167376494992789252954677848108597935434228833423463112550738088675794126822805334233836445909989078696797340646336573207253063424220193772807825002493519493528989941143893441572184108148990162966907903211764576742065981699797587341256670431534862743939860734044125842540864180254934446567150538399648268931948816500679482214634292147848767592689025422208371451251693057112867687220996612647998707112296261920367481931290635512987826590851401019978994863819390370162996156244)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [3733781910583005487027845097575,265995560090341356329396331,309521021829217316310247540,2535562346144171509243148298360,2297877862733449157974850955414,2139339323665582931502223386849,304438431423960307659164654537824762581498839198118474649130395995,22717170371062338806881139238267298,167369117266650945085477615972080967978220215143072014945721781416849714866636,680645160005840637081266676287012135037392,85080409565402373894641550811883792850,753766976146759060872224828542989343990742359092562550625517929268568854155235456917990435327]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 2907852839130963671722906998600761178278439564829086071871697959774140423069979020624160112448137947158893701402015312073645082982713447801707904796713369406438097638921463209450487342735863588366964359212669453821603794245066213880021845923165716125321299278294788264559580628856901302095583799083814486320921682465858536018355399939914373467720129679923401782933112177941317689313858642783590093686072014525377239968556302101779268682930514703024382941517508511917179250162717870758703155721869326931739243334624386817673069858628021080099881682947303564127518591091446295068000193943154499187769345432032255241348016712689526351831522991994624535984033313139848252404803502464514065102304949624076127560790023148566813203166666787356050074353284404066689482812985161839874189830935792995567897203944111113791160636906408689889563021066552843455400542677447375571139178121009237147126251636546949543947821123313738033260523434676542544791563664477577682104109018580065684599237340903549261978712119468963691213419288741825138598061912876120089811801853640752048245370214803853174352658504270736650693216621492030550593062080616516365038395534886677154220316540413439993883408826651236928930396201046421752284200776781924541980360708336241945029263755543702698761184320780696684137987463620991435402996938296171327554906014982143042065315253783471194826335639538708013384358399844944348628809972846811318955436588208551909498226253892174234287875583431491231633650792974347458923720053340720903932850506489895764699680195249832720935948441750774062410688823180110914806547531587051727744176886363223256987022983626147088813499541641433215716311847036049001169923994034808583839261222443698797138605075730464875778515054573453945864536423527906623032030782624291989721531511767191961359425944635354914655281842148170639783717183144339005710865980539562527181402990043724809377512276277903786420646064373298315542165742325915596304293037335932711015047735319015041154748517695677407531406181301862899219336639173952638549317470195973317420337258570688451047688872338795654617546511824627152382484058035273934344610978212130633489546409104260930612542993923744314120536824031512804430385609848941398612734159220535693853293758573891462202122562993802256593041488307096496701269864231737470755407628332649542660706826735379304926020476134687876628566947002633026674480903615832898550332992244457752485772984541135640603887102251145902562672600813276900791871059833735665728952530129630881267469173659812649677667067064140475930668759508270968277121660127886248120147685280973474347878746016470343397922671636001104617275499589818292077711050867311433930195518063061274207522309827018244541292962071043789685212948552374642030833116311479761290585407881390466160137006354721923701336104501640105529013473946682237196855391032777166308443813016161557222300727957702394246531561125352)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [304442649636326487508637952188317158133330459980977154480323062345,30922317636041296814320153161246003851099352940101054883275217172439657036,304437627954938178164026883556778592000197578096621583252712745564,3387128480717757740762035612263,5122694310211726909603736642256899191319772072003791245455562688064151,16714448743360997212434284463811317,37163605718453668685039013519857257434817314686657536622750454,434450365340701325475737206023469451914415043010308962366936902391,37783165745836175878904,28927161102461859162873,32469494366986883984122,34241048387993196063483,14758908595999746714369,36012007788691680160514,37783183533699854134019,37782895303323702422276,3723869933544035845960016653061,3763492480381030438514298645254,3723874771755891354516119677703,3763492480381300687477289708297,273246162682239038474316554,265981981647278481251658512,302267466641313578116737809,411049685295701477432814354,261150114426746624975334163,3763488851832612105956619643668,3723985993964926137249604332309,3723985993964836027870440352534,3723985993964836091648558131991,3387146615047755792576671968024,3763488853161210035821708503833,3525783811222792113375952399130,3451278010908246651417016707378234384439227774133493848502406681815835,3367459261469784698387616656156,45941003082546274088303258891682969775993460156745372182402636164478102301,23123214749892437849155330336516894,28558890586300848794992708804438815,227316080436573298571631907603017952032,20771386279225018552927245278472995,26043852017422370636793523790080804,85080734133473633892225028234083625765,85080409565396324542186070927821400870,80427462463834197409725178481660717863,80427462394501091991190860925938232104,249922448552422044208484159472370608937,1197937505223938101509312914265777817185066,696981373615817339213923635121848692042539,2047282288028295518681825068084712668162860,9679046146374939158731400520604048405415127853,11419310151569972006240404144317350303599651630,177060247256396354797159213665761183282959569198579747409608788967715534576920371879275311,4536560969134399564564096893456681294225277636708527401778,304437628420843763543376509913989044930582924519015405967777360691,304443654732790782778106004725108689554725387301779569001940544308,401540879566987322774212432476437077393962360729762346842271935321,5122694310212903979931448233952709100797645007865762257994040308296539,34536322565486464953181,201751961335999074650580474938878710245697963691216038818723968197759903099765,59621714433636843154294,873017064450935,32468593693245193644921,268413411261147881364286330,2750218998682416655543158327304717545872117248798660568568438972640124,37780733498543997512574,21842746636452204702592,193450859274640665521843076,3050387025087106032244504062854,286547592640418585009417096,1238086335987229891461845379978,3404848875600505740,2979411472317904168322623437681726149532213047558013109110903029525390,2535582907033158461037272198032,1267796893830773849479407365010,1198462580962231474401328524180,144231379945913269978687299910523874198,186766919199930102154062224684907031447,85080734143388031144683692537586281369,615302306143272242577532168291425498753946,41965111827113124923291695233768857900494835014170349677168319745151626140,249919852403992775761147759165726059421,10385792160306032874743317551573919,2535598632218290407786259180448,2494002422784383256546356330335025916905967280291433182438984763468725,2494002417762701868237011719266394378339834147409548826867757153151983,2494002425395657578467215528090714316960356509390013047336023120833525,231611788776494544085927384738024963158218383766032547092162091462153709579263]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 14414698267932594519296799239206923827619440422550715267132751134129090734419237108277965054183672345283891221481372558712233029812825146436056738339436350396201068686455108826164838868012297173972819037022942332561020209626813073334984153150848925839704184340666040904017813336680984013418840803873642658833319686488615487970209287448314027276528321590451606620620917143788403319844860445782032546613810602922076760407625537124003558338024948101644018169550232408410614895191573729478751762169126983756140940459380229101160351861761842522618669447902281359805064061371819858359832147565403728433434058948408998640722370688322350521983014113794835917259382641608612656176750445152847501974511177160557208607934321010306156210917122343297650899407667068058756697719530917197355797677269533782424436154422449070103635425055401583982363123335526444785429451384077953088101694840255229518610460481419838341818541504610328428603877014553719555488564104632738720979685499151582352934267022054141305331025381689602210416552641863782711187776537103984992066338217399914937662830534315260997421058176652895068957819941825111603094142402292594427868920272318876945045509781616963949195691273269401732651133268389421266174067444036844939925934156131733601632648015012163728111501966074437978168923660550480231113847153775425984808119591117085721571057244079277058961707988003512686899637310806937562794704237289443561468123699082814656010808549620823395580255363952234326633867624749323538125073714782486103921802145832480098041553901841571161572316742131682869890213492576731365915559903410518393528602422325488236851411090411240992138296191009607356401184864448796949838094864263006473774275914582191345128450306828252003631316061757253461057647706365184090806307092240932093975163603592612809806605074242082271568408440155336374903307082534872348531348340365760765651200789541989332819665422233783869513057144138477350595511646637868331762718632478239812098220188579681786026612184874572033285435739204195997942774019127963075603711499064388370588300747660079424192551005452463618746542749634623305706560094070502868716213272571398271332003293897170066820991856750252164183676357591194123725895612430838164562965402427822751323540032847056395649678740105911325102535758857859055848643918882670526842950088580874606878138946883052954610329848575337224884845528875973075684444607337323390954780312462885122182651486121563083415715080838431248114846857189391407593967141046415315360035747756404666422267669119447613725652728513472751657193976139679465299077807647535500128753659002023954586067552098098674632532215675874714789454788143332869396906992895101514430615473301876024699596512084389371528699651004145119513394938012386307930466822733850369013423340207118947259172856117603772324853494547629522975359185524223176201594424852037903094378127876601878273668864817795414862989385631716995827293632268397417700351375270315136602734498644333133561578877935343182695017592798551471132511266214856540220687508037291825509870985002411394348900180819640304187428314326029689022836474774229560506147474614080)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [186099627597115102067025209761282551022,28558900509164714133658722028547362,37162036257441632172989111946044012344502462715142103512804694,265991426019929860462767448,1344958095141238919487567035523473047612765,2493979382507170555776346512696067114820371804580183649581287279586686,1238086333625235969100424736216,33832327020620519832999479015534043,28272047037231429565152732886965075617784801611795094172819384317164023266,20430854367480150589217792642083776132526670337189821725501098199548849662,310711646533026045555109375]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 139162400182128429941533967292778992293962760573419093972289422454141422285504193300733432764745890579903380710840745297975515086794401545149208204460787810687193548638508110848055804010212983780546816144134815261484073016798288957112284585201103520572717590315437821757740136759507944700872692812447580769390980520765938208490736413503320413216853825459924621426036483898986775624120633917812417359141034276858089107013871059125240950894401091969804342205772488393864174643034628222380947055416405686576258818019644276666444070108209338341467636018548394612535616819855838767864475306089561956302215184456837441804464817071206815040751557043413324492992896154209399766276938497223200917546235628921686651594995220147557680743884420024233991810008517815917632222211513502581579210416703725859432942931925040866604198913474495280377121561770519194689234867522833913023284315069278140458655898417011646030521545489925275787132256645613665384063347688071107848117454622957759308595824689622454826779409550938973355216766880335284110697884478843433103880385057103601042803704269523037864497946328273790172934635049199670925615427305175957369045928434102677934552939326219672239713010194290727418439230732077847418784968189814259068562917145127000752136127173852818502880032331597102027141348450807111981611697068775392707006954862919981306820410639869064479634863098844553522618096109246962728971339059400017973465753321891452180532184418010651021921287340874432541205909745862884527827247526921048353856475846719797811851169144313170250581176464665187179011559022344627739672150681223709014746302656993792406518612011289713492232420321686163306414719117344197492736361298447890007193055918605833716041177283060354657025971106020837606678299647990877743877104819833571866856895707120660013714888698613303054332254849775628457236537995525607505673762499363556421806558058939718050983340324797290946215835616799246743639980177957344526473016046990161774696274357256954930259452984545784076712754313803648385611195571108113416731987040073492490695415923565064609115217943268599544846067593408452876959135594587250909587285597993133921400692448060745070347813604875512498521313256104075262828355041848028695393804112364102248501747628048049496292660581100457090461569149476003389549119185532212155785404413667047872046562806731396974303791770305775778357778937204950814699194601008631594853471527784415355069375056754728788206560528224353048630241993861740135579754352136118827706504869142436159509649052710280367036217786294038935511035806092299053924607651704413073620810526350405925992877062039912216042098184120093814152243150555442381910371165092316309132777747434863984534150715648621929680449687171106509972813983961558155017479718794217994201729447002319831260887422892659374822045520422138285096078958128132449584707100728807563003226763497976107444)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [93546988227998090701875512007681234425140478799367,295010370146974807775407660,1197938168783646907933009994968733811633809,525619979153119,1248237134634428379957242952995758580283623967098826511,37162502142074193076002633131547811832137738039968078580051728,10304702164987346168193954175971089,28640030157249989430477396732702487,2494005716404772220879299838050858832453431959853879874874232269074239,295010369642523277441134401,2494005710579621810440460089211246247716717525710894022411608241106831,169101132382538904114507098118015376783427658326615517888090765686983930563163189829595028,2494005715601303198749804700279877786282850658592778377982835851423700,28272047042170754912809171685509189857333738427295072485194796302055403486,761583212708099614013069052391073631182480705341081917952589468628924951860182753838462820208159834402815]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2603065803901616478491124147829815124789049645682453123590812133903861603101621416150571795433115748492728541173168478134692261608437080397903732972660769005415893977963628393767134327476383473948682012626643722276230633458131861808367564610968314537864844948616299816859037868383953466251509668910915141031833459777475010468928947269842366732280860375028653591283998140089066208925444412759265427540335531229628297099891343876646336977435233902681224459366923306551868980459012604083325027139150462403299469119123216754421804548909027654231868186501046928640908847168435593957559911423370885900800489278971283249666543512501151639559689010462512908594413486010488149589533424398783637186590262841916577244405228753628530447749617492752110491019756022355575251983923080122661925714578390905457916012374121534964481353643145736128637145947596996719916900351951297213897596501667503458446821347679938431692484687311589708324399572031685686359571283195782348519214672265418279366397519465602575270203038730839094568244950072024478367523667336793378532076450822543213359583611009672705609543036734457049242949757946249057875082152657841824932614802005390440963585138696687488868920896388387096462610758290010570009331617331562005283148892242961783576931896775977663647339382983643633778004008410422751754937415616447940614298232112497608179085057693166695592856172946199410483763390324696844130572714523656264120502435211939186934636066568978984570339986293334391443256910892724977890532697255986667888240085721617383272242628585653716854442273988685793445546726038048755837699796106410476717864943236376762534853855626429522287373218589257870490116621833013503980234583465076964057962615510182974763001219728770746359231152600777930730389210179186955660773091717630121609502021321272735394036313941692793191413683450762918751393576249814551497880490037058876778581595796308906090570561137794049158636790696599904252745216256288965525994049250487461945144298500679970461502408194288614064754316356093071097868503392388714816052878923117500668821653389825395337743008335934328412049674916827074724099425223712930751230168392350550813588288772536457328321600169339993789238129140158659871727371175115931565431651514658127825911030842194124024901674641471360019798309668157358874739618679166967274644455035528003845649878420471413994885273864585470600838105813109249570093376810878471973014505309493068297895750309791550593864577235444999247581043580503626693903095844663638302100054956703636159483611112843229478108606700688658452197064261697010277535435682919617869150978912219304645351343197877198686764968154833629403759871746411673916486453041099862608185512644814150191249238631817643102183494228548399003227764640853821204396594200380161968632974152297172081976302226378093357674702950315576044540381958439219375672024654901972070315789589586834165390923511648)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [4536381379082230489866834954301548452521691162442964824331,124969809334626825328578202993147977076418531881228,304443654732784796467399497346755727261650581406531058302244516109,93547256457698592356981539955834224057236826648850,10142403245063246333712832389968147,36012007784290412425493,167369559099738549808830588565434788367027181484860192738235884687618099015977,2494000779088415947680043341918473283772192473496822996512689199935788,101557443125555262396723501,2297877871588480788506247721263,29856974723799454220604457889493296,295012731402225464567689522,2198845085706867772596064842038,295010368489570968790266167,80753585925523058083158306996005424134010661007673,2198847497065253061516075757882,2476148488144792685570142794046,1267796895159029499184875368770,1608287904997375000495507084627115842987600331432663383334821606035953776895357289,2476175091301586314510512714092,3289417931221886875507352635116306265479268695953452070334148666356079,2416686261009979848927722762608,3289417931221886833603177689564657794743217172312185330759250794148211,1802643815333760995982571467181,20430894822207482791257483641212302534087549083920285584188732302023881152,20430894822212102738134728238254485675103029926402536917795857831425372612,234618883659282714223163540648491938253,20430894828799142648807861751485431036870998079466362264685748512430125542,1371094142022149706214288822403315810697729207091472416198610374691410735522017772,11232403431426465166568292803573621317073178337257168936530970764854314641839333208575]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 3410392751135533077962562451023711627831035441562120346968235448218760672742723226235112133122815122432168353629367319891738294106386281657812775570800776759493111105165762958298147229726125764180355831248956920828984417131620842129660042251901174562346694111826047489478504527862640619967899511658987705747531681150777453424416017574266320855897122506261242915405338814550175430024571078961415330038844999176886924872975759476968752599821444429020459329556634512270225999298175464172529284814253291723623158067263589939139693238974305951722457915935719554979241497431333478649651292358302593724168073783044075515045029975486985402168224712113970661815224210035608537310044382507270056006355144427647062972573669531765299143968090208819356651937417031905974577867437449013069088796551022776280233036981473519391505417287460833709295543989918370690599650054896827375435663807638541099519297011161569201739007847226123198190723797320279481787738870155814062352561570183458831722887013953964577984783829176575654252887461380338272888760038264189006756524917349144522277977728735232479642503741975171123474328458204019024726105519549020419928416597654377570371106788635769963163307430103144868295733577285058158081322436920800712808226346282208223709401344442852979175239875699595944789312494213725657087861110930743451792209183982831433973015935793079315349872704946024356305946405344598229426451489275892205709270290261135734113412723166392453666910722246707646408491298901696426987936600378596059849401973750925750512182682124610585122336275693477965248619817966056919523473172374238342277202575952185376297554555312100888809504894655353736901536089371187124069010157910217804827581399364085680413957122819256732053762136866963737962120796596721450314911859286801291810196060231874160420936429967675711844849124418095464531428928234768963689529804883264627982072202173066545617978625286273372223470572047167665757008702916492129483811960318681889391320689736034286793888442357933916828654649492158338119353579514389588937166952168046753581602741669875240533061153522058562589516133772060878002257621095550645291634076485753887051376799366616484741474872292818873239286037453386507383759223575081154068296466932440678026610811795763179668644854302633222521391313273783572745576670811571090022339155214519758376363001856846392457450692567038155080066285659608014893322183379320769584233901068622727294405653521122861586064232813459834859170552514649863740731660027200398818701702563121331838492467538628935302260223041384673513667196780287942525171044061857144360579524510100449773099734329926898966254802722145243917677126908865267708015627904891168068211255692817500505805797310902039588245348820820793814999634595533228060224287294053328760781052198597943294125899437538213045189012142139861649944645659470010403446948235015036565161405681775274986050911567526915734195465386314600821655395971017196085608039091365)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [1808376635199511307725874846312883340966699695198667154938806580912827381301277400,20771544752475597644929734483833785,4536548996512986533472507479612778908102348673524538176442,2476095290095274576570725331900,766336932425644076751192572701981812299770163114963921,4536474167629155191243095450949343834411742289778337805268,4536381379082364305232378953812275783804158270659059151830,363700300766253561935656256041404162481031876229447425828734792666,13738620298053406123488049383899975463304066014,304437628469919538715323997651573923557841653766306122075828810719,1637941541865836903825543695225889091890095055647394680554132423966180851682014179,355466147913524224209410356851550282888829329458872885580554400741,5709606065818417434152527358129750628998607848,343798406557915170819913075346412202809532245993742745020478795491248450401269,167369890437474861567358019135531724548907906627971422188667709890965350544375,2494000777481477915393674479391267897355616026632220207463955597521914,5709606065818417434142855213630995456699462651,249912469606897050685832703600873993214,20430894828794322325079645264575975199136555954942463258424602378342134783]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 119489529293734625869826001830005577805827291576698692317581373495076665281099251566738935325605718057723368124809582202016687737361139022346497650873905211453392671206472465361058768222222821663527311200241200950052402289131266518427465823054485289078312564100718666024813745620140284613578231703310146166521775203752121160753626144724584158345974600483127887487416723686966402600316406678951438863175223057764518308276311241020531834749275204350395135329552174014179396119588826227984230875253522287297162639696760366042222408249569092418468609548245544320264853294035329928484356246366677487010529642265619093999903999837080600627711154399370750825365627566884463032091575684587371053814179234005418753695354785126554148836981256417389861110919191793243419877134731058188812210285902556763292060020918877408068964978078048388325360286464284606239022733866603392950633925596743924609709599330189941551135679408624569527618600343695722902178936587991206170537649323129969105098109811871027799753813286366920495038076150315988348518394992273002854788512076712807365306331824353644166165021456037644604040643511232850721532533921496173217737528627918226865805627607773240886119091644634722390364239786023357557985420620867278184327794385124220485537973642227421343401293443824748202655112693149964863278807062740910869901688699933069329619327658230720025994494487364309374502736097254104711065444354793350692097939013577799051211588761238421755093137092028891173013024929857572519839049498814805758225860717412613055165618213670912887592675827008382586456304446567167480182410998959821253751025772578289906336696063438258320701357432640010573846109020127735748555060231255290232561750517809754871914903602396626914130514574513654989039824665601710277088412042192434222179562690058882274068478106538099227963013848887780776852630879903270845761884795409836915800947972327918412281635329573011107874619365850349249834559304521672317114473356581656155670245790875167033428292940398158887049900469430595790293935532309935323775902020528367247583083764739792269336919121081831282228947685452682055169380091107451528389029524873523038235667002574480083800753477860844721294707259365785610151478635858935867166110487436812231372704733936263662729407148485135518973794321935079452974231391336320180069979475293849399511244208746261560905926716282686988810707646795611272823021168954179452288283376929181278954700219962201889881190159510052378270175418616686778065256159543495172347027796439966700385709963305978699295068603705730753242578265254726719758488084725491713805911744935899418260427521957740683611525635064803737620363319032320646154541456584150851817935613963704156875892571763008445868254542598112601647186874991763153653153712619658814284563855898803592328715590450130102106961402302835858790204053407067348598)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [85080409278191818905008662534929019912,213351479155282403686107757792408138989,2534506520678167681199820270143627721292502939842249777774039476532551,2159119771468162565584593777996,4536381379082230489866834954301548452521673145845432087981,144236248110485667095338802728649258448,304444057055777142062822958136060552124557341414499591064897615347,18596552022843723871732,1371094142574666859792490357483492324289775262700478686869150908878024245657368063]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 141016415990565128309651134209192476327445342898350729922043414587735977222686141939977241342918577891814272725614117603588801268779216283076799898090880948932825954253616472230826613366941123985677460851163830166147796049686150971413037209346437394934126575559118184161532708976816848113660351515975864446698124649283955639693456227331794397499326300253970473992669925925341760284369720761170091700185877269766903503035083983527660996311385489780416269043295831503769456748589625160325264024742656617911306861152576389760320966737316180775642032231422320235451335853181739327947514286522264595929586794269861716859154706165226264512992584257739113497623145039079399442256456344319851641325149572033624745738623815144251015433657951635091094131830880972029269415338660130705614506407466628928089984916418638941553395180237160883671744094520129392588145272522842637562658499779368020133657036955895617571005496718394583571427792813116992079981435519712038967480274311376068653899265235049232763962008219402454783066402683542312357218892328413985834442241896598217517576997898287075385409619088295799316607916499867739186288485916168070350152097516795451950586840724800694779312810354464022365727595569805600710243500097925172644812737330104100814254928088299418904418869838688999684663295853720712699758121234756574600247484716030513363763016246221264003333628653042295976775240945297416813586924742212824886949170530423041817729452760129000774120753045233968802164037737227802986055602701450232066562108697927070691803223316156420519076892025881949730039838707976366278498307957061509339414444602331311507039067123961214480957407076573106288338971377276517334046179995745903520588944298051724386268749049726070970325878334855973434727023222188300941378760480260177265171266487136484237920274514210866347549571160762694630335263356311694066188425884653761464055605659232473278247119761150977258856775221712009752791942413280200408462898115252556956204883094774964068138701534319140685807363935299175945183030179345593240656215361497774951800337525531095028015529045146830751430483848600985763520503099635852233766406169800134396474005644128565455825023685140279236999106620460979236938015790953601134288132214518460529900477370407206882886840167426097724745797627357689285864151603987071184613052062694771859600033081486306727566105795403708918473644842193161746532653195504176779913660630923429506581352145586000147129949090196404007268899081787323457520164346414935989634782367401578213134477926094184205348040117233516917134232305882864877338630791901841159343806328341952921665577696039082480644232853710891872860855032842620095657419522313774239974186427974227800365008016806537572054924350245108278773519926767330698855775851381392528833653815458752509387347831639472001034331578971797302577718156938342507369192842541469636260604433245636887535091107541089245601534627934957121585924914466358632958367438429097050)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [166171350073457306536847184107223807542,37163581078798800700669712727058961533752471816626383857546931,37163581075805645347416023550577814996349524192371034009532415]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1253790839095894020172474142293682157948374592674632295025062756376298945900695229257310516236762638846557603521382951308698967548859241968324828983749847364678073347677416095612729399387210352050809910928230468756074358907118772170172059213701485237479835089940540068808691228885818579859536920421840480183196460359116235082087247527022007376487800270183750558914971841252925039133696716613698469062744129218922868056583807913312858611327509019280212792938357684288058122866447740617253874469898661387798208735937342901013170501530929443885699451610557268779489302362314909790050096412139774354916322446060594322295040476644171310128637613085327753011306222243096238316218242978118468438195415215543911009912864215428862831699268468540148990060858294923170268417651482618263898307357228466739802161584527016065316213292270805012595721664436544770747616251533819706305780053487488678891914148946457739714550132267414284100565913111836422285577178554062190659635265535020856859048920895655767733077676104432529851223070033916148254566005090177277307237841182853036041882042299493052501799514185763739793842227427395176822386503371707433944238625080327987812823733274549503072803471196001904608514189617008584311092635659976296027834877445678612133250295159922479499455000716723514669954890365712450028975993438515967385348366333682594657440294493569575943307243531829108622440474156264474741494615419253575926985662046535586448787356159587744186999622330776521200563544654281587282639557806873598041031328089041492510726018752084580355618148682793389556914822264945978267319147987998514590621791948037481617163964960782786067548196691418445570542382901061496336095865396469500769857494154231102779453411309236397657256686082646347324302460124293695405090157560018357733945656224192487431107253003568844450508773957365102456787256587973819429953443448153078596881505568105788578538080782213129101090930957196963731491951015273252055151150179715354617123997177713118106864844577801788312966048279050826223552742086119533990901912784452734168663674786208726947691174360355320343451047798126601840787250198630652630266970785295262833101946802195909288893329385198450755189301342783920809777978176909430798888092929453885588741848829386073060906789465224598024846640694452461876309692888524878646521188055956984910596149203399342996582651166171048570026727265144133468089876651411778315607369317190437762526199898853301168089039457277303109835896882370417329710004691081555432302118400102524819766821352233368043176490605768822130665301214839061321718331872488723780350991889547093341307669735772439257600247078945626313240110041274871489611432757771335019296012360692851639993803653341748969877893893813820943941972898270314029099799289563917212193177658459866035605506498148687728378779915957)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [553757492563748839095072626257513238833205455255664850,553757492563748839095478294263881636335104883775928830,4536381379082230489869493572611825906920727317557763537407]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 57284074207299232207264189368642135208073931439202176445873313706516911554752280456181816123566647959492898243763900107085856487671284119438790851370052274265107172735368720171131939699103150635736639271226740958107754590114757099259477134695204999313195060572014519444220416319547812320397135252444122358802017470755521794814791208465960807744087132318825171226140507166014649404767014067445813298713850609879423166002547388681425028644127176129221876878687277120522421093786145256748206115589272969178263891326626347852075609754331469373965592998503304129189338458593638434678147906065676886459153856439647387286500006366661535432415959853374274898329941089008402207489798038596607936570057148519417204170560756234236890604999753178694843661355661954999118393044412573153817621084798189515892740818752566271244153003152219853283984333470339040729991800600511359155230517912392533007779241168549411814343106574733002448275610171588836337564648169576319168839203825668149421590719927784593239808827322733735904671058477849894693823271841598194681438926837283551743584699626702932611350307716386120280736048732122759223251034168423005713729228511856549346399725782737686794306571448163217701148482419575852726201968859225878356974337032503632231963619664900242312410889881448173912263233437545990599114973619885330027726991767488193677997955077222203532677106083551683818330967113406138036042921328296541726713575580265381107720702735894971184160546979949289641961532166835813498631334799631935374790484348441639729178107112613356306241668751314072805371362659063023625031917761838525559166210680809748055079186092637274026971788057435816653792849359766062745188912060106831615922285629433999711320197072672626731335235273368041278873417395928294426256800208036155009585981637212951373552260738248058204741292707112103311788191508406494130716675491480950788114231681884028439661562883294274696047354237754455010881350530800877441076015359161291440827239492208824182518461309390086062560348738887944415236334991557523377611903256087302694367485432692720204543890515335551144881809972058926839076373896139190046369518113372816351403759079056151073679839082324530759219872556996488745563156076019799849378407830260116719289136873283405954177332212975196624772712989900935415267644015981973034560117807368320462462994044615209792291633341000160600476321708401442864061668630801343353056510310716667949606492520049973316276269760771733843149492450318681627754572094995916359735693024072709023332159167501123522895773622535014070348056651099898361598063061399431271531676282423146905568342924156450641180088149463030096324986785950020429136119498997279519755602028347861783806471980387482414509516075398095079100825453214670874317726772411615710373114521131902457340049003868125630971654361471739602759703244)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [67597350166473246959847732697450346537254646086145]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 2 s53 31232 (Replay.Compact.unpack 2 31232 16373637960)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 49039857307708443467467104868809893922277153014014021632 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31233
  rw [show get s54 31233 = 49039857307708443467467104868809893922277153014014021632 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have bit9 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 92 = true := by
    have eq : assign z 92 = true ↔ Seen z 27 1 := cell (x:=27) (s:=1) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (49039857307708443467467104868809893922277153014014021632 : Nat).testBit i → i=12 ∨ i=18 ∨ i=31 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=48 ∨ i=56 ∨ i=58 ∨ i=63 ∨ i=65 ∨ i=185 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (49039857307708443467467104868809893922277153014014021632 : Nat) < 2^k := lt_of_lt_of_le (show (49039857307708443467467104868809893922277153014014021632 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (49039857307708443467467104868809893922277153014014021632 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=31 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=48 ∨ i.val=56 ∨ i.val=58 ∨ i.val=63 ∨ i.val=65 ∨ i.val=185 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
