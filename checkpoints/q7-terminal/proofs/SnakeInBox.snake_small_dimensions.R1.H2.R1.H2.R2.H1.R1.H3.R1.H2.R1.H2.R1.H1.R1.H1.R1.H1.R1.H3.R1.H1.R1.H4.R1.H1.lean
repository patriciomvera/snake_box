import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,46181904453635,81366276542468,151735020720133,81369497767942,151742536912903,310099059052552,327691245096969,362875617185802,433244361363467,327692318838796,362876690927629,433245435105294,362878838411279,433247582588944,433251877556241,332092513292306,340888606314515,393665164447764,464033908625429,340889143185430,393665701318679,464034445496344,393666775060505,464035519238170,2911758290802637288882579902491,46981746716,49129230365,62014132254,49129426975,62014328864,62014591009,278079800105610851337310242,389272487235619,406864673280036,371679226531877,512417789546534,406866820894759,389272486318120,512419937161257,406864672362538,512422084644907,512417788629036,389274098044973,420060960624686,389274097127471,525614076891184,420060423622705,384874976874546,525613539889203,420060422705204,525617834987573,525613538971702,406868431835191,420063108370488,406868430917689,543208410681402,402469310664763,420062570451004,3268289863133344099724308058173,55572860990,58794086463,63089053760,63089119297,63089512514,282920816622902522117689411,204529834561604,239718501879877,459650896138310,486040249208903,521224621297736,459650894303305,486039175204938,521223547293771,450852653797452,521227842523213,486039173369934,521223545458767,178142092431440,244113327231057,208928418009170,244112790098003,244117085327444,459651433074773,490438295785558,525622667874391,459651431239768,490437758652505,525622130741338,455251237245019,525626425970780,490437756817501,525622128906334,208932176760927,204533591281760,490441517404257,486042931925090,490440980271203,552014705430628,490440978436197,244119770468454,230925093015655,244119233466472,226525972762729,244119232548970,512434434576491,525629111111788,512434433658989,525628573192302,543220759236719,244120844341360,239722260697201,239722258862194,235322064867443,525630184984692,521231601340533,521231599505526,525629647851639,525629646016632,516831405510777,31947657338,31409672315,31408623740,33021464701,31947067518,31946543231,31945494656,33020809345,33020285058,33019236483,26577834116,26576785541,22281818246,3664450022650534889795930886279,67385397384,66311000201,66310475914,66309427339,67384742028,67384217741,67383169166,60941766799,60940718224,56645750929,302267762492004626020765842,274910391472275,266113224183956,266113223659669,266113222611094,274909317206167,274909316681880,274909315633305,257312835670170,257312834621595,257308539654300,279308438048925,266113761120414,266113760596127,266113759547552,279307900653729,279307900129442,279307899080867,261711419117732,261707123101861,560817778692262,547623101763751,547623101239464,547623100190889,560817241297066,560817240772779,560817239724204,543220759761069,543216463745198,279309511921839,274910928015536,274910927491249,274910926442674,279308974526643,279308972953780,560818852565173,556420268658870,556420268134583,556420267086008,560818315169977,560818314645690,560818313597115,552017925607612,3723878398533908750322635641022,295011697808224143180173511,398064284766413,398065358508243,468440545136857,30506893365331175986269552153202909,454574999821002989960433887,468433028944101,3723878398533656513547049144550,3763492480381300689685440237799,36011917996005155180779,345287726633202,111413072115,102286266612,36750057930947762262264,113023029497,102285611258,86176993532,468434102685954,111950074115,102285480196,109798592773,236619865813851644096680911161841193263,5983500202693628731685773824616879163390154657692895777076,295005647095979992025796930,1938453072505124126963317885607733932200262,250568889313218673551303019961871634762,297431763849446150641553762,236971304111765484544889187,3723878398533872666546276143460,3723878398533872686337485443429,249909873983393047769216939650610631015,19797820673622551787526058064613736,2416739461273719718727813075305,101210689898,295011107962811134633742701,16771488995229394045218368164736512012200972658,2828570663971066227,112486027636,101211738485,3477198968457204086,20284875877634163164006128634532220,110875087229,94768959870,27747505070471363116819264557584770,27747901236672704834013159349850499,3763492480381300689674971222404,252568979091303194586183087567119716745,89161101089118021156007385456974057335741543387570,295010370093037186571702707,30506972598331164416485742591906234,3909597323735077307,3723985993964926163634930586045,23171650879269461594562,162183666115897748210511163863797764553,3909592900726428107,1911606726309908463647973577165,343784712306964987140302924729016656282315247171659204767168301858074934481370,56522081560269364110300849623293906052935989912149878755491765238321200214317918682148839514399969867094364623359]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 18279651957156256285276122745505758550659789014606964917677034335333965250221841826557256763860421972628194947689992915692693714362004411542404180830822153571287888829018992445815985855403685057887988497751840388002616918867129358252379266383127538688464334955249972992236438773845874896183148705551186054654531864994697673293720343688476772907867113604180399039898713824739327263989852033943432906311469630667040214086055530767564366631195106607384750342519709077527299270655612140849214744350444645518770284517455426891772000456934645865240680928097448143418811177715308057495891451948011670094336134329748245866568450597146480849524047490545645290475450036071270022573484831690850354696265340808256051760701016207944920452521325860087346254810600266530927174616491478055564870711988500222504988571804271684915090932455859053263959537606001705101426290766622379545857198126472907489779277846286744559258617841935694865164745073715929259653162433671793358997792798194651890554299245611074055305842370683566698324878176041250454675032288156746116140629646877848197158520127816989868137318233568594818474940953979599555586299882647116302238142459251541902261145140102677387907895035628599687687091428269392121143806830666185201954532885985740663559996998771095875612697285885062542592848002717696479502970932274668459137358549536088705229128719698322843226380386851253934275093771655329616859666245685961817632301009865066772856750064236212056946185726281352664159335857957749675945642483357292466040287138600383126641115451729003323125757585569123914637364237064296486195636876565706574517655806731431115643939739027013507502802945475386592854172284132476134746118568113039229986998624346311842844933909689539957245777711579537452127549238194491308763349773883967543607015202464124120994657905751763331096787460302515344968765861862047545375638512942648712786209853423802597013300429970122092342596431488852323955126101702273037495511090332015529721779102613174747587050242177450880153596020801120004266397659472692372241067044031545390665739873276132272560773540549225546934392899540269530656148676161060652126786176922726843703982002083708348066613864161085831747387173651099928678914068734464946745807788982573384511756151164895970186886499129061010776475305656952809914431189560980995729749819634655159674493784391239883207239923922854809071420313659290414042136326210508161123514849669920492263671061150667932737446660490516461221233571258259698758285555146345680670659119490795439923609992015216159825290835595801763237470602169457557288976366363587247864121152042796005179020836732717209164446504240168699218015523921261381991236507424838495467506443068577333050437756919917809553136409834717113054071525226329582398839311470241492957989754676384187668778207300410844414918451650963733372880822424004894576845448584202426384795896136702494748057844856169314636557111047076976570199306273416075253319894290556964791347766811025947635855413622866346972218215621185154608102028215191884393143056253173170096681025545356569619191637547044129712660908528374851314357424499520842861881616809317703382132532671169172177670401658608574915690132293896522086915122463303164678848767339566960711910707604535902412739175516014931460192418033639311815274222272289165630951401945378519843368948067997617203460242047717274241536251337465606425578644809738490771813868684819584477920864483307470275137802355859161423076931370479201407196856418080007929783263044637523546466999320538887157467324748197544493073189048473583110304663288611500714007436033094981375110296603518162251637077752072014169468288346900464253497655612047138650500137858485626602155953315423715242782267968860268588194831369676119838573712331932729440209990421110597477908714832159256757204071996948024479325356034)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [162183665868291610893845926274540933670,2228558062140731386156382589527,309521907741522755330183787,3763492480381354750475570647660,2466237714718169757560147808931,2468265072335000231,3855294611787322069,28558900489820572764194748761084630,2466271569364440307728103641816,3098725050708693721,2828570663970149082,37339615071783410504414,2179001770663443881926211048170,295012731510465797989470955,2179001770368223919152820294381,89161101061869510963661625095889311744945204073244,3603145811899355937,236611995357473429665866564333782471459,25962752096817538851023880478266148,295005647204097169408267062,11285505693006210699722910950109887680681153474,295011107962800129048351685,1137488195337463774521217262076307330117806600304333772,30992789678531565498054730271527887,567352831906771,39195907031,319167042423459685991584728,24795162540335207420889,29517817253581004346330,29517817271173190390747,29517817271175069602780,30108185121534821667805,30108185147923100734430,39846372388271364215776,3134852824983639010,3711313577287062500,3711348761659151334,3711348765417247720,336094070185633119124132841,26861305980577678693354,31584104822205959607275,31584104822205691007980,340930363327552033328272365,27451601799733551109102,32173968282603196322799,32174472690159508329456,353021097515452191935173617,26566410312165588341746,33649960036470056162291,43388579648772437709813,4143711926126646263,43978947499132458472441,3351060798986621947,4215751927441757181,4215778315720823807]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 269931642062539422606640819798641081787422925456941840541355725047991681222419214458454527981186174231663133828041392333385002176562101961544623105769285983509678483409518209035843134195778500603549322749083271137850369124010571823913401615139493734551400604286868323997629629426501941063176922791714601195747578504772164795231120423562136689922638816128382979525534780882494107407011395674928772862528906176405326171283138138330770575668036843316896812732122544051443156369975237446020716976455068894398999592839635353682965269083897742152880672377699315476848631668267902075416919133189419797233330625336510411349755143103760606412300701673339858833305800548701651880101164430367795875223347047172691194623218588298523782669920146649185199969352566618556848733456000661904335717633283505430903903356973911923565098401694442242685713423526556589688289808240676207354614887500009639306776120152065267207318458329509505854001750548482087238910084194489008519712344756590575874188416442654463574913342331652435763611937023390623922152188362813602140253696057961427605044035684031570673121410566930389126417953082415549692340722590923972947363193279489727284103118254514811936799007406714998705003159210582445955973150199815015328595377991363936083492963241987652490451032725177363938414768242988398917547918776191060084335677760752066470849537524612907764898421846392160699561745435974001977366378364277112837633807565756610334303821088227926491624674110531228721768128320175677951325190745513441792329807232755119741942819160389547713060862678908529050954339503895896671353837430942315545569010466862845440877114769401869331134232557811303565435029128473548239017658498333491503174871676669681417222660951489920621562486369777779228374279273625432422873066447179649424924890067488410150989195752623745142479627374516822191154307783243322897538523319568966739348933902052915790120436743599981194848522468378497088371100433683180140652330734049312530992803836140196260740206131109090345976891929787631194432621589628325900338476700373248275889264289242342380854557062932417554412273597246728005895144924846460396190817035260428146616068487375155405078699552165627928347708543897379193833405215792416418809892371348163027443358993201027632265879603082020106917678458588557926625175051720596164420526741472642325405887565162702996770561435996988602197867950120587528021251940453366634512376909055749668201117653358682690934713773791517200833078448825098789407131283409946736442054390329368803456548795855202916577591456791864722472122720738077781731150177638209025951675431249898458138095989046960338996868623125716397596188810633808143921244510065686182640930028868054566975428879068388733398084632684327603809426450101845064861642875659266128646812405484849439634099899789092313482513357861537440265038388557045594752394384603969582016395501247967960110602418103198143418354384475970633466932257787776415458324230184880148558844960830869140896604056800675556955564504409816701949)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [4215778316257694721,129756600833026,402469848454147,411265941476356,398071264023557,411266478347270,402469310534663,411265403556872,27452034198080779260937,391706724319651455163307018,31289353326164871091211,33650536567599693698060,33650680691583862576141,48110946184425621394447,48110946202019418051601,3855534333513405459,4143764709665117205,4143782301851161623,4143782303461774361,48701314078768254817307,4215848693592888349,191337842971678,472847183615007,481643276637216,468448598135841,481643813508130,472846644646947,481642737669156,226526510552101,235322603574310,52243088967314674127912,508035851195433,516831944217642,516832481088555,4215875087778288685,20771713134087215073809799312282672,2047375332365407694500056957029581749097522,4486062474086585395,30992789678531565876379095108883508,93547479530522019664624067250888598668719336363064,38223563444901229499451,295012731618618168333964348,2416739460830457272853517997118,2535609505025602480425011156039,2416732202847744546635873948745,899405343495253,727881529562198,27747505066844585657975389919941720,27747505070471363116819277444060249,19797870205724148533510801257305182,49017520290318493097999774412903930128314662516708243917051072,101211411649,1862132127383825342005737649078592110105811,111411238100,102284432597,5709469946223156043013043959928746906203985129,104429884650,609134273762540,101557443197612856434627821,220755286208491887171258501043898129778156137572875752634060972079493983835503,1053715655224404656260171102906525287379524951521138036,4060585995976298829747195680117,19798018802064361204413032713819512,19797781094602356655150384103200124,2179007820014908451136674862475,49017005371816762516177075896338592370167524534861207194637742,123318403422882315544696242,37635699906033354151348,92082574774,127329927459700499143996808146281117295333075404822840423138536097519824521259481637361099,20203696715578226576073568141579726,5608070458293551366386197060195035181299253241059676337109993488193007,2282719846638831608456669024124511668525076685191003380787441703639205323400975871]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 1075492439210288751541441097177355503204738091256767542031744950155954402395253058836137123793851693888000843120817377517983768402931102236659758316273105283650906719496810584758558078983967067957202396040257988931541076845356674637384445412286946313530563079622862312486903790789905265898170593975808439861515661299135709953807484904285669994389726828345497373621851370537239349938995969329799455946549919481317305216203581405063597748340276481359948245726983997472214650263659846785761091211888516606021950691935056078391020146335879723191933251858525136085749352505289721857592170072761482205117675810357531632393163378386168336544441651431561540336974941187741531925397251581065832321344821654565099419539291533599435672009291182514913352391706245356193525923479984906471639067972534349302462489317264812218925603145162082005535954645835037729549091354807517450727428659553823006996077766069965368739409344934193399077406635676567029318589001248122590189212093725141868976621241819293476752977406301613001145243537259844359630794360817930556952157514393060437728710987542158823876345093623886468621017982359432761243983924256383985292166110811992801269942038695376628141863304059051833169314117615296617232939202773289775154449925581932515257667467805098572746085975858878584717417496363553650137610255871875525532726907524706826024600428317875524191024195643259487368438385281953193566455709537956414146775871682837459759134524423281002368212278457475570762134896061296554003051223486997338302692309013706764330723524329306677081418178589495031836530540073166200574388587527335142972940327085363520100051897025250631434502409075433650072297272613549869067682690884378341754940893857838854016239257487165394833731654071317419179264885089136438783027007394422599058328626670408611697619301450624902754030154702824165604984474491491691419726852996336053409205101200205009937685844442692230263714827563890010157459764355813241767491459774932911342751843974996476288556543183282612087419503072767726864657593389849726626712201339126695499619684639906530858455443733177445806696099452845171214913936988470589327733695983026149527528454647575006626951314870539958799215577970373712787463423524970215938719006547222912797602777986910464007284579878714512762494874864351068253808343552545534863389282988137749318139096859884262343452274067916917454645120781826107821088558806686434595103037906144192956729220695396584395027383212280811153632348132356459396973774962014664235924781851850226145119490027359579506554035497576987096215002049676472371408988158890165882975289457195331506164841947996944847815117125022095154408095226165907080848016182145611598173152572148340691829444195923359961465074695985849815567680680577618782700304232565617230030390942323361577376349774486116886103427396446141101030082157824000257767470604443683408139727419497223282352708923157262413191927772259863553812630760143169135122934271669825178786900332645169839515719234624955261369038383288981810720827906802)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [401545901518178664796745102190363737949444832248489794533449078445,20203696715578226576055978371225264,32027385062549857801906,2416692306082340262381890442931,2466271571725911845520245135028,1393966071681323238699775541481266995041980,2466271564641497293737410827966,4169522296563682141103287572160,3050424501049752422387882792641,2466271564641623431916009690818,301058541002038669656856261,393640733710023,2416750341606096250388237948619,30506893365320402961618717065877196,745383749050159555478813810957275983949677660618397399,36011990053599193241308,547623098324701,3981650504696469214,295005647258146966304593631,2476113429001218344078231377633,251482546378110312668206818,272039746142385536235869925,113023686374,468448596137703,2416686261453242209024809801448,301058541182182654751971049,2846466286233032426,94766929643,36750256177291491481339,401545901518271456634189527877610682789499612254561690596151990024,309522645467146318597035788,3793203032468739777818262509332,696982703330798930958641585321491863443222,9087618921352024811394728581338906,265987294976218825673774875,22717170354137377332263135847421724,1137534236876143166746162554587711680593435369649477414,227301225864545731666089768,308312834257907733994903340,2109658994280714175353414522673,1388496958548881500465190639003944322733877,20771653702083816029053481523877686,2522033799097200599128036224824982468113497503216298221128429141667446937318357749186498012420663537719821297211618236328,27499846909638843073314955021858622612917958497974759880030170344688523225,1382992619657200783369660564618879442098140,38483200973347375286079222803636375920346460234230296837481025044551572870511795148053184020855798623360712185845,173312929563591148307636715270093205873630175029950931252496291987231661732540101198901972374157639707531830348757652513433327615]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 23693617681646733547145905965071959670069683266856958039390794794770799838089664726667964286239303917696524267299336822310464118498031092320484773612032339203334678584644658581618843919600696501793546832326109211178556194355145354313589709655628854282022033871518954928519367163272527349686693673791026435217028551884554404608465963252413824958341951109128845764121664742187071340553407649051849072339099744695231231088146416255054298212446640890838029897741902458249051868750101281917243074312642421642217112025599813949632840811135781933278671938691919918836790802765325200483640936128687687668678019991566078068050972444234684925251047197331469446718960779460290986735329438322623229957811459158884491192602690957943640045479764999739791273285773235063318793001002754547576880979652033567593616230363432842912265674550922612193615942898806873858536663967569950371593275990240314484299116538784848846790137974071950353364312851923068269888589489163070475611761083714783953423463032298217617471182626608412979655072952740638544050948320116789665478737180366092915952605494663353642296280577268785600299041160677686126887987053754121632331027441807577486621153717568025911806925400758888661811841541480002436445323913030059881516831401371592613105072485147970511886710748687526867060725331877002664466007585373574608940759903824379804594641698952319750041381398982744091698096464672273467750925765022922859371566292712584267752031620576846148872509212532245671940611162539380089398930636722029274857670000115360010720157077215229600122658778753762230889077646707345702191628506948593408225383987223320484099671790770302075780632956044124651938506630165204289585283201082809498356664794407228138220833247848382608393634724438482328625984015508049016280608925158025604559324033510829801717462509170609238911314866594968682853891568264831626978789332990275771452131361651947776580593429308373019265933669072359923872516096740297725299110758214020388658355679051277128848844519327245852169410978548035551040718108560399044437238914921398324999590470910636480254387117998248563156531523181379955486181497983469411962860833186325448117283890291034889047075104373660703069253291519372923196886572340338423391294681978762007412429072182834613194211588503111696509468397719338069087449289301089704089387887166141374542527976435220914904199219558519744100727854189295635412444577078775893119103451304551917709390047478380925579243050545890054520306334472176063999487688937895275565865876423009686528088272833391040603464028105077388059936812773207516653141160519868029362276896472530994071479959995107606801369000866074917169521661136232078112164061897834654202621269218224933684923021406616868180187637447601589957574373189940525211786535928353204231789813476276464392810820197867192197813316907230741983722428824503575338083557904318000310131290114542614765728099133024217823207388347287014288794838600663564)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [49016833681418294042571423607222135980156101860196294052092060,2069121502376488532262019579972065099389086,9679683183549491135212634941420743557280864421,101553901350693110162790566,13737890662200313272906749523541115590641064103,4219006047621419924979259283624,4248716608564269051576838265001,3405101791461775530,478747906763619759244777643,4630230433353636016,297428516934245611226208433,295010370129103360006690995,3733781915305984529824146790580,26947383682533985200066478282840427455842539227329477481539687955212867791,20771713134087215127826616226355408,166173703189637101787670385428721014996,309521907705489559727773909,110339332404,110874171701,3289475547183956566312682211282319930914663875397764867536051449174333,2535609509748563508814213519678,890609250474304,2337513710559841927693408278851,114634299716,309522350427347328759077189,112487012678,115168024903,101209381192,309517775202462680950511945,26947666773497544256751905009632068491023885592251281390597980276660967782,2535609512109710710468713060712,1897358345350397045937897130972479485866952828171339139084802894306951829954042277,37783526058004213340583,114095856041,3733752899757895970849162533291,85080409446555293239122726224929233324,85080409416844732296273599627350251949,119865403743937606476172563007277732281739231781990985362330533540506183568001940030888401,1882534241400564042286888967307182386830835610160032853329878846931332740712241646,2318209121490039274689199886477061712712122537870423032081906252362747022822224328793848492432717547356268925202441551077519165004287]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 1598258445874549625867362355351251846279206516915021672796702697845492296595138786512372340241713205542996654092349256706449708459944861421049129218902047869981465882967909326675410734491864827412940019168477856662588924279364568058282962018008731336549341864273980061296148277404209904298384833810286297129348947925986719066247341550338078293266791561828395892881258249328581857632316571545785050726879319611776235003447559188751893763078196511479764777073509140434995870888157966825699402571833982760777824551715393830676131059384356199197741032458694561752981281387250895380313313917131711369367286163138302303372050050244197956714612335993525680034297723801310610210065454491745264384024715414732411988815679283043866787682610198510002225618496880892066998708558627421775690202817839325251857580239738241450747683595688563779240158779553694456009261427833364178625763735644290258527641798102834107808797106066838950355110048946912706543693272270210466722354239921072337382237192077685129196337459306544858789493727731351912293179040523675944540731805326873725399127520415243230528455166720283149008949877689643908554250836650178725819783631155429351498141883593577541780977182423097134985962047674440658857924814755200338147592590673909891369024860414983496512424530212259666765858741834456861136815238411185680170090434502489883209925312083562036324593880673132694075262377691153130945151261402542928359153666050601763366363935450926814784951274564027816591734325671594818941656332412062399643079353924804366205478998496135677360950575632019396756686250040706976208659351315249324278961330020501610439857729584665090294032838121182335802520928693600364062777757840919885284886124744051141211316851338408084712953352865460020300671858356020845906669785782166876596839896894695459698144025902848920860653635899021386787294893807232052628461511032645263390430086862073329511167957791695569309017576886006142801672470502013462833465773569760126389085979201601030657676273515209591408271753698364412798414287854179148043255820167088588982179392411368468384855202569887375843622086424513718517493159188259913802907256841886040763892857398525172476745775929509224333630973259528169319400089399067506165504868302576308499140383381071130993591389161748543158833190912317614649083381604983273936057741515120163421598302765986267257484285010472715357122426710547190443949309178793062398672140134507950704711162155629936163333055685468938042266558985464289427125153839264743909897145382155664794784630536909351593398702908630996632644778082205756385009138788794309215977812389923685638499976719722903070939580803832641604870198641397088734722278396533016867481900244745751443936709673494390131000415561725615418554520628404815986584005280983155239498414093255790611941664929822624513620483886775418827050164)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [112486947455,3525797111177821447951516572288,401551526218220252885376888880757051045431493694973141357295114881,170161711675713076072135289223885757087,277818063226805817298431785350772955815,170160981320800461591939052975033719469,3773381491076774974126438882050,26612432974071876165585884099517220,101211872046,3535711512562530955135843834671,2416692303573204730794384956209,401551526218280115992441962664286673976179552647458248354255412118,20771693319789193640304440762833817,401551526218172358379301883972435551498490684903393146738565520295,20528264790467216092550797758208936,401547308005898970366202396567911872691660917126478291773822671789,25962752021863400147132921242688441,35340298205538540959489578908131299614738994150033062047644653051750390727,2535592584787088904005767175112,261155133526665655663467465,68086323241406459253417473156916800977634966834616974885356249701309312781497779215339277400098741220,8311318755054499420588617383084147998705909202282808975983721960152811870970237886355120398900223]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 213978666407730518129950168208926993177251734287257648528508488546871801977182915829407765723489800341082325457653273914640552373191144878755952994657702942511180628015725667785497965178222820180999139942602374495899047034908238636394884670771580400607682420880374542134765542427169246928545194240318689627965118788971850376906694234316194514717264795898507694021519296778255511917814965787261959542242763323723041174189902111735970094716989922678438393758521485017766207800136756056069701036080870731848934146734570762897577562247545691861399597039371148993656020408454653292258042556666982119176414743628351539526467093662947550296274098330887909435065632563358539564405958621549634789212858472502718536565565115279326879648460822523002107048414468981857789879220286758033566580229734063529727836758132131868820504710176619511426603294605087247633683287114030066007908184544867906761006009775893499064081531755526163205113714060488565042751221049810153553658317571645860382514600636829859678438597579355653753956807074159651713208840392603091336383001760494578903485288885825844277790097912389283296778938431294854141437473534567262947542334358993083682074005792820528335579010823792072227148923967756007914163359717606484759914098696013693071206825986444657440801266224553410082003039085890391000842914925089497854910932893136075418960342571328902195583051533484433857410321628017710874917973633785132256623398178476120875118191831587790102822150345980800347601735281367590904820466233090344130630723232923252043145509488265402568243866331751496210479144331933255760523919149674752107708232234161996444099783073997735235798295084495101041427931698930061074951528233365798713745591071590454204343673578342556003710196375283742962612400997333594888603673894477855061003663497949442024640973470176835163623113799789234738733709569158515292617818214551716115844238720353220623452876180226169000529332050583968163315034711524083010244931726006681354669637004937829726168314929405849147200036826100029087122856584801932935759217353202474757273103954815509270184094497686629475486096336454024384681810629080459724809192443479946325933482317419216950555474992164333179358751167073916914533328646225786048240437430459659385056553827629378989856961741039582825640919024810414588116670614078095685754199549812124236285541235128841503617252299025579655233689472067000254132282299503372366377372860055521093550924763961159659817069642836417041369577808085525159998051554329886537050321221704279501354913955619246155057573891606036599319071833762781210835788290926792047294501055424223855120286546856398892848646528035235018694912955479422826192046039862046826266485059245089310161848063349536401099540143195322301557598703625989659573811766673209592278890923537485460951298110427260930559003071452)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [95841590329,237277583079404843588110059891242179648,113021459521,102284041282,309522350427347328489659465,3783299521305122741461758975050,3783298311640982981925326920779,2047375331797450693488095628601432407678165,111949290713,49017520290304242966092684146869790454520472667663979722120505,696978713942792046971073328147257774087482,275167477691614204853775309866681638210,3289475547183564214517818306800640117600083514009507980452986299686396,11419370043260716663069387721815708037754199551]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 14850803950130964465586555144462264607981202828079107323737819315782746606221279739434004605438862681241594984772976994212424719201136998721174071402098354821582807513641543162531458650498506163113382362315955972634642281633154052806685836886918368251665414425921222316607347091219574881790460536723281758896856409049274144467031949880962025044943363832567097690115451466653253554183358576342311400617852550540943736226113298103732055649275413803448447607839005465132221740190729041737662008776734346109798802091661096673891150417400425381253972041276959615323091809770095762477962032271238580139440310839251235543088376093566095855259123102161408304400771308646729837000252470127450476239053503790965279329660759876597957575594769854023387140067215824527363065857442259323217266416868280442739598161775978211110727277690898031961421654533607608925222230725068515733624809511467400538043300864239864750691295659667412624672750427656286063127359723941644921841827545090234647368227231140437979160110283676178104514747905069894205565037486400583153773938630985738183186351514971498464325931751704071779096799651181417017203014502458312638731178840410140322950851274601579842372113788749283248244302590893974721847781044926057440194267889857719872337186002056270491149412391704159706848575580599795873831021035168777581262543872697522693175593815831657222558330393864206069608207882562202878863427790675653996370606584527968289839335750588433855315369325968217117916731189585622956485734643724655332451873387103186397343056831724914199073557650023236045252439478492036849875000047862117973764024560883506717632863526164268090034879657789027125106883745644720795237500653996090210548299168903188728051393121132242998696485247584507426171167995297396907627965634927626495006409808659348735037079026332219943026419134820014240238799833521804927643450650275656231702170840601005401837375223208980361610612326291980304550608165092151054104506096785680268322872412411413667811331238403969856567354836558857935639922170144708438984540032199782216000048677900735139338939979528624292190404530698605693822798061015535223716795831097657688564832147492665239924018091710365428587778944267607873856784982298794304581546367676643473723898335532545343074511427717619658927960104883065050794272549373714782234895019539592857649416506476587652294113560445625681355077849826159756457500270694049179915307886786885758091025742811161733755435199403059704718360813413904505529680119147903738593385279584387928751171766103524191290959266690169113637340053552425434479259138862013581957145902723190149793446352745606675717227512597861241595000398144596845758421489860250387073664721329992866264865885230785839411897982837773764045459087859825073651355527787392556918550443610221140307891733060)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2900663432448319067,37339615071783410507379,233964330687431858985564340726730333823,5983500191001124728041531121634292434095056766663058333331,301054408931359562184466068,27894305548517612494488,30992789678531565876407676505530009,298635670749404501880970906,302259202013680962824380059,308312096280054001072414366,93181613401333134115239829275640202555552254434979,147559967137095173201442305608042389157,1911588588438081488895001271975,220753850550859029701467563077493468626160249416657414647106434832165411298989,2139403405146746744934171713199,26947491535489712531118776297387685211818805361173680597302406090829930168,30993433484732839216586597277998782,36750112053307322605248,295011697808224134318661313,2179001774795568617424694124226,401540879616119969360800788668849325946325763274644839303312121544,308312834257920928134241994,30506001942105612290022095569297099,2466271564641623431907956596428,1897362869031346143554649724826509093768603264240459434590113949880370592819519187,110876401364,92084543190,1911591006289756746950906420951,309522645737434884141358808,110338547417,3397062224620361095051585003226,3909566521305734875,3441099793833664220,3909566521306521309,3477185772704636638,3333000191993847519,4558164037853519584,2535607095586705378292838964961,86177914597,115169992422,3060328025496574568637892533992,631622565933907760608991022519300987166441,144237546115305531459219388994568199922,111948766963,101211348724,17607122367230811089945901224566532,309521021829358088429117189,295010370147111160102133510,2416720114327129981298092449548,2149306924869202491183758712602,301056917958749768822234907,168167545163477209314014555199000485663,279293744178296237845061409,2505885650621626557101383458595,2505882025614262411804075499300,1377629194592925852690858708091605994217257,111947718442,115708043051,116243078956,3441099793833467694,543216461881135,268413411801764561581711152,413470488450011326327758643,3783299521305050677269577539380,309522645665377284733542197,301056917436268435808067383,3367343204000553657863777165113,10883988814982949991525647032566044846329044799,2179007815440115920856705539905,220750868726824579845074718631124096607473765201981379973147291147077042184018,4053725690921361235,101210300244,696978715159825763332973810843096483241814,80426164181598482944800659010314968920,4053699314453061465,220753519374912019639395220309278029173346139048366115812664287913837299638126,2139419128709628192471013138289,3733769825604958437173826887538,3367337156567550485514051788660,2505885649293406934004113481589,5983509169005906153271329683425401736223632723906015141760,2416720115655457686389712920452,642530211840993306454961979872010243284871,1328605934365581476321575620068541156958088,730408836248021483981237376480732336155533114813849483,152878096391655033524834200723002761101,2828601454055202702,2079929089491877701312470163345,2047364698541441415170121905175157940035475,13782715402423794739936708293865557347527172021,13738402495404286789200062148796603257789751222,26043881727981985266321210938630077,3060342529211794655077980970942,336490555908031,393664624467904,372358007887384040822153154,3477168178373074883,3477168178370846660,4630195248981483461,516220180421524912612188103,336490555908040,15701102248960151617407992311006613854944763851,2525703573944166763373861183436,5983341552306079350652169771257175371616706870004465049588,5493113611374795839412594430139761685920139027244953247742,267202714319978771687546879]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 934499773281864094625510893441963930249306278191875171152647053951023931727269025954043085057628342798655672528155775411092077714414452201994070922849306197845317726449728173858967821576168184307483763598345749132908859353079132650462048862530264160843544867099170414946223372844172380417477155289070549511777152429420734076635297013533833047734028743106619634066316827378518382382573587273462849597475046041311597629450133714878495323303574565382813292824513318962917812101442306442417455695729082383651054257394073357758825798095871225846377274480534599307987150216141275809144879981121660277692523479174265427361834574377107533620395279774000847323222888062168061554072969198975691040873748443967315611927194862206375658981461202826036787497127201194027308575445610965445515076267702065467060833778381518478571897592389931939032706797070299465140159516794186477744272628318493407896260210990845398448001934682026974098918142921564790844558949054276875081826308331823822471124597944370560253148837413570248149306342991660288272436416702517638250923700167757531987429199467212596705697414191748173594513530232301063926951995757608726172433946377598367036255373754513546616975437587474226840493273607370137279258218763460972108078382773421345992621284940866295814555533189669448518288994102954726210195275165090699642338480576305905826984365621711253010967705786314498452422602367201774671440598206888672059150667518986418660719046091774273358585853545090914750667248453531415630328411079394813337921086446620346061557361635639066214279144132469930612556952733060794771485945199846775267046126682914117907968572022136757501782664612055294295306284715069104870582808936093063064615671014075810667225286925258810996381239935114853273044825545231930149309827490341718750644928348593238413781569718839361979421548129721720619585666942579870087349151642476366837048359984839499737246293696694562762956446010103440240155846767374220621649679583504228009166380329016763831746140212185546563206189066177854830667809867636972658336077078322075462865385012343074810625739917231676210937253635242476957188712545302256134431080145944427921364640164518916140668617994854159932224189421764505738505430752022097167059907642272429068541023587601900443553063460001971620644983793422013245458619752091472315148253656513974930298494782190040913519093226963557403110664648732207661620616114901891000474023817906594750149235301982721971677542755235257766814145779635565808580818241329020585540267071699460564621743672941928526654582646811399409624644414445327549186430722133283772244487073155161304271643806322132017984079759580854027329641177925748604704501749188439033213348885938748590761040914487996753895054573408773555254483081850371550529957983563318823762963773250985921921659522293039035224878140196428491742021003701628984780721361011379899923934255024146834615392731649704006591668235491349218002579098829087196942241929207315348783460967742560314097300500318889614145199098075333324525210721268299885811884379920947205957503519371263214511193654037732090934882274380241439633)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [27585225974511820179247453560250477,9817835170175732827109433073606767,8609094984131907308454216425767499300405387390,115170386064,3981650504697389214,220752525415588420495129130620363932778962901349274159474829729848583342301368,3723869932510838033847187841210,2416716485188577976767338160319,15744968640374217482894302666854972003862585546,4053699299419365579,110873256140,5296846408818341139373297430597179065672360361750612811999,2505885644570463920013420667104,249905248999749882156299348689385988321,137396408299465830804906770114369660721789988544740,3289411365475548336571455830412499907044698956855208791001687000391930,295009779797257605868331259,18554916981897254793004451798469615983517802748,18376511022304555741844574881851185563831673087,309521760131528172884664576,5983320578292067379767875511844826626987622600407871824234,2386991418316611182935186612604,90989360907221166715442637105580687881255154033030,3367337155239348846021986361735,33588541916203553834712629387075979,9655298583894582734454872869577102,30505942512520507894589773817061775,121359984292499605857635986409467614465969751657004108518586341708808115467894156406792616,658861771611115520670695318147372310733230,2505891698350282044397877731759,49016907298087362526758247326747190829784375289133565991330228,14814451207579524333800422583205280225558324086493115594665082655472025435368803770841,30505942512520507606339600282034650,20203716526244156951539152937066974,15700595839005427744202406401037645546200768993,14814451207579523888936617997843915532024520063250953829938115296291442920855729316335,4053730104537194992,18256308063624138000538945099702771,305886274800611404637086196,388074043542374220093334005,378511248613320368168718131682795930160764141663550000310842958335]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 4705940587385070855341596878068338731612574848983298937821548908807192159660092838916340570407960008717912588235973260574072735684851091097558928121227489416021068608568500923391446154419163267845546566360995178854130502005670574691587298346775515479040016810392620745358159547779447551492615512742690093638678907090080621700273553179304838676920513895832890813897254618170142822063473650747386249461750210219139025514370200633730945111379769825222933211417008815162022102325449912376135174590796491271337288711207370537515052896265478491887360274109773068822579521839986603091689756522880902164892401685908197881490273004393839113527613837466116384034527581975600733935932016298609486344319183221410645273340628995735632683576659534314256922675734268656162428543143263843636348172362936385108956810927611125754269596221769156502680481997616606408439104503078997482511532312964542149367752372480163585991116311044183404129224725430007131459747602501361535594333836809433676519231350059441610322415312356789933841000786352423522266111793457964421913815723066818628448818935818002159884132963333833832293047496409577592208700348700303932125904485516478076245597937373062663995206783446040959835943268363033381460473400980040373856921798818139827841314450012989985811731660581054620435097006169587169123973346345110274148718452878188697939198610393503849970841232435981600243871213286954672717813982211031446004621841762158502553082523589292390721035036333792404782059911742027928226364926981540496886891295411579765962925677102043857392259842023085320347911023897330390450333614999124738821534030629868167443386694846864091189617390580209054600771903382311419142159881948211543347139797277790983156123463681937456003668861741398789631413827985894953398661054943785749323296038694153979975221664520708047965217000349473862886543172161506640202264149319280918313247850685534052725149278128333030428316013563081401874052546077173153145483044540175405374007927320965027456194169961992953731564791653057513565983932731699176314844839512813744053209419609071077699205938000529872771273075360744937798913712969345658152990512036135305769204446658143830605429935961510817408644715746307545092358572679877229141832551324534417942771695150578367309669460574427496701874492337823869535960822922285497713103632368761580452651394953938617329387983418480662634262568941533468205030194701547273188775766027855541481220666105035590005783749308783123288299443203713385011710219163371527452067981092487384347925833192405938675309858998687191694071670804269931079466006590932835492306828039788977011452542770766448793678297122091255580205931547468125612253418793484109040407729399763720265995676828377116966719958915530408643456941058231938330828439124690987223104095043924461146257440438271294285836815210402416904811598090571215936087461386432243640237688866994018392905809480663352)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [82219102192493999659364072259911539739536486703619,137392037848919196424077064078554914937879530316299,3289468965166634650549003421114860408868656265934530315200467028288018,11285505689019094590155524612321889694385316378,2525703575124884535462131933799,36601799413621196595817,44214751336657546254904701072060018569287255597680,295009779743183624014013046,102285091448,309522645737434879845343865,309521021829358072054555259,116241769084,30993433484724132335303426693505661,308309292032646041167405696,393664624665217,162183341597361016073694783592749638276,5709649615979126968417919646937489232439681671,8144330680926945530764863116460669586691845174933043863034173328910493540095518835394867596927900,85075865770822368599975559560033870749,1808404688425234849726520638508594043885582008329226797544286940198948440659076030,26947329765924026861380020852097833182986055231767893572022470420660921294,516230216621349077870453724,4110115690790947402684741460958,66718356938133147535332960113030615081835573932989840834497208148428193991172758773352154497965794303]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 2722478117416275635546799339879666781979334114982093898664345822099063553012062018431947892135345868961020298412234998143972482031467803755237992937360994395284239833062946016795202625919068262685851145010837877769030730745879414375802642740647422129230499154983407017476672838063348330081572222506615866366620963017024630311341932362520874965993052972875825211493396555838580205681953202702397028817773931392467221375077867757595933723139364676172879725080517204613017135498621241415076778285004139816795714284990386902416972256804715272448362986017592220084733138560929955208331549815143864517930948954745195809557648420000657267024698513774919208165253836731378886513969692240369387776724093656657343849863994937176993155430651779508828607002902949460838089578896261427162464158858354020903309366555738515927141493024686533300939551961698282081005197232225846295200561240597002097203614232834277485071558788791329565722276936789569300869629836603278283150141918931114013427950094202954667430138576437463518698012998458238952896407979011895003014691431989784105169375958306772346016699690882822578171923954043935890335196210602464031702878937108499088500970874365681572589014615543421630504116421060623243072963580867845352207057852578547670332301623273851897167280815151851205205679117003954828408212495684779346837328523893589568992822046544310668220144746184889184605577654081405354680763653576691123712464490586413306244754906505454084567181525092733782764914978187027575929477661855138495069239397008198095446408859524844667624055978277889086877870011862683817691359228512833988542005775923043963144862347159542498787236550024900651364580423007242042407013231673958678442819894546299314654959932206183474105086160130361585975410651054105382850776768295499249815817731770941628939058985074029758524278425301737028815159100147583212811748693920781528598144657116649318625217942821664373706622443697092779197205056018254800418480211775205710816657531430638428116314558860469183726460803110925233843501875179863965953026882623401845132130402007936387076736206804975359164570839840865025006185666049926358690573704252417981609944786522653742089978276261421891251413012629875407780434227210129277810630962856929329176154439396412269184786687574032777895434028451471397884268502927475542977587601243533870634328305768939436542207765181243247426073968068471003303578874861809722527781880701165293346491840478577911800222827520613075648464821237367852739846759584085409696943074342653381834553290970660194925334861086207847589952853380547905074693083572566472924229461090788365645760388616719008051345914374038974386399813811790550932420985217396191648594547846827494910608081437565040990016100168231622382968030006830278038070800762769332736652623322082374932051239932204849824860056518646479210462032564777525264445537451808841412699475858250211881654788)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [268405146561409287078224918,327668424647704,308313424607732700926583855,85080409288095339661941498308821918776,401546302124581418100476034166401162017866850019438143844875674751,19797969269950366480689589485347971,10385792148216774822712206363862152,15255065550300759433314986623613685945437201550,111409931407,295005647150023187557360784,30505982130228542017157719531496596,3783299521305176830838654837909,18256308055154573659469040882066584,82219102154355119548307795692255827705669748401307,58492928645972421558100986090490569884,2535602259293131199588933608605,75532071616297486929004400630312786777411173078448612709246160,3289483774908296970910701751893946192216626383296371515875062119179517,455773889440793453876880639,15700595844987602821762966568130478438345385218,309522350427347330101257475,3050424504443899282153278153988,658851136975565636971691910924628455466256,116242687249,2466271568036058414288235177235,113020544276,19797543371422103634332423969350949,368633399008395973289597408859972888888859978972643550886858564904,4732879069216437424078143714161692257453556642073490892094,2060165571225781357523743843648,15659604967093457588579049094686018,2466273990020038672796010554691,2466271564641497324523736409412,2466271564641497278341832090949,2466271564641064912986123674950,3356914906564301039913463869292203917157602870337559085412567313163605,854888341061520011152530276493108466820443,528176061775805916302382170417901932782941,229719520333741153487627614,2505856629907692962595205686623,2178993308330280545306609067360,163754921774399467641309581929768801670591661992518382486051680227456738370923,64474616915991932551652431732943758714,628619994813569410913279474578122854447455074192598396,15118200708748064102594443419990095850183036720733548687002128831498081269387920450986,166173703169757516606619419363525043640,308313424553731295431009722,2228553230422868340097043965382,696978715159706898119611463301403809293774,165506411576917374084186690055894607314,2535602259293131225977212675539,2466273990020489103136084239828,308313423688925805147923927,15659604969511309119721916924143064,3733733552221550857218802984409,696978715159736631650144885105955707692506,2967264594893384875254834011742410495883514442369991157230,1225160094821596387267822929778219032389105,26947451087339778905680911020413614375095819028400092628334913068208891391]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 6828825517137320992381385141713336923656614688123786368255580379059548267340164937579415108545634476186218080547188086114388021282748508049897813452384295393475292021259805398534296375609961115560558236371546731161622973719490608106013403918745633212317855504796965358011524544295320379812490334036093462845673533586242580480712620593179107898323919867419053204172525719849972064990956551841449450622052221113465701866061823479657766556287152230687318352899726790297325653411378335714377084351572568911380964747498199115135392364091297372753113389544288912149064055517740529250024096765013860203480305400838174115365506951064982672582595113869154174552131165160217951745920844259187949478042537101392237037407318146976931423801771061393773343933062226183450607508693223070280646368933856222489764733561974231376246858835599190536267513486715762236426768807504990631381462931091984631347623424492769115068261621669635178102004767134465908928875839027205151037350091250579474975104523371576994032276630567601661395171065192787011468644935890599940211065255497624190852143944524022615435310383846565812539338981485119948671632303013228040909135593956682556551895697342909244406017185724186901011790621283040701953303974536047043214950842328666106036952851949969203738412033562255084108602741156379854676568386415525226028185455455323406792548876787484723677208524191386234076436690733530561694051510135147533308399007641597471974284899532797900063433137023768894203915394315662358535482751590640398456229727933714728394748004410078662446300877413145866003412702202572106341197981026195470756805320994809641093016609085478678710010108750777286855727739800185925552326480983157994483504497501774614660279155444846077704163378737887633582459686908831420235687419467875508722857114240398265350254831531362436193711831249189037870408341977565522515656495395668344441964840067235670178486850521231422447876609642434284693935595678485204443187741033959416984838828050780746111957131695899663923088471825972513973035899775667672758758769807717623820883483440727213517200288906560466306976467790906134149316813646156116230171235026917941100702234887079668043898434405513855358860588633595067915174469275304561721738432175601422233583893372485813377882629503793577088888026987881727104833152406952878650473357190702616675314902962352812855436605969210503797946551595964841882583302773378524089328967651252569529045233621553463319102935540120890593123103627764267286489007313424858402102486534494517756111019474820999715267099611536454346048158307198297928770716038459239468069123813078441690361381107812328644133924083203646193075421797426753130257632032685407084737154017263393420585670424528574061906114022730827548666223783025394292061625958155269118630651144654287295580198265963499455423925222367724158491609670222440382280502000087857295511663966517856480445799977429246646714779742904729086733584930817198905366901062996091882687870609285972064825597463528872)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [220753519105274697523954878060173089299860523179403755921457461502697139742222,14814451205771266898835388412979639386141140139967415262753049118963575823553842980440,696978713618332922894503631139159767918179,224374120200083077566565350746650273711216377827529002615174535795719511778939,93547211888898570501185469750921691437586031191686,295010370147111160102135431,2228535087975149991943422387850,162183341399226535834096612126114096788,27894305572724049225372,11107110622447792616764323315537388007411820195,2505891698350282099383929153188,1845483486611124631790340498774012836486253408428084938468249737783663914977470165,35569466286038946719447,5983140976913305206362129898891201526761970384394504021995,658849143133859179823835915022408790714351,2535573241236033216411201972208,18256347678913287934654244387071986,220753408879545920146390992890754452023023556447151910799935470759177378998268,8544942329150934255738753122078783799182084022728395698542502190131725130437535892471346241349631]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 1952107585183940751287676072557512270179233689893946585155285833004732458534952310829134131024056838977090406619784650168265221184091919656918971315115188210786669982780088017270625311364193631923532691861891776171348925809574473924329148637546912705904920652496341192858225070998281327987067682593885378899142158845581794289031640706941132447767510579367497858187449689552968901231021608693121536475099594766035984875199662513432396527063709061760538845383845588109215412643116684203912946832177305351218391688992771484868123542039964365469103063790082793087317546647011833754008612963505435419794267824736582890276042450461430258665241857678941494635102878614817621711680023299395471886953045004069441656288415418135261412590720884157715368024577011544661278515537166095918453329431255956428215785638749898956607601717602601641166011530235389967586579064179077410559713577127726323359732187582763674774145989725580785028295377159061114617117312046622299677774268635040797834371747242603432160337813498570931299826506632561478989750338920680141598594618971138248238493667949934947677408935676090217968192257435070631037388494492538119378354478939457908635112350400115919335721567769899478523221549870315617941977624789968931749248701158492252872797598419708782294228549669596263002751877631393973696696508743435725411777838024554734374065040048357864778804230654977082595314719551010246387181024963973503070941662224080881590319710159671019382801477969231489987436937171100163959853268064448397200905372559119253167874450742539405782019074692232804123350095839645215743432877127738105713615420408217379532267659637963124895545635217985909633431325115812803431749369329834246478033011249389699984371248344272324353212667115552096322435425296996762365039448831579050370541306673278178337074590404980959808620418947054398891498895839341989789520045014561531543594090636401202613186901681068202117912447034025018436368122787639431078322578221819742819528264217759488663813794714109617332152147967965696995887812913595775248358002057266871317036521084483706625821235552010581930970147858588739907597618187238448190536066860442146967263609696582746974573872975749956702213667575918526898624099009020179650859244339687169083343119213058788336954790095483223577207440966665545005682956955808476326034333940065196338749042227596346637019245995838830800650866333820030123610618849411885300894980431251829013464321476632366457570226201831877683466347162781381917900702141146403466026566313807980430701294779964576943708200569769503115704062573169412048379344865438290473288479335363217570405536942218609233347679363030518732746148271305468868048349524143812457541971021411400315332473805159947427265563164426426101600884340518737537004020848474827768715451298820629281734065348054933384661641179349970244135433770934151874630428087013651639441918)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [42186513199007738012716960768879830607912299342483619828082725,80426164181598483535150519161618835532,42185973751597887160077751101282834086870822673546561656072269,225278745924209549779069788216098756613376519928748573375469668300492932524125,1355834505488537336435935196566391429310595,301054408534926234663266437,49016907283108796417113473448142473966606432658410361380808843,27499846914578169941275819145254272550651775198176950690967897956411910295,79295429775667598486900273818659216851727010113719,2149306924870697941359091394746,10883547729270300072249094310959124240545261837,2466248598445738116050577991951,4630248034129553680,2466248599036051936410014198033,3855518929074497812,1176158104351267937225403544191090550909208,401546504463332020686580722397201709092323083222271176865550215456,49016907283117200185381635214301812653441631353303900145461539,50021464258107945132434652188243437518644031345817591366592814,140245480879952466342168472090707634480,4125695326173931825,3367302095947641991225313732914,2416730996874286876257057122611,5983536130425367766835511132771233948543855438259376761145,3387273555357886358417651738938,45200429442978473074996440791047349255797051783547237568227662,15659842680596105442085650321680725,3837508939079100758,3723878398533872664338930379098,22717170371062338806881139238250843,4017683700299802972,2139420337929748923379275770207,3260977809439730018,78433863750121253229365445259921336675,80427868003075456252084547428352141668,646595003540310609887356344650937836291794362492561817,165508845783009060923389862553092303258,309521760131561166825892252,1911591006289756746950906522013,2505891698054629703074910251426,261158970269176840963729827,1938413869772337208350387518335600213240231,2060181287704392399250813888940,3356883641977908096427528249377902940091049528311010417240449221274068,22717170371062338806881139238250965,1165191298791781644485183954565473426352598,20577848709813583667512945845761829691078012667732842060901101658535114325458970226074979936318152674733681211601029490682347,289507722967211091541337377278679888218422401720308676275392540354685686491644,4539841754612541949,4558194833040484863]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 17328955495422303325243453766070767096980606926502381335465087651953888840641429274925108139018397117822202119575404841748451098876768182293077343338645484921196734121753581431984263907975117363838530006853525402959742209247546409770940354695294577265048327977674566638282135450502598032802683991301341340260009633711730829387429662802840052946558153952674648504313126765388232278794421195880525848617643318380568293186806445979358797819039839342380835152413261847418815728695013309651215036007720516765552829016491023478585322270866950196213529974441447031474357846059238832173304721195295747510080231691986090659230744080016793730244624861361248237679618511523420560211850529021790673786732309913062368292512196173375948481976656469545721790181750253935812803276920108243042697072822943001819617449015433055830168771014851032951783882709476974182471523692137951416538948478523587173911808255321611590679964352958008491854070674358471710955785309405183606854346956035376782162485909680100711906338022399853664755328676893536899466404905916509262706485694282769841691494544896853971342878816375234435966512713768685491591542148433749840774981299983552493329102468148112778129370175234915741565461015616986249024450497777838004888767477082418331306330811595767877994148699284110420524010176232718008921528161589320072728864097994407560579131715806754775050075837703856107255349193082675805330659714839347202816529868363613663282988094906350247925498271588413299160942298219261737855743037548732037705316343183364670527423680047444271556164275392197289735139914218602965119045885785874998445958453288607778996116278205240059344945754170763291728307064512802739096163227572494638966461548579375666811915973502422999520589375030326058961809700074428798310972885306905074358144696464695995570472519712645057883530527517430307154218975272168380195335880851673681441862156882053946868065817264765018339697965553896713557014011371042713321915295933983780917459239215840916142562944921514692699357942466897229188123671379221252682615726487042722315702744178431675471179105398970336548053227043729322242816882714862502867550666857433649000368382225167066099815866095055556520493539790061637380843289869270854717159516430324979236783592092863527712197224845859526663831378410419018755673567862880764942640553486050203249875028072993088034932778834507467401056476824177916655184340207459548954916898061627848473488026877930588270895449744202682565850533893317158247834078883916488833893222848522513445766302430778089566572855303248940997462462862518287836475954903615366477934318625055425015572599179469322418243415161696543511142136808933551809628667866168730669092780257336189498065730606159481931910569729885340005192411144473105581005388855707641205689092493662951222759953591996693997100327867008615866852666306309477801394495481749064697620119417262771625522721844098006973960633933068821730107979743239596)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3289468962754805272650130785711202699093320926486482238301440726837833,229723652836803212342012490,2228553230421985696149980949071,26947451087339777900327910307438961556687020895823491220281662822913714954,6204272363377469660246420330176442505155142848585092180761,2505848169197843091267099699995,220753408879568958817057947306686062735705413015959465973014631615455193344841,628620725876609398846064469168708798559346029515909987,64474616915991933142380636037341391721,4630261234711538538,3405119383649790827,14686049306118177408229581032958829,1808411925541415430656005227111161131683708060382119012176801116797341310415842264,1808404687873095137045154827411251315519554575639583424214320433089982840064060382,4477393138236844915002948373267455650595568679448273256188609622652148638512000812378213737143643748910574591]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 13425604410582853132282927857224217343882098785399102628233191635151718174332150615555979754677537103197038551008132639263997922407972338701196951045944496587653334125452005303861143316219028668397227334974206130672625103873168103271766182593905850101924653255012108258783546018914135902686109428633332432976199790449410474336146120776263112382723781635359779064081165488235964898055729565166440628317608492149751150923036768122616731452803192614848462843422825751964414716894287224427245541695918954365669775720678691164948184046963952471663989279617050600328790544115750437750445776252996648892624207419344235787693965393853115464317547557652928484099081276523402987276536029863251187245025671532808844450340543814351545774889102723652252014989502515873091464769006870784948746978958957324617421358150215530614355258532935917144600829653278696714700067549192412280424168177485917505599642605472900379750610042198531342429983297215670490130481228725980575114591753245041332632479847424130218531500049020980721219108991508362353122364965861693612552186225524197735547404105084845187283199005384188095385127656678412042458692853468123905585770080208630735325278836222728759021307009056952396505815162101539616644357530275202622167878829252577338107422826060798425701792662886989854809225957190163037772333593577297438133226105556538262258072412007033532015335492670590112171522950549828797763610710045965074463018517306289898115819041425529548733344810723917350705462920324527258679098523761353112961199213600447416097286612181498232270187124050172680146361005815225514171471536281394701186019910863041427722275233344432939770850663519111012373626035461736866440105883608179633651208643140051800926416170311794426742947158034697166547903443194546795918277918426881540502727872742992408743004408013057810562633375182505303872633592939079618641723080533925370538191171838994409997375846233748952569865574573478176742967916364517113715654727768156935503584990130633990972267508018398124290292029039010392274217566407322494464437900470910059891031582903203082407962483488265571414731155833941250994084328051396952018567440964440133506680949982639662939776170453911506969656531687200896057602247122753214465709900412244742016232859485055452192576136265352008298773724045043309585907897153031521062707820621163150504290480061045777733589132704970960278067070366649038550070814105844783002436676132476366360186407448073622578338396826365972850966089626208106352697270293964880929854886531429792006998452874871843686649786328625441435823786925469659639866164083928726920819432266188788114687447464203920697336688281228444222784849386461938286007693706175553291189006202188090103992718661910499327391515479523829361583383997903271756432644022214164291385477861814164029342564625455155865354607907215104083519718659221145187101258040042620861320403404079420)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [5983509147079322362185993824076683012687950694045366529187,696978712888096815043700384670390925536420,85080409377229438570808282338099342502,9679617892537548643416815179381971065837857959,5983536130790341958763292889650530335856097343262997916917,1393966071031929546616231770352971366575353,330785187276498868298474933450482178052238149692127398862709730573,730400430249640710677368736436504697415546063014210832,3387150241382492785279350123793,3289411365475548336571455830412535796687382807664227667542474152521003,4486062470865825068,551988664085806,43593123530927734243826393218566411414545034421307388690312605,26947343222868934122515010235060169494465954957603846630185196343704300974,167896649853005183179062450801288744845524160553439557326642493172765912811192448270335525072750190383069724934277676850420690395,8144334748035887267247461651129905831782523458677777878111445686702606860699560304021350260190719]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 18487070127450368870888561915100419937214658158865299527760937746016300220659919298880735500441888706582941675327069408108525621962296530716397803057123216464472653140243995172254788731930219170189647630349036366151511055674709659576662360416394039638883634436322698065937383767382200300980587604981512102002233092569254279261393914437224653462363017697146189705215789584594791600094675964458025604870840144940017900615836236974387789649695505150386376988147379546793725389345944162806336895181737192094916316833871987331574143571612921076025309628957277745426205945676436250415920775173882414202264164779930908121957043814369440463078700459516948642892249778319311361151483923588621174844589553491244364873738145102646198237223049976547045287371621903923211173503194184557810252292781909914229841250253588194922356359172635967201678508340926180465296024558447096322764806622619766186804723781868393228001254706957727834680320489838835027931690699012429295700694073120569604790032628009606474456494616026002658651685490022240018399669699832308919457408532420338844047868981360930597805029057063721248960590118718590362901804391926376785982941771257662868909763035561812636351861435357877406688595737351227558962535420661475756286169828976636261118250748149889577417248461425515279774154657600201564528274764143547046723333494671267398274656332915331070764776387747361030005477339579179714653466337144610238825717152100704946421989962434431235018279159607802339589814350440040790420909153991567197912332509890321401210026598613067221712068934871824171867650888107273321665528155605563785795779103123876283484878099799194000327774988254166542446018798772073783493606909445476059582816841141305492699574044997576362282393210103090687960317453592840119031832442378257204085268905476590133580432546330751472605599138175525414743409887112075271392084130046696759786652499160134729337315016479408989768323571753856455166556719006963219942079718830020719239655884486961714613615996165860071869168223782845300467686203379128374062485502770084422657388380930804905937972428345623110353284653409364791104772390406062880312098605067962505771874011486712231389869759008466008888025736077275704892780338632674421022400196599775352572003028614174988347000476991292505493581213597614805141023463342405612043765515254588370080319433015647554300019306603655052480559644535251527336974531422832603797615563595752800953998074997017570756150226563272606847668568080420829853411075704110659312120410785227300063536180027385830992029332889724767200118835535882185984579619386251575722784119158812653413020737447218464785206547968047137636269656815463790834808319757372616702490691688802448002860889515106894428389396813644740139665235792404935569058471383304204682578411989836843870216518333122333682699460)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [2505885645898683543118743744094,1125508630542748276534700329076142948768657058819747524,3405132584231775941,730363888783362451948502184923242373872310836328050559,34399838300349620723728113476448131,272040189260608449105833860,4630248025539620741,336490555912070,35274390528624593088391,20771713126832922124148122482257803,4323721752277725068,49016907232223327999389199095160741969753837003710624923037620,3723878398533872664343494799285,2535592585820268684132197248950,3723869935315049426208776007608,111411507129,295009779797257605868335034,2535592584787124932802786144187,295009778626020415356710849,16815404409903687393688016553646282997443997640,14814451203055512303150170323626983293541412341311956057433089966497910348905905270783]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 28119412989638096917410556440192177083965577053842457145199062851239854666795877515394761064924553542449980541048075288445063008249721958462029617056901515777820504905475047968229678206300383472218984069449727074288169491397521502245815704866397339423711043671251735988678562841658318215778987906291615224590528256072273237758581056808200827391280318000585276247548476863585015745211550996990568079317493408391783376794462618860533049124810047260309553826107301234360974569880844689537526999383334292533991230041763023666511706002832050459826319541559821726150377479404442487892409920757341316666701705020722656507606833860690913101265767553551482274698739370677237665391123068081685798884398360231024542711966410949583068576043094314052611886015150974688178936010530694062514231665777955338204805718970467088546272860235289352797333714478403389784462501790136201343408130237840805058462043927902622601967150068947062168905824076592005253296011745240356035213489233032059566459179923881453806339324548863703449695544788182144386083571045660839864583095851637378230954857542102670000418118196545492658533691899622679204202425419615004221849085497787441958306966111971509641107754979036942227282144287672352346809737768487399303972546203871264848158174722870669333356717356887264501751775547496135593618860816571160588471305730429430180404080185617188144713596128812256227803350074933980602670780474616608780367033129526883382051320823996905500911774266881781084737395212964070774368808903257254534897963942951610761735826334213676005852497844560459172733131400105612040021699896406082723665967760628954943230928750523024890003800296175358318449313650892172609762284273371321691891699152118926835849646653536091467839474936293398941731632744724411201197093341145927357349941412283699286733622310781970055411228016168446980753819650328644849290619983938257633991097946258661871682917825390671778993825080947004880715466729031733702385161763967534708977349511626151454632941779613904268189594911581887469134992345173544244201632460013624047473484417055408466296984716012635068069642414944821328043582773183195049172514362882028583116678879765149972498488257439710849664719568801369631654698406624107963835406548834932826902356437184008751897321180367174896677412474989286664195967675844755442885501310498112752173562139458764168540877999016773595441383710158392492892509162596955594203448390235928634276565687468974786539146334319052738782081061992193597223091898080444222158728482379382776237100276749360839185055283555440143517613085118708830144155556835478461630830100842426053686094918643128805263302144139658113136482568589496720596951883078861870446948133111380393711492207953393154732966909304853409542204610507068674648249357689223086291256153344069410268863987876284704133948078743418763681108261175419480579577977605983997)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [19960169131705718057456368527978574,464033369698590,10385792148216774912810595511841057,26947329663901739284629582061649321593583142572492096372820998396536074656,2466237714718043645774659858861,3783299521305050677263940039086,220752525253734937088573617693052310856065611765524928206406032583867146351040,461828554846755164491035075,121359619612207794888658415650766439380713492547065115020253086777205705454144621992128971,1808293405328143027884033763677517045048317246824228938695544055692890184148496849,253902021222753659859349970,253902021312825652406759891,464033369764308,2139382852817463438285111964118,121359984285032819388766399594803720352132615442453536085735895126604108949256323488461275,37430888750916854817772084469354866704952186423513931947837621273112013937697430909238820817871520829716394324479]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 31351792334945564741921126446829248187589736113396571179414820849812239059664288993172488110413547474810502404345457420398600724571500497562424452840897812685738968271903397919185262812172899736215099252307364611600752807268417092950359492642549022293056908849593451711425197869150993933919608822506783511250237190740012562684282057722074341125559658597402311073613476625694220924664889107427644794100590773685593390943238430647592678615603057985410983384846095534304111141345500290215548858994189708851538894169139030898758596960732097859809621650267246858476408165003260117602283142433357651621286482697150992683621411650087553618641556528530045687097004914886827805679533821602851075365562389981770296563778356069275756521719611985515277579272227738036251798756227431383248490357823685892958170283237341714814880488871824243781539818294673314992717559030758324967153802314016785457603367082022142140374192786643081761606089131558523581970171338054060199846587475962778206705070478203045787009243714568397890239348713611003166526784162107360859572516482193449942913803406808600046666112511732355232888295037148059870620264495060938846139070100605654323268930790992564245134140508285093782126377762808970479205730816164998282930043411494186849814980022937691536222351263393660242546792288671919053137134967782326756028829998726635964532047267488308929785955429447502846255278409740106972969552478749453849594434231617433411257998118598488338203534555567881987847024956339100941855660163227599192403659125644100251804323167349974434533145051050813276306798530439812409625372124081401913975797962717734615163357924313967842494750661360039754349041261083594992519466809630447307477861988229502675043091516958650016781607672902574701376528298114632251151685718863068011519529041841843781802196514583775393910766235444677703834309827724731889063873528538485513294145343665596834528840697613780493294546622167570300899805931312396636001206742671649303335692581185401594387833676424261591664845316257254333739076684812820189904231595055744976557081758512414726446880257801511820439875914725510296417568716691679790985228102336988027718881305327183885445918776717780849645314591504197976057793412987168276071401865809370766144691831185571839094153524781615748415169366022105151337893177649650406433736808447986649341737452345306452987346916503651773508968113136498225364150254007661062885359508164581455696064367687794370216996420773791442243898040423555489652812899291645233203950039171279213550935514065457010380627553879749020397398522184414665426752532302504368613416330235631523724432611309696837129728512696961232447789594952306557746377550976694760772504126749938200132553183116020734735432727888559639968631255744208354162627417643446855786332343219526363797407601493781819417307708716735464810364637118610729742341402330024444738289405)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [227301668694507496554771013,2466271571725911823529207935559,26947329663901738597972804165259877204995828895179382672395302242175070899,11641631523844582824851730504687673486762193606,114093634310,2505885649293406934004113486607,253902021276796855387796240,2178967920740494672309856383761,224374120226964019926056470358714934776818652090156732141354509080546993419151,336490555913104,2228553227175755047148752352146,2505885651211994240328923132824,295009779797226819544527769,2047288275071379202564536148503400390865832,212689218214041012613627259220384560045,168167139327118250309228221686038016942,1838072793893990062238856399118367536821321686279720904025632525890121401710588908,151641678687634363975087635699150881964316969579519]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 99345087638252472395154001076978651565672100443159369348721394718431596987028402166877492317159451684687714100522736559557030180321202264476135288284126923822656878462155825367195123536837533725766531682331522825699542598242913478759921927379752494528515190896623351802230981412191397458767122526544354857977553486343731932077710854978679724069801403413153559609894612379704620686924394518204316059527716628346608762055568131977935878738900399819144192086964320900703017467697586753017422382617617139906725243846188962492960330834935131437273197690784230064534650979713661354805488422922191742382341390005609207283602650575597198995252795385947885384494390761891586906438691513874780455138691393289453945562231450776375164591085228761519279048809686405936020352596711483148353700786634437385303517059156721762806513916487189673008952588139940077508508122836282575160716070712321267121231506501239692337192741771414507234439144630158386396930761807656033240774526104108936383952961882855767595928148138910791875396476586800431045340251646906866155805457712217241421166338930374331737489264083332882543315489679262725927584762877711401187123665039034247205853871087635017536743932894745544314386898292857005075701570538982243486306318771574203908478467285249279502688849443544872977245218504086994218033248961967330460721048207073795058253468705953089587141072484466293257434278197576314455616735778257808553000092680626020608691433619242622734418670425724194763966185035253950240835179654294982233737799508547969085689599039311887552176904286983188744720325902167818964451221984112715797075118713671643331899145951102153770205596196480654085582715504382303190353750737947759761534600838389305041425951070955750089744930286871498255251126567198618301566165795047211731601928241720249915680932476391417756861254738916130934260161301050271097715944371853796746689861822029019325598306139888316212472422418667835205973552158771205730584887038388944203986926204277538804340493225706882324112259213554693226323496804767394165671151708505689436809551550706088125699268431783043009495671020758981092152023152703911951099027432315455814416472927484865300268794875035284350280127965552863079399864218271412823700330542533199475211434963354499378489925821749960113973946361549183464454252221750140718814164613413946036405514945403173375809817207481317540280434290472680036157709857921338064153158047551367830460451463127617990123128590730137976003568701372899159600184922811504969383997393415899327657823358964597326581817417132812898386829783761591053769998617236675440865612810247034838033431401544978296634193725868076209923656144080163791618136991965028953383909109819216256899912956405441011747983594989778632848964098312268260812068278222868957720233033740597388992331118514251453321557091713079602499679866787561484716422502441851539668962352090488772421)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [92083500102,115706934343,4630248007016658075,3377240671420984715371491243193,4485992089236026565,1355847133884812643662615743509768295298368,165506411458017094789034281427580106051,30992789678532008598214867998979397,3289468953111730064882263180188576661553364362990866964857306803779017,29517763210385475909066,295005647204103766481155531,4630230441943578060,2525669720921750189614031713741,3289468953111730064882263358610875791419100068846008676085953300968917,220753519361432046305697291787747510711352482755342471249234228541830747305438,1377625204962054981138424988636404317828581,253900692985116129179121127,16949894963462399488485355945586209920229225960,17850659854619059009275737274332649,3981527350535796202,3733781910583041524623104554477,26947329714913988210709159320501338493226369987302891609550705246712542717,124972127893364705967815209285264568880633238730239]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 156357785542519338906396424117108065038100736344648064588564449207372728245518009260779127566034736156680799908868185244429484809407394661226902507068763766719240735517757160650493801487242455750865827555227006377509819991752337323529669987744011073854889280469087456165316446563176560823319502879848841631896172932783573001966895226312789555074431618832796786903728862976012375916828005977437973552121126063698265752539812489004935123488012069084241523384006182987493691001053783274890211176990680703701651563029166952191960088576750076325221259564244808115726327247842253957228570351610131432379355787977370878969001127220135251645639192913042077436169201146126301820761491336202729918983087802367145240264701884518379296491713762800039461737275590926995669011203215613860578062803213195687715183302017736444818803094316956820523416729860379867430254067166962699896955173615372578590784427186620345546361723219209464573932975696777838515644124576175408705175160485938990484507504402006181949713281269100227456990672514618292872223562916488574618278727079112137738331157712376514309918836338929508751941481873799320473745960426107806502949094818458997835900438954665086150783011040252590253782926963040299797942718374478728892041240877761889852992883972089911390018762117664357805323578455622304791464527413320543356589277576546500233181642846960967588354184412592037182883777679943485004253930813522137922573629677853999325546348912301554988308974581966870140340068540582632010932854606265121291704901809242244071178559038162035930806312094753910943524916860012488006762802189693411025627927479334332061549567231920151329086714093955754289916248643769557785738152910108368846889361630299444625217414046339110081003356783860303023934361512660353043454681457178350469738904174341261426633553283532798255426127736558199717390002184959709557790871561409571096568074382848630708967369375537873855778403377855785482206738556249318995235738015328130710898033583907716218252630526998811085510206782192141342186269184812033577045076848072870963020150529415409822682353000618333227947699443154519727546898958866174843016481527236079787782159902951443180979792406411306767355195498816726360149372467766526058755581436337139600023983902467503449918519436998655768369154894361425079728663258290510062920279470232897106963923692297924531182329204340208268970850327928555458675535629515527422867329694843984041213983730208110038820318909868485358875538036445482517677459336989306175394967182484273146480554992305987951067367792224932973283045193588731740217165757340835260894087365708028972077906293228404225567693853797517407833888893485891392126076083051377971464324205590846164706597494668388090504460847656079680389737805466834943342697965461782216121614159008771610851272691948054879227269308187082337315983423519927037237189932098767997022655134443416355447151268189)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [268414002115584923433711104,3343434933229744731275145693932547066893011934318247646217494071523083,102823147276,168167706273830821572112055185643943698,508976661703661302822221588,305894244658814945802499862,2416735832577565314980130699032,23762162853617411602204,460790289940904384545910534475706530171921751905319003072038614814,3723878398533908695342758246175,309522645521213707139397409,2535607095586705494855033206580,1388514242407287036383141934386240308656000,309521317409670403855234945,3369037809536087938,2179001774795568617424693639043,9817686608908242480069699531585416,295011108088938316237158282,309518217924320462598322060,1393964742047530683512661645053355975391118,3909592909584807823,37340479921228655146898,3733781910583041524623104554899,85080409446555291025315261403993487252,295010370147117773818083221,33208156686498232383385,4053593749522495386,4053593714894321563,20771693319789194306929554254903199,4486128434318423969,3763492480381300687475947517859,295011108088938300935813033,30992789678531565876357098164434858,2387020436816935488611519838124,2416716487550481860120755877816,1393964077190173596047091837218573157545915,291385068013400438760290236,2535609509748473419240485959614,2535609509748473419229479876544,37635573774458804385730,1393966072005891313583303992896390014187463,37635663831053085718472,20771713134087215055784415351224267,227318677565578017557153854616320653262,302259497341747723753043919,37340551996411657500627,301058541002001273374521300,35274444571820121536469,82955778006,58490900147502390790198005455852812248,3723869934872273547238477412314,696975387951878086046353748768245974448091,102822361052,128159419940173977735018461,114096781278,30993433484724132335303425351333855,105503635424,864220971415521,582745994704866,3729330174547212259,472846642591716,4558164054496524261,20771653705711036570010122649647081,4486062439458420714,20771653708129330787032541903140845,22717170354137377332263135310559214,27747594227541633876106269963270127,3387157494051966750919270119409,302259497341747719458076658,58441194949686898079731,512428528089078,5709682301696273456530777796160423771595487231]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 521575999796062984927667981703660943128531200554755000466209796925104219894641174984639318326723247623117074529768669277443457019850982477189687476078576949313523717332465669943430871053990164961159348208582150178291602870975882177777764357230935966194492659905654666307909798763121263710139810550969113537248151554922320633318117324048296117796581721756640382931383044048875205920688136804691767385262915993469862733356577571796467758668877024244293485193128180889912856626268884593953375861943876397541438838832534077889447961767567785669182210311691554093496898292878118284877122598377655343863435988583521672524299880997342750195357011413290265950309008837817308504989562351013606324083026099458424442495648568117567219628384664246160480474893275810271980279082787173949265976646847977300406205334818982656826334080118540097488514447972793928355432587195858922510634301853072264999205727798815276809532982635266155665381431963639313291115671933243480418661541108442269950394359821754313316034155079528087611189623271437893579130246615086607967572363351349916699801727880599036249358181184435060720829912136977622793932337801229673587236781375113321050686932074401160790784173098148873913855436090924904335185387882824879637777707921926567402291919929730370706110439292418698423997418853237203437129642148240377752500246739609906476624105930786917075941689636900063007916676975173207474812444007033423748743954371702811145090093062456470642255356831332860917458193791436808970388857828772152963356960841843451372491268568645099745453357705046312109812527592979541542443541806462224280120752664158216032711970230968291413377931953502854208212791705544553626548907537530104477507699756701690329081066318540450839071284464617500005916366943008064680221945803649281181726576654887805610289985409426864583085519644484761708971226848706690806246348385230368845742779933969214287335780666224606822351811221398557198657402762058954105157771917456012857918254413650345740813063962606284541148651414650999982204685095629258499267969929273820101408547364572841860125993154158050031260546209651008602696607772642033867895020437008627414014773662599146360017760118231987229888418180898153565625766998521389153920891636818351115866673884058773664512092398941680847211183162770481094364307889048180104255286879812414656953275831250746606199669306026564068535859004165952734258939743795894885759941216025032296616846726648901918160815959298758976123467055344410137204711510851498340608204871136840635746698432194902413007583660114690986138133100626145229833827031464753390125211651772898907743283872534143813380631598671663914020661591412571248543655655313917658146303478906681052729164982091051776583651805499437526299314552117765403368938576916242101987439270491912607160429639243709423974538706666715117160179883885284830178445670546251978079738637741143078680245645690413302870168264483426289994265782815719514811289991694997580572126372196251022741071975285904241621466529782375224642507441763240404044603654873802438113153915902)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [5709682301696516845443603174216382146270607361,163513948826715592325604758328233834502,2535609513438380744113234327562,35274372424054317791243,30992789678531565876357098969741325,85080409446566175637804836508893460494,4594223630059452432,3387150244924393752633693911058,265991427100954327112661012,308311653612226236653713429,16771489001211487547457920033072803054536636453,2228558057861086761056303724582,52243088962916358273063,3723995678507222218809292896301,2079954478262363281442927654958,3723877190198438995841274099759,261155133526670056931211312,3733781919438559667073520121905,85080409416835059856608916077070039090,3477168185889273908,696981374102783347463882910898697907353656,2179007819424666690570567661625,3050428136091370625695795001402,502932032605588156948691003,85080409278156758284847949072724277309,85080409446555289696609179166680168510,2525689064472805861821340203072,2864621454982068289,696981374021653717518251031100181190555725,2535609509748563508813944895566,1388501613280131897312077593726989168687186,85080734133502651802055275002784921684,30830530399284500837738250574936149,120903798879048162997319769,10151624649502812646947296510599351873090076685807850240095,2535609513438380735317409577071,2416724952245188805322018011383,295012731618618159744039226,2535607095586705459666366150973,2535609513881156660471224088897,35274444560822589339971,560817236556100,3603145814046980421,3723878398533872664346716027206,309520579431803472500275528,37635916076618324097359,37635916048028336601426,51227354433116865446427004441280347008999867916047386101234006,3260969004756777303,37635663806857926162777,37635807867068273146202,20771713134083672740419935598295391,1393966071762383533127007692584784856627555,2228553225847157128276899805540,1897368296564417099015024824455505488009369013231457374638021242986442515276183951,2228553225847193157073919130001,152007589652457156501589629229416287683902421383580,1388501613280131897320932553352704697350563,170159439827955179153727022954867767719,1393946131070608866325946164963727013099945,2535592584787088904004961876394,20771713135295107641551540827732398,401548312415811247080607820705626394377503550880745861076381940145,231612340889211071655464414877208345709687207080265482492461390686193856362998,169494825839859850747184156176257071612,93547479394389132122829313799848616909000044919295]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 13068341427702778921068375733460839647212388483552435389133178479425692411556537821399979397829589179549406419205327454843379412398951698276642954374435391756748476080500931081722365708086820396521468631338988636665481348379012942791943730775658608493772027935992632193692779919862509458795898277887194933430140665626465128951020154308782559975258610389447412616657826453505955137263860725903436414073309197969435308708284153146908245588929934643604387621716004932266472978751725350297196880887419964995615528868102556863375422955917176791046653142329093963508730959462643241562166189670717276008727432952304117829455816613023067894597144867606208791152809812217871499496402967163731479245278979705495535089779131092714855519314496275053902550611106224974633481985918631443584080511226540161235157712435741956762772846069211439101739862259267852158242554058864727124831020648356092993559241052842804780499453116360763948074254908732942664182543343369919922741079838695771837279828057906862968095452987997913788148327283608104932171165281550579586075253434108453445986104300983240067616556198802337327830149092425356168058432707307132059682136867010928395026317198251621316304899218055097494682051118719346065505307792836600053729151082572793546469994843097274960055591309412821670860297481599676739109430484806511155412044574027208933428750090285301323184238062670156355045970075862169310428960121760275746286923729855042758647441354429060349428292583909183541425615629679637507887751809219694144868198337359139158332008253824281932439795112005416148184540300994000818842130985198271280612065355172842497997297005185048469824703110955002622405966198815208947573754115161231570020408740794439769981133597180416465578578994183252149494007483142560404750254747349345363973854720802620005489114708611726913918156614127575284227365273317213907548013185691574038317074080849004864330224327479134713372264275325545238335075303702388024504132747892023193946545686728185949916788165454677040842057539661831083674568680970187540060929429794301159360493124216361380954539462775931574657424131546332635853056947856380285311363925532324442654937142147291322682761018285336610798108652799138962292670958605362265752119362070744143042024485652016339216113881932542870382739191051042239641006520220143322353882307420223012516604183375856625347243454262757623094750922967885956633838414472451138459850122060242249005209347648216148170357871132796710729918677647273399007060413992393127239403615282833791049806610405088710897838724561193059052941880051888889882303089974705983645533001189324225975526402460115390395352621549420385924417970492930379450350828129985156344628271421331249433856751764242037891415502891377505983635207333833912249585617114904126064990612467128393499738961849204823595766956232764520337973375713168262962127779381428189599893005923891560995499674803645133306996254134088881087806614723491827641906516701586298740891848232783397546248652188032814479566332250537887840900354162169673611491525037663953383071332)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3451292826074526781696164640769357278940245670310095181358630135478853,20771713103860527412232169717480010,20771713129248412454085742837119564,2525686645587860659281306335823,2525686645587860679074663119440,308311358410295443220347474,170161873994446093104884662605880506967,35569538438201992591961,11882470976562306950230361898855845967939935479734174779396373907717452493718289415876249440008819,37635880019229707385461,231612340983602151387313897969779547616421747514548721376822589286631290256114,3333000207026240244,2535609513290770745133011090165,20771713126829232270789476226218746,4100212171066924124447533021959,20771713134085296324112199046675226,28272990831202523395681922058365268809078451561528526707727187766615292715,4594197233455872812,28272990831202523542846391311789404549126983366019252549489973743961324401,1388501613280458718327745096029736595766139,231612340889224237502057973881868263557499593876105755053700252681597167942588,8544987153392526618548501798537226877471542387596918525613714425945826529125939320465233122245600,309522645683371894986718178,2525680601992122587179212389352,3763624253738522689202814827497,230707163119758057679960927437884693861317991826131301535653921271800335186940,336490555915261,58441194852920746949630,218001829662727834747721229707197791231]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 3269185453681351030110716830066812958426720773652236356101578185018630185637990122071032606880647064040906359653157507515891151080212308146456270182418011034503649788952140612817372619430215856132280759218935175407115215623024861257367622906163478194563489168296881668772318878001960918620670025482683444143308021893602716208317899669790196348143941069769215350009002960116249073793292954230665289668029675545600367766000114190699858733191753065168297203567641389647121313771724198866144107833699348256174770467337585577336870226204974847771665966563676341255295162953741312082592836925791259376602762743968656108458305178155939577738141799739036455368492516596169232291263990932684026956903928628073196562541474060259487656163712551764790729915825809511618363993116556776651709780874100442420023808303582843730116550270932866222559988514319408336453168316725934176104016713981154543976470620707540645626253889212098001653313759081507500683538400942067074548945949636553020158563859989970721012196949746875898037148941624358899114802507532424926181662284214457526422475395574705610375056851501682329396403775853083572157169147632075021648492515382538501767452071925046088808926535742915619811333929714684631115782696817414966997532606279560840978248410271989735134787350869673911066160396090945271873909998388707282145218093118694523120727497295535299448430307588723106703039069073577499375239421360950422558473062238228352726736182030287893473663276252979232367575439344566402412581818894247849199708645083169865903587398583393424484718501592173928140428990666505837451301480383643034103722751437435315756189236172896482253607711668239545127205614605341638317943216291340668476091994254628782964735463203582473515316919750067979791147678507943472149713071134789927015013684570683722705237795798649917712455530333360329659969647004857390345596681020653143836870997588003246668236814137500630423814609268206265423716020978706582983230464959687735624900751962663059202654544038444663566300514017893822499347186258803654406347981205433202640319988595325778033565159904433368207620306964207048339896354659765038396467640401747254003342478310605747998182106494910118892289626123934341025421733809852812643224021111037928489321148305960064356097151381117830305693975024296933322462771859956424810352908131677336495658722679314882957935561415476193729624476307177282348961438601901569084227451293713635778587316508404364087192147041822473783985221866946162935202300974383338125009169177398174937974182068045078355667849707809493512797057528178720360229688271419450465488966345554121312718031264909036789005168164966575026903308113821502103344592248066827752557223561523059189875938130433674611301881163200257067862202172963348596006957790027765860138977147554458181990196943729740436362561042979288944106055501295367209473907581052999383047846)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [3451292826074526781696160581990175003400953787486057609605569715977586,295010370147117771401084281,2535609512847940792173610351996,3451292826074526781696160581854059397608649645551036756653334124379520,169496610899996178076800921219934109060,3451292826074526781696163258123154970041610895095562277160216764693895,28272990831202523395654981837189312163548767794836397575145681216439139767,48102849751575827533126840963558130919437113544682607997409748019175386973502991560762732261444041034779129888232,25318464849931593653742173347644272149107221160102245818060467013132052639245333577215]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 37403269530939944854878761761565290549076142856635049216744480583666311097715671346491095632606938179432617570921701415367364373529737636951111578942285325004295698499111841243928641216104971929948853875130679378488458779227525056316428680842400331825605900443344839082951690134444306731723030413631521288720394851262300973997458783944002020458098660148550920078722796661994785329793544395321261754039551868034392000624538892851035349300468881506664766570827236591286293365539407572604805945546029207730118337076032994863485248126668800825117981021307641521528508733999106181497268002652320935135192225119817474362334426765613950746016047068963074422929842101088505472479991518526927165416747827219327839640528980497358347030265352617308940060820049633123745739335316975024486870508558440126402381503477750571178569210589363273396831250015276216859851313088081332559048993643091517928041445068228160864069977005801707371019890549090321862231236011304757677377599459654640120133225243254961940956649813076817533320169759019388955353731624592861324199552464158969181713673325875277255881857049255553300505360100433935095469508048553970519129032119348826698209784626602748841474714888048339872067573964540587699032136568955713999299519354295728621980934236029224888347437944446413326683122846087199808887953071980752347328728509808479151341076345428558861458342730321370139384989720568747659090674538430807975085622809106072109363340519463173752530974610215792520591567636869953468704401621633026444089742120134843965761936525399996586087718668818772991852044083502399303230162063660884023202855407516342456000161400380540356123831719352979805874709031688506622470663136363559039248854701992478242023473305666506366870754131511564178820178985434766263284971528234525933145405625698675339991422756939229211103013309455741155057671384715480505455379189349194307628752580619965579709032305824380925282203514596053142541327368713133848196308722898629858674294676969843233504593480083829349955069928926974388045441997183742635728571010620859707519124841692113165178596955296511863296747406492694594794793820628409515946871790081314713393041963633542375130038990462046391436385787640677552563570441384887592885377798149627729727241275650773391971418861903000419477331284885984158360620175735075944395881742770702048912416378755804555616957491706854434285794541264651556722891579023710282558967091626497238247171178469142722656580501099466187212581686333235512181789257994040515701698449042490688751203605712060306780112791213566756323750553036368335043192179967972905089659310651533633810478886378296480833330037248964159556506848369065240484907697748647012178908500903334745075751973149298414391677299648793506022862927519379240083895687886585108363798347331225509352787101820178980666)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [170161873717110042143558576968635268690,421300393807925632531269602277106860059649614935429291583658868311,37635699906023689305689,120899075936034172304506460,22717160465124173262914251029003870,28883300214535773545686455465164383,2535602258997929222614131981921,49017127980445708871845038948002840289022139103753886451187376,295012141214655439283830451,252568654493521373645191966818897379006,76337894800025359273888873720061593059943321926679964513091310,151275634147060644988587303935792708825618549751543,3621195402294607720,327668424523626,261151591571659518334746475,265991279761195515935080300,28162414600075583994149840874533806741000621104623899918123333678579203998,419652679244887978785683796565420306026673581861361952738748481445,36602664210315654479783,3050424501049752422387882278825,27747505077724918034507050880024490,299847991454552811915329451,265987294813891301225676716,419652679244887978785326984642243816056409010368999578954652794810,162181069650508682632818692891719679936,121360530675491000916709893293211462068979221470277421834838613218193126624991014585712601,1904778990717573257418600515161807980971006366529440344441635510870343650472509439]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 88636701108198608637792923840965434668441318324092193941722389432066918697852642836360290873323355611665389356986723328552426889239796802195844707129475220583911152398798832936334058109827462374269737766370090703012638907619258391470814113988356783733333056627810019552228549782289820138867019336153020708347403426355143691308142627456537977617933307182248382743665111782059783808997009283888638454334406460528173769444860831229617892474735869199191281747802783206041997228961593215179024836082803461702488885352355178212440766130737426422675404681901498490904380574291504512474380352256387456047653884709057422032146993504080109936371641866782640029879236727486507802653778179810881332685950419533946222363955532169524935994704453607921196869999273857242100225350487632711407974496526948406384359169192269412924680181275651817573410047715530301291185433322627784954665249537839377357326692256824189582983091630687288564904877947221308127726583620979484952578168259953294081415544239048722299518785446189713347820719248393922197885647081604072900625950778861662233023481200668306842738437411271141120096816065014146022536317967344254759010531625486845991308479021416123755241125309530791947395892261579600994085872205229036387402735652830808316036356860254780245632845786738546264140131241535752630143769735326316709759562786944865194549737767401119107469077466927262244662619863104755051112712470802791326433715407912320904332999622378465038055391805672699302639221615975229245355572311136712713111915914112421823732431482911995389354730394273158963125730030538846453695450903518312707567141589676284693230618528285009072756459503652175586344046915444769653350897038583705905056539339746171309699099971424330072440123912863377495734089373494598083278600798579035851591847015049819605631991992953114587093861472509669277514646569669337794195050296716245072044035612305339632806914340048754651308586846822863290766070471354934992820557360176256917517996014504192263036985860579343056494109365861867058828102254097115525393396039153928087634871040239971965327554540129162886760488368559387589457658803964053126355173491807529809086432022925654418763316822134082927815008475588180010985904319626592208570577539296849192859235589895351089121166185741294310405274549677914532189198450575163832676830662083567428125304418372262280987602793886741607750766951455688235100176796384465048038638556434934194161355690696662072349035811497647382480392100345801468086703900236598073477169131788948975187899646794525394935983047427908410507084830641661567427240183415621888184214481102018943274941036556699731818919828269320153370399993741772819897360271998759559380209693998823340733000618446641114424989124755788150687691428285167752508618402671619467947298680778450793273545967056264473160102451831171196762854961606551097360958885144827090847955102269984867037)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [2047343430893508856515712272018072604033133,204710523310068134973398582521862111342,332092512813173,272040188702045547884986526,419652679244887978782650715546671383095159465843479072071206977695,1889947651639276215880077123979257471180523520850863894209381883205606776236294316,35569466310229545762989,30506893262560675186602127021326510,30506893262560675186564740404756656,9679220397536312097135554548405518147987620017,464029343236274,464016995139763,36011575443127452582070,295006827147071980487459000,3909313615108522171,3909335605877948606,3909313611885723841,295010368921859365391843524,3909388382436475079,3909388382434509002,3909388385120895181,481642735681742,3909335605878341841,4017487970317320403,4017421996933464278,2720464469087764697,543190959210715,3909313615106949341,3909335605876375776,4017688096197525729,3549129003306860771,30108635455094245343461,3693384928871465191,327677014589673,730378505271737397892651291894351463308835073712275692,464029343170797,309521022117658833593450734,4197618765568033009,2416732202847744535641564791028,4197618765567115511,3332927621004280056,3333035391398330618,3909388381899211003,3909388382436081917,3909388378676412671,295010370038993982719672576,261158675986180504375542017,309521317409705596817260802,3549056431244460293,4269685152475922696,4269863279803908362,4269929250501574924,4269685155698983183,4197601170159845650,4197618762345890069,253900693057180352771146006,3404994012745974041,551988125057307,309521021829217316309451038,309521021829358071515529503,393660598141216,2792522055609631010,3404848873453011236,3404862071351165223,3404848875600494890,3404994012746760492,26861179837974454255919,26861179837989486641459,26861179837989486838070,340889142706487,393665700839736,464034445017401,3296967015183106363,2720464469087961405,2720363298985623872,297428516934245598341316929,3188794843964260675,3404994014356586822,4629973125887443273,3404994014357373260,4629964329794421071,4629973128034926929,227298716170479831587111253,2900529283439935832,2900529283439542619,2900529283440001374,4630107279459369311,2900458905568952674,2900458905031950693,3332927624225505639,3332804475701969256,3404862067592544618,3188689285478367596,3404862069740028271,3333066162691522929,2416674169685748197033971171700,3333066177724301686,3333066162690605432,3332927624226423163,26946952265777174262874244086379441752156471987625990928096384304603021697,26612115992504192394536138495115651,3441027209422127492,4629977526081438087,3404862071350641034,3404994014357569933,3404862071351427472,2900529274313130387,2900384138241261974,2900529274312999321,4017487970315485596,2792522048093438367,3441091004450423200,4017551756753846689,2720464454055379364,3296967015181271462,2792359320372527529,3441027207811514794,3440890868369670573,4629977527156752816,4629977527157014962,4629977526083010997,4629977526082486712,4629977527155179963,4629977527156228542,4629977523933954496,4629977523935003074,4017487967631131076,543192569823685,543192570937798,551988661928392,543220756857289,3441027209423045068,222465965343991384744149453,295005647204031185825710542,295005647204097173703246287,295005647204066383082701264,295005056800169633320157649,309521022045592442388627922,309521317409705588227326419,229723652944902799149253076,20771604159083880686265386021044695,309517479982482315373724120,309521907705524752689807833,309521907705524744099873242,309517775202462693835424219,309517775202445088764477916,309517775130387494726549981,37783219778036588036574,309521317301597208548688351,309521907741557939702284768,20771663611648759644268030440980962,309521907741557948292219363,309513052187373504032686564,309513052259448690256658917,309513052259448694551626214,309513052259431098070614503,309512757039468324679860712,3404994008987877867,3404994011135361517,27893711073366799958511,4630116075552391664,27893711073366799958513,3405128185109561842,228505427822304283288060407,3405128180814594552,3404835679313478139,265987294922175630145372668,265991427100947726281359869,212794558642941571084337662,265991427100947728428843519]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 475482021751786480490383602043422666270001066783309303227381600329129253103574645165926269445245408105336812117295761654905216030720967465167585878334344825919670284135364241129850106747023448952934047366259411234354773370577162650585317711617140555911058160323550327614755395153321080032094604776917836505566774027787767164324588621444641422969556981884753881861999161260450944890499296950177784671944917855300037782738392229697317992107732171992897943386628685380841254234630189800745820398855415303678836333688453093594318500395438609424926515585153744244946298393857665003712749244409784876909448086073640511481856108526223424666010729131945005224117766575198363796675499696323307669677813494963620583236057929749084734598139391521037810794439193238483728338266386547294310413220134235007260350575069265446494471370971119449234100075649675188643459472365545286447862378261960210222182047696700858532205641875842655319682578303738394121742017366325674569824265071056218607011326844188661293301426049739429282156333377192135532380589841992636044719194928495791161900396716735995638557170301133055211916495447977556295380419472759454281758506608858280748899659977516437629018411336348638121092829979059196493147790755790995535231071112735745470255724403171798059775908264508675738986887112290559842649301716478554949577931315866212320934175061186565516693234121390809454969449094470345332057850737931614813387954348558421473703509974237635728222084330749799678257894476300361040655924417657454489184528317709286794099391829000827550892160011467118814221456081342284404683808301943955486212688956470941202481754564939160025590444005879107770214414212352039809763183300729990448858687025892156562062741655686379230163326211788529036567574085325200027942580972260161093362352157221543280032191747677000248600680472722739127277652864656909128782966202872573974941311233593734006838256456711570542930410481941522415043758491494064296394368122931856343909059169783198338675664358709263882184749680288232163480927843309494749209189099806239743271641255230004898572698122525085401433958169575491401351138852525620498246868030918566884580018883037087158459726903158333055848363718088473853449034369828305832445248749241961620142232277992597506719662155343697429652406682319575931723393665459593391591413811074909536979030878582134024736938260381800295556382158002951215528684919616145126244518714959192697689612073691216226992170974194460704527342707776551829862561041446073825866917913279293302804359232601991108651180756054264932754575905485196678636958815999886430510125798073292095565185151521141028636496519366539008889550942375466690654885465468218256670231349954254937178857776171184560623550148227103137064203936873103014426780391763401293002128300960711148097911853462947994987405022801215310221350603264294201130404298068488224115407191625324652201096604711478053495296184094589466603923566394322522239740764466611963525914634966825362811879417066974297906149882416233183018978867676206331721819660525986050082987193397591988627523893244256459499571544946572828990132781757110178990781668763599598891397973422992995422827960966801571181161609663745438936585285946672339005994930232057409353051117274850245172421472579592617858373661013346880204088043165331890668140990521208590111342556848033692445888431038779903173918272183925787731787712926848690225028705252796555986161687026311095676774370454554270433435453199952240916955500)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [251482546378114711788470784,268409573888082164520534529,268409573888073368427512322,262354761052225871796814343,295012731618552189046374920,19797929663126354065530604550767114,30108635455098540704268,30108635455098540311054,552017923555855,552013628588560,552013628654097,552017923621394,552017921393171,4522104459341283860,4522139643713372693,285334240503034159461450262,4269929250501968407,4269929247278514713,4269929250499740187,4269929247280349725,516831403196958,4305958048057803296,295012584026615990945006113,4269658764196856356,4269863279804301862,4269685155697148456,4269863276582683178,4269863279802073644,4269863276580848174,4269911669321384495,286549955228785302863790642,4630252435397296691,4269788517574787636,4269775323435254325,286549955228785302861955640,286549955228758911361663547,4269801711714320956,2540322667446682173,3188794843963343423,2179001769039697793960267760194,2468265085219914308,3765255598414250567,3765220414042161737,2900529273775866443,3765255604856701518,2139341748600321390945778549330,3693261764239573588,2900384138241000023,2900458905031688794,24794892297952102761052,24794892297939217597022,24794892297952102498912,24795396701117885104738,24795396701105000202852,223678138114639618760295015,223678138114762767283831402,223678138114762767284748909,281713661005989281802797680,280502669871779273676964465,309520136601859309996360306,251482546378114710714729075,280502669871783671723475572,2540322671742042741,3693261792425689718,3693261768534934136,3981522957050462841,2540126954376938108,30107626648766975099518,223678138114762764062605953,26861179736819384500868,27303361114260523238024,280502669691635288582144649,280501489100014571170841226,297427631382417280946881163,297428516934219210062250636,297428516826132819005358733,481642737189518,3981663689977643664,3981663682459222674,3981663679237997204,3981663689975415446,3945494130235163288,3945494157615579802,3945494137751356060,4017692487531315870,4017692479480087200,4017692487533478562,4017692479478252196,4017692487533150886,268409573888082166668018343,302259497161586142177215144,285334240503047360043434665,227304030166014491901706922,4143749286165004972,4143764709392564909,4215875087505736366,34386910944130993799858,4143764709393023667,214005550966207418919862966,33945342142012089975480,3134881389465748154,230931693140413786476233405,230931693140550125918077632,230931693140550127529607875,3711348761387057860,288967807336567059718849221,4215751927169663686,3711403721937437384,269622632606906276981490379,269622632606972247679156942,309520136673969689182356175,309520136673916904034288336,302267762383909433500451537,3134819809297482451,3711348761386599124,2576369085911155413,4017551754606363350,3441091002302939863,3729294959841919704,265987294814071616837632729,2416686261009979831313793172187,3188924607005868764,19797870205722967851824703669191390,262351219097215336421573347,3981454772028719845,3981632903649837799,4629973128036500202,3981454775249945323,3981454775251780334,262354761052225875019612915,262354761052221473750303480,262354760872077488655483645,327677015376639,327677014459137,327661982073603,393665163969284,340888605836037,464033908146950,3981393199377564424,3981632892912419594,3981659301863244555,4630186457182520076,4630186459330003725,3981632896133645071,4017696910007616272,3909584125302162193,3909309213839213332,32025871844267962450709,3909584115639272214,4197832093639918359,3909335605341078298,3909557720916968219,3909388385120830238,3909388385120437025,3909388381897638692,464035518759717,233961733657485314798940380381366469415,3981659314748146472,4629946733313409835,4629973121592476461,4629977519638987568,4629964329795470131,4629964325499454262,4629973125888492345,4629973128035975994,3909335605339505468,3909335602118279998,3909388385118864193,4630177648204596034,3765255604858536773,3765464512067814215,4017688098882208584,3765460118317056842,3765460114019468108,32173914188804359439183,4197792511221318480,4197726519855432530,4197862859297276756,4269924863460918101,4197862857149399895,4197862859296883545,4197726517707555675,4197726519855039325,4197726514485412703,4197832090420265824,4197832094176789345,4197814485347746658,4197862857148482404,4197862859295966054,4630212839019922279,4269924875272471400,4305953663701500777,4450068853925102442,543207871759211,543207871955820,4450033669553013613,310712384565024142766687090,393666774582131,310712679785004512639501176,310712679712929322119512957,310712679785004508343485314,310712679784986916157440903,269622631183768794732413835,28188912916191249417105,3909531332636328850,4630177654647833491,3333017807532868500,3441165780369032085,3333035391397413783,3333066177723909017,3333035376365028251,3333035391398724509,3333035376365945759,3405128181887943584,3909531336394425249,4630107283754337186,4630120480041354147,265991427100934532141826980,265991426992848141084935077,285334240503047353600983974,2476107382894164710101504377770,3405110588628550571,2900529273776128940,2900379739120747439,2900384137167258546,194651372802360575288460215,3044734649991185336,3296967015181075386,3296966987800658876,2468265085220176829,2468130931916424128,3333066177722991554,3693384924576105412,393660597945285,402469310055366,402469307433927,402469307630536,309520136673969680592421833,287759176700890805498823626,309519841453954130643534795,4089701713528898508,508035310175181,3765460118314435535,302267467199971058545214416,309521022117658833593451473,3188911412866335698,2972668238117618643,3080825021809443796,3044796200899724245,2972668251002782679,3044796222643258328,3044796222644831193,3044796213784888283,2972595670350185437,4215745300034667487,2337513710559445538330243384289,4215751927169205218,288967807336567059718390755,252695900208876776013218790,252695900208841591641129961,3188920201175385067,3044734620731458541,3188920188288910319,3188920188289827825,3765464516362781683,3765464516363568117,3765464512065979383,3765398552374166520,4197814496086475769,4305900887143367674,3765464516360946684,4269872090124403709,4017688111767110654,4305962468384457727]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 10241379438538320664531199672015174243300009371275265431960184179928724341139160851749316170028869885752829779920290662231963399886447007675751003605924174925359733360051076891855272668324157743636809539036174187289837009887235176867015843621148915630304029078091208608952968156925626513355820395825321657198502070925199944686934280951766201913698077987628274244999605497196899109510403891137484614750706991862882784960436044042880058936046434628994348583419367772107244960605382578439010213866370881589625014079519824929408275951508709609703181134701630724941729764479464079284616363321720137795375008400427318287018288624649391216969078240414692587362023843174828426069004878270939206640780003490685394413169523250388777592414721878277671966008041163896408379435934774757718177143744226326680099622334957881517543771553583365103732562989326262539356077225553374226047823939830315866686545442581568959512928399592806529484782251036875656535187778861640820802235793634635728464009931223233681723907339314693538382206409011767962039763335637842200892215530760559715347058458506584253953211861131131725074024607050642679705764943107851493303328994761988916640398605624072720824386022546152595871126939696487027295167314758118714710467857868894804561855214999855821061616026401659974246745656632759951727189364439937708515386759267147594462201600092489131995540914614041599367507884993621772903523029066015740879045701268132862735622077006840586521416930976192527832609566434153290405383044804774809265585961195467200995046768921356763995232465518295924557893517192382534213691408117629924827744744055257671855260800990782741206696739658944347660012018909502635120672954479346673083784553817972684431241095925451143323060096550570935214458134358546894972467580200818322058209778340290439901887975944077545265495517876703823413287106008755475566355787809837426231954371219314645332399702092428296856129945300958678477506373855951104485199926838996351346314385890195769909400073403132285939417558038393713981764896234231712682248126114139804945457122124862384495728412240376257314619999150599321518737939481424801891588547949056716099345564542505573566131544400037241772446414173446126509892761999491062481852921741549786262950194872994723921509302783801320665817625803738676280371195944458663210584978086164295880065707434336827709977381382234532688186870155416301942554678537811586461003555374569507194116610617536165359400884174076924033258018595187349704930571206790255816810541188571741804491089911588618068552774944309067956094314960155496390330557065145278647093950342298475973668301111711839786295289628605698960565894581589795130651252449089851490553284562988459866602047612754883187558270979281916373762112351787476436343131068923509359607293372809121835886348016178075373151020999290919251038441868801319566555759575340959885956638016970119018428844182929252279806341286973530453459808586308464896699719366419775032399933753320401483262124845146567579767180393862040734442806954523567409968559446190510879637920983242436821379405110259786591810653425153545729248863644854071642353366867575218156812540680723150985822592363848382245534990355493633997151519577987384345691534348323211200131155230965869989663520818075356622602103796899439018803534046230874731304459296054289513010434540831367046341595753905597449567870066400116235961150179754071359582904481051457204443252668009020023472347994144178739613791642885410772265010774167794113874094487603316491620892963057514276741124268603061631965959767813997007972216046632342905318421340090311584411486224264641836254266540199378320606025487538058156036750341167827400288833334591967851426899966975356760984761929256342406561544142122926891567970723963075632318131815654764440490997973195753547042511120733104646018410921589365098319587716888225531881600826454888342704462936632448704987996645412050686)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3765398553447908352,4017666091199185922,4017666091201020932,4017688109082428421,4017666099254084615,4017666099254412297,4017666088514831371,4017666099252249613,4017630922664789006,3188933395314918416,3441156982128526353,3188933382428443667,3188933382429361173,3441165778221548566,3441152570391610392,3441152570391807002,3441152570390692892,3441152553747694622,3441152552137081888,3729418120178451490,4161781306925270051,4161781306925728804,35274102256442300449829,3441134978205762599,3441134978204648489,3441134961561650219,4305931677227500588,3441126189897172013,3441134961562567727,3441134959951037489,4305949251964781619,4305958076243985460,4305958076243526709,4305958061211141174,4305826106662470711,4305896488559985720,4305896475406648378,2416720115655295488616225981499,12982267467400806311717228552012861,2079920626715704056644019045439,2436561007091750084027724612675,33945288105411482240069,2436561007092903031927052715079,288960574339203587943449675,15701085911414311531430480362024371016589919308,309521021829217317921047631,295005646843743224226006097,34388009956585591948371,19797097653767791632988659221414997,2416681425306701353005884523608,2416686256582472994663268238428,2416686261009979802729712338015,253896560878381844193494114,253896560878381844193559653,295012731402221048802198632,2416720110342200856425818768492,309521022027578026697704558,2436561009454662734114180318321,19960169120815644304629995424498805,2416637897188288872130819277945,2416674167324060552440883070077,2416681425306701353009106535552,2139341748600753815682359772292,2416720111817868307143875118216,261148049256180663871882380,1584749446704686358186202907792,143569605772624238988365413941470872724,23761730499256014095509,166828499292906827820227497280958907542,1328605927793189341508736762010716063974557,2139339328387931393361793926306,24352170440183073260708,212689055726960237283932125161918973094,2060181287704068120257170523304,2416720115655295504017710269611,1328608592659095868902732495505557891368110,2139414284445511014554293716146,2416724939404651450613618492596,295005647204031194415645878,2416720106505422160305064264890,2179035627817570763241108292797,2535596211121753634608466642112,1393962747637560196879402538445858148467907,49016907031671321258895882652061687023348845262051357462447302,1214212565989171554516800363926843030127816,295010370147111142921225418,11419310150239202230341628751456386148339696850,1393958758574121378102185306403631326184661,28041321078955369514201,287757109908769475543450844,2535598631334360073257549317342,2535603468218824695829374125279,20771663611648611601989458031822049,49016220647260696656314439337634223267695922209650650575881447,2416652397213709832247992665324,2367204931050850553443844572397,35273904049691459273966,295010370146974803480036592,3723985993964836054261940634866,2139382852079269301783479731446,1328589312199912555283122620810004052002042,309517774391616823043769597,2079954477524385385892320920832,34536322565486465271042,34536232504485276042500,11419342826653051267887532238575831983011677453,2436561009454662738513300833552,34977260795473318561042,34977260769088261113108,2178967919116730649118830904600,3050356800613450082207563695386,148219307371725046228176305033757541660,4522067079435601181,34684058707055683257633,2535552680641041085551484880165,2179035627816958242905461048617,2535552680641041085551486453037,309520136169463166354867502,1393950783449644545547652123200559959688498,1214212565989171578701220236793348524655924,227316080436573298571631918611824428342,265991427100947724402312503,12008147239274920401097422868596033,2535567196014765604528758211909,2178953410826303723212551112009,401535253812540905875134534391182239704140196043093823141079237965,4449939106989622606,16771488997880953274722662273822327665559749968,20771623995146403237001125813044563,20771663582629964478425108410549589,309521021757291681923482966,2535603467923100116571523138905,2535603467923172352289665992027,35124870803259837334879,2198842661361722366229431207267,20771604179638571621174652308571494,163513948826649093879038051512514004329,152007588950047889452217253181082104753582970291563,309521021829358072322966894,2535523666421370264075031692658,37044827386399963759989,309521907543375366842172790,309517479982480116350469495,30993413601521029019040276230555000,35273453658931121898874,2535588959633141468272687072639,2535596210235463229143098606978,421298183581260407882285588383321799217529055532017339181983942021,5983509148176920591821085979799569419151769286465374733704,281707020430324315832632715,162181069323673166053659118329983288717,261155133094205713235592592,401546502403367654305608897659452964443536833092764997550195754387,33945288105411483813269,730407004553665350499556263748589430827718364396864918,332092513109399,340888606000536,281706577618392367849555353,19148654818123022965204587353261469,16877005108871725987103547402503582,35274372424055123101088,3723878399419406515654096602529,17850550866327872476104103329416614,1393940811561922637386066330777558029452714,2535588955499953958034035721647,1043073336322433201362755982895459148181333583896489902617407382848746017697853684476132738525,658569087926806425446957653096945618675889311308334591]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 108648017598728347240296762698340985952639170645672880523249499077733059546878578951086638481692468679536543201455632766517100167658927674371204626341912655206668625864050151697811636058705564568550193246331546102398825793949523942682096856257653677408400112153037527228536493299475380780907884459557619676248415191906462664548317620867975855694026644431278640336064231304475439872622552051234103705029818281610905351071276815100035620103806252298043311237345404041122152076311795319497466359310705593353173497566238428170261599229488388783455275254198980798148169530221418991906716886428715087217789457416698408708346643891416443834781151211309755843084355187611016389005655491528961498714888567827141107222185268746134880203913292366481711783026327160814691473294875638902612020306930702319836343606320431401306917190168725573759102515052630884611447417556738523592547208088232918149084831552780161866236204441827481744273183173582246851964581629495621169332723352408498303287715112618429481530180226198853460526094417685247782176711813426108474042151900778895007866451386582045162594826422758795614681394580637129531921757932091094153440102488621222149010898450654826858388528955917354771819879183168805662314528741525030338546372049708256718515973560068193327041658489325579401031698037417537985591124688724107055912449664441960687365336745979835613683430168675697768512649335285119920634399198375240184840198985547618940130493405727484090390443704627374411459172008296574915532609831263857932427998635789619154407265001988050465512484477805422076132496874006857797562281702337099574110916672215852466533208691025858878691255298928160683735656889103652717378932736686970076358249586749490013954240196065338935127309370962817283832565062548102170746143682168327245890021610138561824894792062610734122027597468264954980957135759346281010324997403390697448521576155517232096178275172908079508075645894811512294629378290142685080231143759146329479509677332898979947103855459979850957448395445012435149588988496192836705612573255779980280511400555533766173336622192498465457142478776595088056896829281484449100290558600569721955956841481946411113790974038688132637380929794035718395657568252171357757860407588997806267212300200575803192496338105063732045006675192781489373541055201165893802102286969924249835727703204802338913687709637966790561842900764978923623554090405513242409260348168013548625053710484914072636956558445327229627436718885224197042185634206708413256866636121181314144476507488504234398050897897480756226293490966389633632205996694923559294444034736218596120873120581257344220956989112003540959721890328000205732220742992473802150017394907943355672206675395033389308778686395357288289556794363881669152199305979144921023942363642621097604864025701161534417932656372649436790929910797623560430286907386824093898953211196051086329487323027924505557268152485480575445906288254634292124007318378846894346039241725017455919830904393256958297733434922470757464291746672277321249247599398160205662433192138118296241814500604950496209611560117715853292958142526979502163417029703151982002664369483030882635643527154531551594068465082507310696356189183067522071694203719151506768571368062155348583365063324944040024612363897080815331480106889249193293416251918262052765553730199093670345429300588039371030650074666175283003656815811310667174278521229706338653104218810358257023981310)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [766323777662349509022188151624091960906973532580759069,5082351475583956037000741523357857599619484468830466075143938432058945,3451274720703165243916788293570996198167406904013727233343034009339495,27747831922914379166236754385323626,85080409416855611595542364773040047723,2535528504486714880682568468076,397755486299115418749257327,2535596210825668976289243874928,2535530924107241687664913041019,696982703249530646889806961069730915403388,49014871778797000570705169626656758323478417457039458368571012,30992789678531565876372490521921157,1393962748367885433997987246779476648937184,3451274695792805344048223123506519621311863384615812498578800434890667,3289470587166853832717082848816472788806405984212196957035868360951781,227301668694507483938310119,1047157851819773650230753756603005972223411491508217655556991490296544093685489800209486137343]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1043793968072704079222012478995168047330673776973332038202024184114647953834609571863797301734448372511399946997311586559558136190773050390951915790301586233624850250893189018747311664233679413259348289465357014250502322871108046610365774815550636518391428804736185394791380465710353276621195438686094462424676470107331766698317618921890867755642971948955310911735862886833424953359337482933887868619002316494990136931001397394756550897859337897632078501222224769735499757565968719390690284508204747535669938139219234037266086873600057210685726974204190587154589250379930406424716800959785985044486496728676150625659798708327698196579561014776090366456744519912895863357019486553392974334266196197440263432130201394457425132545138488644195322139712161465979519549609747814381853778419151832807467115670548704290139450667290145805064482729687499328042431086722727752919462144297911668781139089801817314981328892444675634149337097263480931264911923847781539835359612501626566598302728599920599411734585108015590273283597736269801160866645869065855355507935380248758824083753675489896022902787758345502634283082499326961388420804619585118995383591588093744693643250773696983633808988295018957260852307456133476114433162374354265506856014623765180375591743002043592118608882728676224639781086713887152487595829457343870016634879139618693513859968338721493979611282696264453243963145188453730324385927158107876443194066868060093026725213126467343086907331652009779226662362629208330057193467899782970816280810625801803424981123018953728575055399728011048858815369898444128861427365317385015999307949831312510806055153509796521748929281700794820009395447078942302909534956083455278385232023810012316883422757375546905656028383762872939405426426955623027969745465434928151116246368720296736309609856548896344064765609056747632793082324137234625315043226083888336730093230334959143269311848883868889277757788977249732768943961821802477124260774876503282523561761297945976406174763959478153478156849325092196017739544078689501232164384961130542157732316090934897464038929236481573363638717715086475473580473850188879573403151597709051561474072038347466492416976529152011624897085039601759039700124202484632168206644554141814402214540599841680736568323956551754253971061907361790497115842022913700692332001181853753025432955358831052029220343700259660606042675488995457027940299413167868996602020182126796010417871241439690397116517868783309411259873876135544453460399086702709074796081246999835680752478431516404396463852258030335833164693465466445482728067962810770102589024944624211156362594009532019771733056599457047235348264587144101128389300417668939360802655406119429852079729809093515380190413733929344208539072892003783758756831578328390596348315199917929948892751113442379924807381093135956722098872454156)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [3783299521305050677263134083085,3289422885213094297312515397254335738545153657717535497579207907166224,41634623230383675353074024258831043414423091165632102351497293468485109784,295012730825764712262682671,3774794055195888715206943745187634266628292241311482228745734359435314,20771663611646397596335467165927475,253228318989209752806616308317693298745,1862077027363117149589393524798,229723652836768020453738559,227304325025605711818475584,139582773647307166123072249124260756808947792234572,114634508365,215211524946524076824807502,2535528504486444589916928034895,2535528504485831964019036932176,2179001770810855669714056530005,2179001769039679858728206485590,49013890894847879477413761609874601257640160012492548715464827,9087321781888836123760673639516308,1328609252161371889694249463030917960190104,178940502614072778361292954,401528222772027285805602451540531986010537146837776169127693928619,22828167808723740874264177049264394632864488245539662465265913993634539082298029394116,3289332371212575752963931513025451932359788387475789609294222015744200,169263340060484411398670540,3289366926204892995201183741523199515757033915062876229563076294625489,2416686261009979758746025740502,4305947072536496343,3289383381853852710351238317070111210225442852287624250269985822623971,3289366926204892995201183741523199515757033915063171395489251226700068,220745677737274782925399692021198270706889910648699420531302203759765165066594,3289449206053662332699375175439322982773550658350424677382710857648501,1556416846146680889923097647794112158959920916900021076543684229649875319024491361611710613880,220745677737274788349011798715006936493908664417943042066402494469928053524971,258613361519430670229136509324903618546732421210802732186615998616958428305361829549420325370920320022618888770992680899671640566,4799410297737206505777589241126088987323230777160175665220976571369983]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 6047679103466135108402984203230129629758220461393107961044804116552106795031710244422635516389714286799927784819513580302184476473923949732316138679040595046820632699831098728924020866353694947173197834421923601817836899040226726202140744407552853040137461844481592332159545761475401856080672070993198923796707170383281266924130877959771812984725663035430478973874807006403934181800866279055509291828678785714638800279020784392510978952602873705966671922811626148365337645256396554110412721602828020320136298346438065274690254869276760622442286995630388576604770484695288222568432844677609612351118287732499709848350883710850424972867549002598404037509849314591388253071608263765273887108220706711437405724342189836069786292559529345714514100946876972317138028847773413140527794041776925228589572818716683472903093700949465157200539209179756202630668748295708193439697354687730301862123587762074357003399397455401005136083321062019063181205430396263055780717345359527590086289600028337823339024346700222440136860010408341529779841202304880441361596609215212407895333184822175604215711564794836759305057238809310646018131596536202759958966156756969413035111707815079039535010596962561036072711754940395648383910614369703933308927432983123882589975908794463152256940539217746736627168908917711208723712377191665041518363747707988049409917029645602608755207570356658031283529438539466553396531910739767468104888060634443525523136107993113367144463402604359155269628199106409273390827468073987086722795858930996566658859899531737828055836643881365774625256257951125721721545612472392612576569097564701263379246579916332447971045385952045217867243277436737805090038514438306421659539655426234269249934223759226346547962633675545167646256977475722231941672306418051228312025305858278682806551194656320687550240238539501752060027473305935121586424858720486911976109977719452663435926837324949507892351054684336232717807392594879609009690057730249254444957114279448433418473661637882583858703301560515441395459390579920780586438060265891369568898895943471758708802007941272713456692977130801022138682298475559495465466810253766936217925132922474889263050906475182311110556685801868300431364573525572187937685425428268277746000892282771237308828125721458888235571735585570381562819672747169360879330943541982002428358048614606051809646909137099059224608397505134999967560598157735477766134980965950975964881990447353133505989604989050460350309895054887040109218721115098222799311632873425211374457804269252376525795691799742306532012354815506306540515040294926210422423055398837621649145485659020512410684592643721977045029012904738963139491745907373548319684334437870798496658795753691340334620352973356852140434358225067599054072408730264511750499432917819378710360376427273567161414778885747924469283865057032394263383098473337791339426629847501253039137805047422258443444350348608423284178928820312674673)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [3525789856442185996880531573362,1366659066207492733503746379583384257022580,113022585461,2436519902286258062873483037303,297427631382437072156183161,5983140976913305222697677839986612386072679241708414061178,143571390723706983691033610798794295935,2476107376105762890976389384832,2476175091301586310109243394689,278081128271184132114958978,170160980676984584779034500592588049030,2535598632218290407782499502728,295012731618618142563158665,297427631166138928536865418,20771604154242273945240761915132556,261155131941134673973365391,250273620558495683493513873,26122913731888301886099,2476175088940403068671198907028,401532843381026425927140326699310896699855003798503731417250876054,2416724941175538743136236751572,49014651099437654202628157920336819771478197307326219615095569,288967364488604090190809874,227297536119247087384546068,3289376800839861623484919267818561060211774213364423358724981012384539,1465880602580131108274844879646,15416493375809273989673173392968479,112439546749821366855027493,9367031742828528622005308426086297375674747696,294991625912983355820624690,4152233319986117822627062955385863867725065200151684663489803479239481,5983149968438002377037069580776643278363879475908060990295,1881855053772030354344215726996,49014577539651692639962956719679516556637383607848354802191341,3289320851073025382333511435743336953920133338576371592419603223301102,49013890882874527313564003904874415641409492670785243597655031,1862077030608663110708699843577,295009779274655323624328186,401529026927688244860986245628200749382727127940289912121137384446,2535569614311000329756865350655]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 98526541156790242320793610080470545359844450814919928021297868023934774561852399138478684107550354689034642006469629081285255182864566455899796782638168808964897691257773156260446405385046246580729742823466073285559288316569219574539834834068145742064749022204282403938329987585471962415473346252418483069096168739814509652255829661201276826357525097742740056724139436807428713267602536569287562340139855285913743379089011893244036159693063956078450069470155708505492262141847868797088484317157890467144064786600093804901300632900042187019275209031745512269337980622668501355814523967575302443283099501685089218712413102856187376504986168431263327462389173649517004829162883341781251506834861159756562938208540655668886811551388632483198614113476052782088586937371222697761204511689412226289049885650335574481749911208481099217890943704446473831155973991892757535860578945823120710748054929937272435464521277445643218589057573378843461873860636628629936376099934401271800046685075019563033019245514869507932483929963094864765927224961614438350853427299339924025494124278068985580910042414257408752259469718709099626847638152674021576207416206036593484042048458939927254140431926098729896580697129281173754069123505269065895492188307428254197549348504340042539742859898219806124171210770743638927664721903540790669631062899677778037711442460557296583601852853952659642147227593336645972384585627856255805465936994125720148839263228248976260954702902422669185134555151991296242678898519822468559614594968055024575814383165766160395404510165769255460624214219190700376323673778675164096610128965764490316906663631682940039349591655568529474738787738606530372571360189685959583722522797486899036959543508047782662031971308473779596156533348231163040230936594025953855916808242066687201875454500753942208643889600667929444642520690015400028727632661594562353791505632454950713099889872013399763947706593410426862907444440797441037914541497517309628304443410362067307982407372378006736997445387208368990949295172207544320101874311248722524834934221787819380800239968847762744043238148175191820321454017448651567091048985111478650752548020032084770227699614661688548037777671325493939128941137345942563784552309301832974482334313994623523583143716104512948725126602399612585549819203292258992713574518595266986418232508184890018178437825281958443524960615915883617561824194588247816347614299619757518731195173341531580193826176761259052761456081437511797871605494381709110097224404809094703135132812503762628027041416203863210609329854914336961354646473580934322867663195488334921666236260112778552483987558477216836368293639287765422208252730201016902631361858222920738541705642456878057143681387559527453985508243957459970212799330339498542176632393350049439886646781976031417744259185438231655760530066574237190538937518941572265909906818893654877426362399834341035913448366684754130131231501281728729797304805760359263188316322018787966320585025497)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [170158709047117440191325819968521391105,57850827002560726191106,3783299521305122719465619835907,295005055863324144141749303,5983140976913305206362130223488988183553976065630654581819,1862084287411306759111644630077,17850540996659252407963183596751935,146231631844632595875175642670782008385,282921554708838226303339621,19229903306032594525466783772101735,162182367160177920495033859589253155959,3387273556539072474077889088634,10883787332593458498582362922605499913063779457,27748544975168081707646068865158275,309519841453954113463635076,170160980676950726591331397030329765012,170160980914683580316710243717727800482,288959394504172196780887203,766337663667699888710277699584054315069275414387903655,421298184071940378486093891000583750025110482399556434073769364665,30506011840789780536712614140759227,20771505126306263556753721259871422,309521317247553995839917248,1393963412008169172878099115097922611334340,3060294170850303987673142152389,2476148492572930182307738701003,3451284598552083508554866427602420676445776402284632950100479636688088,309521907597321788165475548,1677034467512700373543152785162905922915550,236621487644028318372981568469512670434,162184964378315542895138662998074641636,1393958759547865181777098548338891479764202,295005647204097143637691627,2535598632220308038005600963820,309521021252756573402254573,309521907705419173802724590,95842258185,2198774960039219646396269219083,20771663609223527397759881367964941,20771663597138697861373962836725009,34536322565486463110419,170159196122080137613480484889288035606,1862147413749195516107245573081217633111327,11195671072365865904995880461569725013209107744,178940502614059584221760802,28558900526089675536221329599483177,93546988843340275389030909641097106570318193413423,1143432118660357444349727765742275932859284320897420744,3289322491957562242563386784425331157553818931061898140557743237942751,10061125052635147214813601842744803,26946129896899468381430621634130752683585138623327314829292113813672873447,766328160159933071083741560898122004142491088207203822,170159033565599765058287200737740508657,696978715322273232442685178436080498789875,26946129898544972938751827676285721866142489128310050694925693677021482486,28272680752320326357590542596261159326496340716405672640217572260650569215]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 61589318285675232297820744401599946753384681171077768864883258474953600250033296231815660394181501781296157715270104004344794607829025871835740957182715000571735723542730750296101528209510242329385446154701545666418234395970481217314129302693941319479818161892743496045772129699811320235958817689166583626550437726453635856558161443917450790553459210603132301567060638792752815092380149358761791364144605558641980364496112688096718891211906478321907866503875624585243517171677420370613815203384756983939546634071146489209872414749551631193562256125433912840290668735596768192917549647495872967172327424613504523087482046538288142840509719798629315383929481561716472998997278659056062532978691641169210779478996325912026865256123363069518884352078809695356868767312585512332853517640883862352958197316173900701696119390995168749549439215246076203384760204151270521399462541233975451583809920745378954113500409373353845121317578174015152892481286901768634757022627947743293417477048183762957777736612450793450640396167593036971397197048612123326570594229048336197573934961805523077628512471752049116843082401923906267098594118864357462192178925155768887196321830535973907134132208534206905403992809590532697525125047111101850346819652481297698302333558639993099953403104288170625897733962304224997786827954945804516504938171733870645984318619894578445466813145435848396549388055479461904513469955223877277306366278093166212177466411102396202127219043711818129351773346183973005930098156563002231325294632356348768132627337583034346541696245109501842072087332147157002959545120105466018787694761204307423479240082039743729528075230919722515945727423731259561334456216143458724368484248601695771534079771856783642337253884030748261732965731334173540137593738582315102253432058782889969879946605132248254406091623952691322547167601751662261291042989599038668486277582468360952294259446956547313806004683738593727120586376061907768518134951135546980279826482570747534998149370622450630792555775005886513766935790601635291372905538359127671193894529117010368861284095687340946221923289026209593396091557498462160121825338706318837293592090626964933679234875687720686957033575841549703396003217826427366709571764071892345959335864955963788545477703098239369745178682940824251367109611464518510690531143738959474533680301381327934809415868186364034833193665280055739954579799776674030467126795633141807303577079801907046416981034001690465935039439151442944348193666686416953329223018583372449538918548466295545137795475951617422374557920193227042275675926100907132884356907703053308282960746994246607003281286438869717107104584361918008120034348282700532607588926838807164515233724220286082431440164422864702298930808920986574702265962007595722764165253799041633641555273552866210089102825988977225425466796501319743082921799878045363712392052573475815790440738243370231424185544115729890469542550788570281776108623541175020851425660653772422820229802414605579291891220884)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3387157494051966757516339891723,1109328481610138387664388705839,17039163253214016248940709105919130666702753350,1181544793663738137769156596524914416602786,144231542195280534396027303168565628580,3289322491153896998146936803712695839818988853787803962083258554437307,680631866995914133150873128832839021383368,1897358342589550207767137685452914826982495867484840632074530481213300333150260947,265987294922151439010516742,30830520495764186554722439661014799,36454765969963087646541,295012731618341065364524893,1393958759872304449242652847511661540986782,28964152526570973050110250131804063,3289322496577509119807983826608472173034661413313231747683272639434704,2476148492572930182280358285265,26947612700548179969526796174152248479105392762952776326495347279208697825,2535567196015630330859840884706,2179035620733156281831045222371,4060590835221856577763650654186,30830520495763301056847157573111787,19797810745915307919499652599009260,26947612853593562862907612215403379078372008887017403805727838821943922679,1808408307037898724190516817310968845345298668940749602990567185854486466655834111]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 145507307815413837427406042813428056446220439926109637513098571374255484006947268596988222472654721385049083621136458146071450738567246905532300572105322984314237496333567159512967724054844892861069345825056240144916874361671438390857872628419662236875882060105807245482788600367368221839044764341467726410305519296777211254078781093043100627177218357506026598511337959145315288607033331363261557311510663341663915992569181329885212562597812902679116773601980501069344842988247235487926060891858664135284051024882469376302733854492164692895878547521019091428915370529490847533656335704371500823403838863018582498042545282696191031416624417490251817973266357189659274133673089636756977299797925546487408676264639656624246280478365625353124250772007024517086231286902229817041525876044036452802709042642859375155011816426103600596206732612616777353328968876109875613271856869772804569424763391436668704931631565074668789835903922469512744566251962091059457984625715989349480073632152880057626413555846082793326152259134883355836450389121201286688832997827647003678281586245423404362852799603330942142637235082968146557482508481035670664658382086463331974455258455871231136600443615993732731280160057192845523551937497513744865981958195635077958919834158190893748694337659716399455936665361212634690555568766625272383317325609686086337540554906371676418306455012872479003338059966772220578460152505534625230134741647403435535537096444288474804950574266870052803720426562828603245431682949657804838874892487448705536262587831975137441310429559858587987359432502030724932790378856920453728788954900779016284804587325400581919787929947677829302768355806514070935616976084662017810907971744524449953316485369515980417144326801432997713463814200211937146877628983642583668993491891746218470985314207321936165089815826185779442545054107347271466229411608062475560377693070332290321805275426739457576809775909425871977883840292554938548087653623028012226891361353955922185131087376773078626346955027578702167180728113501638650958883725582735464579545404472724964171172908771690286418631402916566867711588064297879333870303922031055045263508239609867119900177642858357127622551295421328430390025269992289122631620672035699222062943042406267127523432680528648113605652977831173718281809415193294785886264443989900205365423751624019112348199002192879678562641478616355952989901621850565351052757194195948617393835665445611903396793031526040658383261266306053429234200521813298955592835353343379565701919035709230373506383454432555346764439258144829625244881029490815807847448676413326390840859094794959842486399259298346521261327831384899338244974381877433843775496993203737195570544185237973732318547536598027929805475967026185898019292882491491881092544717000541407866848995488901352757581287187506222952836956138712567988851403254550632580706858438410226033194780412371155356948)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [24989077542822864854470064651554838,29074789135630457393175,29074608980639240212528,3549146580727156785,4129915477421837873158001610806,401528624408434692156608485653271658530051066488653392587707175099,866419994677436,401528021806668095035255157417487030594075120662530724040393937089,309521317301526822622417090,79291638120817755065834043360287882895715547533526,401540877311022166957459493114225759894895298286480986383076348209,20771544757308350255089959535923508,680631866995914133150873128832839021547831,401544292054366217311795019783671984865425657967842774817851363671,34388009956583444468088,49017005344876538530114176555608986128949530604286242785612171,49017005383792308002733461284348053088473226604912459356328344,20771623995141681014752196869378459,401546702461432605797208332726810496609329441272333449007104315883,80392225085929375103134026126340267312760448668144,9946818448224076266951494919852163209087472116,17850679612090334842163211281519093,4697645168451701356404562566401804322881350165967599362586828892240025439932005131476034010844091538947494399]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 633166716434604647209379130742790831597805620370585958236992340075128759614197107146327916556507954494980457044625686754226847122650231730989620795927652087503336433921625645530483394011901715420043250036787829218952578938685205079630190610747375971237835756381682372951778035285708400665875661680961909467255841898334430160330792720337914964840338615406073845627231730804350186376518824665676665930403324443447785677066222121208922362607026641104126661590801238150604669910902861705170442697132537557074467919329253750279191560838879295667806256985416718978454611304670556893830833164860355240446268539425048505857929492485496829646160408372889272008120626372758502804749221880252081078122208887271423915768594811367005620470652005115506153652998722990856369491202189920186023890598891457994089608702702962241311316148888701075454755544585792107399557183104562060869746191161531350189623538916112005442658302021127737841222527125683157687365638319889415157048175463874821322086859828704913482131462519547361404299498154210233294275761787274573599738955169694371540561558452030950613089338646376993444140849435722486669892130467678552377824675930303642069609267034525332331262661097245063933382958085633751481383609501244490595324603262160118692336335414655147060640865633855886296398833573304738069694066632407290004941080757340865595765047998899167069080236489695101471673686560785990747715741328226242175528543898950109783188092766990495922368137321569161498115164678119216515015267582385960972505366560813324582945660087892477002841225981261518454988421257996208363845630908751408737281176204728098833799724231272089942871586211723796956475636659131111991308432078310470441590247409184355617723165305505768958520845586071417854059337200812463272887342872856246129209194060652732488370128341230465083368814982168797820661290626074233901283971232596172556002315761686353631015212196920278241999410429259010625594534188634574040734908460321317868836521306112143085350737124249634478080428663635139625210308895799638706151977663843905336168560548093055242823411463479029407073265669286195055720534971087138648568041175532197570642015671665198370075153810967839570598014712227573190007500088443523414727828832930861755774598095515282258605024524151815897747579658849173884128734195897983867460232483590593994230037655536167097439155229523520309005532005130693473781350974238585365559809177121313796549227702185550833716476888050713857052017332924724811801772179977288180107146088419915113251306287207469458639578618229418912158526743914607715948152338155278357097783076230692052335545155050597663114273938023256057618282721723395651188483086803432096077951279780652157928336665134334737343402971060563319410197311553092664933238423350354514513680375554330481738849833234297554272235287845935690983527349402096284356818068512797876346550558159806737698332893229728092463579747932391532346934304452)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [28272869511440713118021436032840430822712699495349716044766310334546399815,730408831430712014128204018354630326181492934312546890,19482031696802539786827,49016122295165654822627986870849266791937594260381308568556108,2416724948111604731999782228569,1366659066207492733503746379576787187257946,401547307392616377585225369579521315313758650453032272152800875100,253901430926938898808394334,2535523668783436422144662131295,170160088815503791401106830765908251236,2535586541190810320817108832871,343784711498026708591392381544979458418771623311043095677376099948195236893385,220752634994156703291069772153804188424190625631667060049915633555035237470952,5983140978374985287768240486125394686505401366088753140531,83086648750906403705342397664388895546,9367750238351931961673881515684724932446988650798666109796,2535569614457565370476894114661,5665069925586703216749051504324589887200711540,658570182937877378986816580942228696264553105737732985,263307246714476536001692656763704342700692112949992642884649112446,121360226629524086226284753568639128407201694391374258261785984030503254621934785051317239,66718490099158009891308669848974816767330063264345062162387195873672849099411110082836314051196834815]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 52431352216407676241286724547259216285048406157027020752465900496604755447131171069525380433140655356850302119572542290100869427415448922243785295898854377847783643379546190420340662826258925882327513813305386066484936157209336094182090706260599778341389255060502559440657082521001199598405086253568230838334273090199184850303659668889335160066682893092224650064553528565561674606869960969589209970558745795459286314141270694829878506830664867561092137084298758633813423780643925974637767986615834209623677244346817355148860266300241923918573908035026200590016442857548152192103900854658229320417528373661059493239949202065339488276486708286742948571432275554456202365174481683699389198932077303939678116472083647868852902639101383899225061123734395854465473496629410167730467650148751663792927977992638656263851236549881951475064281095838827717963147312013432705647878425418350119133298186109933453841391957049086801913375588029872406232324477052771407473303795044941029108759123602248236488698021840515447271119305738120671506069554522941226746349862092858402882637475977257993933947452950006182837304551414808251715198110809310002287884291711665787719867264105737368050364017426227105703734334908731289808257199515075073978847856821274524318266787439106665613928104349420431200058267705702675380135040200781375911051635655653188285011282916341943201330971692637478026189673117055194366740975635046886754759998314694141518212888385971111924340515520597990521153075269503499412306606422628618128579597845381119544035878511676736880573642353789305287335338542913662128541766581656094590653920985354498072147463206621057741619826751496090713783658280577687351033015587303564795937338536049659457151192616572896927697542692817329257679183781331007762482050859896533419270402657605185866854133386602672494141033490168673194299626572562534039010140987725516450501236060563545014340589290100751433673928259439249623591833466410986165399315892600826568420865332612673782363214579210320120425590056167372062305533550019699762695686454563348753935251691477966046452403653529540406487056428418304484535613652829347722565466600770165512043707247924005155728124071728917782398982238120125566224405773078512515636199143929866550853994578024463174840281390916850119395732273366236883563333759704546525591947315001125325814724274207836648407920381815388222248447196742032893376997694251554971346435676016563247789397104262885467096452961197845123737463997719775332047271048832817730644676001991175464321993406915334124878110021610391846788520401048819398119328820333405755125457529995766202710168805881098056929120528134411358668627541412177324036585387353809912027033730019639880227363339838694038018826733527582461237421885024902340127000853435181114146180848246830952914877067482111826777003517838676553199765606062237493547309185723188076455593405)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [401527419278485238252854184958770417215903360799517965808659092550,1584742191379025358923307439230,401528223360505574959783838223358589965432815469991613772067329341,401527419204913470535314843938408327194721513058619119707848463678,2831105747106624997242474091381188152942272437863859336237560580906211067577324895,401528223066266431113533177417891346754680994278741798782675539319,2060145019929353439854069306750,2416652402674396493007560529281,220749432556886907480280454053613472196516306112365362518305407591201452348927]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 27285028439423397755618676503351050665483016876405414659732335171543744920868980943782247273884525403963907758083723714272102878287648811177837565630837320443419393644345634048354258331907844606746894061793358120195542883568192045883914766231197421466126424847738168028883488061250910240929878300795920376501469545738065829127672069783364585144218151156094076494175050928777241160543026864675785642915204909881008953233382861625778854484355996290747516132130677629175027461657602666691999278900575104537707308940029506275146794934590608286696510157548718331830152127925436824984784896277077996035140512110617234862243100481197145466282950973698230098022352610401756116527162313490672422947602142413460012084075718806542134062369121655932577091794553044195792820148512028063671596779155470623180602274757278954486791932935040651732041254567385092701724763302022298545274739962044671853583082730396144514360171717745864332478122227949748647453781979171500008940319996982212079411262340380429379709071921625415144167021667768285748257518834850465845669467803678469955562762455641801307958466163949766440622852080360938778625193925886038228338541167717849750638168727010304138970001976047312616951355058182042105095729376366823640859369786865909925529513840171717073816978077064541106889452424000866630502231078181162403826185743223749570689862705172311181599058194033206762259795048103792656475580612356453756376855055243240038221611476613310344052162518956334239836758005577011201463320202139026482280079696781155907640839579650139046019117313937964402696184056359423986174834438638817259616534076815203450110625798511734681410431157565332995820474981735598493642258706567279309150059904273173346239217208858611424756900438200841151820055000060314973491212079062752424293133008401228532152385485971632315339845156480778947346854010632306982389535682002099927251749591162938207642426041747690195336356439545045787376489878433656622503422963089795407404261092669670055833544174247109571299612326160034255801014505088363440507954001415270274864710373980479071447206814872648972497624880518812291225402175523860511475926566706992856351066142298178228444583948681354085190311774939931625114904241778485217137130828867456517131875493121045712495850349706472660344232676050243653386549355386605917356600748401128717464154687039641180012293236101934430809022860687653778380887740989648925463542777187828459900261547407841242116720762460630938368200047802294382725865869951292356115094860386394865974549477539165744734100562016747308582549084737000216636444780928788734309555026111477700315107407905044233565157159463548534860733554773103183241654008595712058548531597240019415846038774488047169154088297097502646516278013597624612906986683099885063374800984241538969682601997938570844772647500)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [401527419204913478208376867669960917122854075479038446888521586315,49014675619367769736931299758237283085111840078046448042202782,265991427100934502077027999,5983221805263008237660143789731978736179840772879965312672,3783443383182509027734415431331,28272869511440711744905431417004013733633763168672687522376056858038851239,17039163276476479889332722964336480395108308651,281710119789571284071143084,2535598632220019807639113586411,163514841252623290139991638827531556590,2535528504486714880661361874671,42076335152908637401376012155844297285429375998871018312942969755255002869,19797503751292970560923337295419256,344689336723384300660856705014060513842603841980712110218364254266774086309798,344690663462804647658140820220834004102197442960911317405269625485981374830531,3289319205568860379993238634936292960268956052391563466383143352227833,48012742570125562909729587050785643964872466631906639036831743]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 38537283871470431029471926808140737948044811313480565543980071818562282004705948345191628407024324938621761087800609721910042775891819830672176384290708427025450944729283246760768137809764032417188378800390207260586923205740765228547051214435609311751586058455199162465231859043562593194571001761724409127618207135541557820648160978697377344538367773952593174950248887742975315968097648982001028790524408693392407622200639577598797491052082164860661894611916070701101786950392321753519505307976005298061916358648028317305556860714922185713457538028357770183269107084568806492718364414803718477860669361287796873260264737161743589792813208330427635720364567909717671343477343622912078520102192416583631351298025950404872626884332276865717046863367631585739838557030609902615564430256413032406091007458485269548244316166587675261172813774427518828834553905418428435807115703662588483764412810093706721785075863711558930018510539876455363831780264035628148506630538759257218249724415921052951545410717222775260909371918792225440189296044181239490726278679875902926321284417677394907117616847298724180751892748866349950080508567448870255150176847727866156901913648779832441081535505016711979495109441404393230877719189243864151225732230420012110014230697777327515079754418265381446770803544698302666047355507197327580212219944136137396176819715448871748578424142386406910925167921408749712953452203417019876450265736603225194782489353646265424804189960507866811355802904636370600910093959337359001382290332937769595935065341654273931978323383770309777636627733051808421103195890327390768745397494815262775760337521467885128697871844495562404627304799893538016041088828183377988760624766129057987259445371818083763647358982365943236694061140334500615020442346109646114831394863789932239660618711662661095106563170389681796275638104752986747472660500403478526924727168251662335177479310677757537927594169856846710597984786034900452131184953780795433053560061754144911457000512579279574846516491147570840605497145333868890422505430528955537580080643456464321561536237717073988723360735930866782297738306832632731059801093948659546739333426282299369789029688516868392668666360651786732179327749337314637399852085355198372047275179455861237658004007626863065235293006701806244986598260799545287006893390498740182140548564336115479498918225387290340965141900654473157106623965251227426626780364174387141400504529543578585770078335031614129148706554876464507444362850440648170048514405748865954382778956649901717132733971243890741817518106982729688377957686126890126931763909147284782787108071536873070454963296406333294496499856935338248238413578079680081315314188978887097952188125229504157603217816301928906783232274937318237339878771782569853329137924084685808005117880008118308073261952978458835415756192253665621204520858080757501132)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [1034580697397532608596266224913880321644951,3783299521305050683860203854232,5983236769942354704215246309100572580923838700250565532058,265995558306801545015482781,19797771156017880778713777266514336,295005647204031174551427489,295005056259517751550957986,1137492581225130849258161073989790210276900096083155367,309521021180690184077531561,5174360963117194696409209141979780315047680428,2139382853850444818098602662319,2535598632220019807642335730096,2535598632219443346886810163633,34977260815278487689651,2831105750639887766005255291057235133048426163885550622996933047230109470012561864,309519841453951931620284907,26947343194880892636189153775273985274225945537677491227283767340753836528,294996496537965968166377972,2535528505667036179848013306357,2535603466890064579184571406841,6130694618849296686716071946816641523517008353730203277823]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 42870017512594251224245201598199086466095031211943777772603013238655132119380290747381921350719032765603032048370331085190789963998157754773655205582624208225269300463127511538233187358477325508159669702930805571975782842423792400101038844715418052788382857466497216222070503682131072310384782013556963214429095353207962637016185204178680610118222328034040265891341726771659280523310656648173929757036990377796576231383682257469677389595161107316595696022062672952528903769628237108477910558617009279980644203537975571434008905246108175175985757514844412017259705996533541849261710118706547659357206299272239964920539921745705837809920698262045486651388320087244504961870688078230361360645970737889969838662845916837498053312084141414121308705797535507622093771200787774025266842072522841759775613659025519847031510765011791224320832601733640268759117209512854924638001793731757325113484391413246618145646069551313246406443317524492431787752076306594786997678720337522925027661338401313920852372464431916722018738334054285737466492183066723474892784722707331731941789138849006121408521207891305557351943812499790746189077756956062917907560637067817217645769710286757678106773438223138221250440754503117951648912470540740934440899763334832741076909346922018625361068872706981397028171352314237788854488407311222928676027379652695057625858902652672626062198095702504572933060882110647357828049405494831961751370905974167975921653979113116287805571054872746419781474483655218408983470009058022070641377926652535524441078860574214135504936774517554074777371526816120497534680596863235415355401421433020565071176566133692446676875862243035110456116655411173673589340896027386646830507842640495766135212583241216917579527328266311901176000065663359819142765591303159863085812882884675729025623431070418567877716443562142002072606198193296480548110947074299193764475399174082506803860509694584371472147876468217683479592204028220124001580373608620657276564770515153621321409728072818754567064463387562238768508803096981820489192302473781979140625966261084177239442809213085019337329117289618984958356753037055316806647217252630248812909975143581601609523060451800159544844185447303861309981814582348986524998492537695345655665247378941427318711291252164569458810671287121387304886962030277288051345936490638465428749205541744576557883981981488475318323325456948839509901340417158934768297295841762951168630240794794252394644787790355768946549948136624539676551838583185062965289890400416736477282600816115129521860050769223651440947534380537770133985714395256638340640173992202864349223879864812099927272142780903774613353435793810383540614139582923295664741521254522928399769694346103228580845733757799521160790855058220349499564665163593301415130941713721930002525953879952769540599201644768883164595882897419560626235618610486487001623369312)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [5174322840856977451371709639765039052998990363,17038967250566775238913589023623702496122788385,309521020099766891289860675,24795396738501280455236,87048562294651247594199643,34536232504480978459299,2535567194687464722361937255077,85080409535697858466352200908467624632,19797493838104496564069657558309624,19481311094466365250297,27747505077725803496247982564268800,287123064924724095604334960205500668698,28884498559839123862979032716598064,49016931536622870281732491550874244866329001356753249334025131,658865095573719212306296994030896693795757,20771534832029731627527569276623791,170161468306633891232992272972762733488,5983239763097707957904422790247109983871462955600413547444,20771505123888708074341511910153141,20771534851374907582130056791612348,170160413363811540364402269794306055101,2535528504486444453575875582910,30108635492477640694726,17525824338742845138919611322620872,49014577548643216445103823717811878556349272367077829120711643,49014577539653154320044364824027545465324088478742628291664870,5983509158407432053137406407225363248165750424056902540263,1808404678375213698521131008335480944958951667213296305747916799005241339036654591]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 2349361892644909150695154239117260641978502465849818243703468230196927979915839457128646220931267374334754714275153650779938969802800777458012477342827692719361985470725786130650695455055235226571489522875219870558914150533212438414015306842745828121606006966864604688267238882201622393449505139081354874810070326516631335486554643821164058936526958163257660871536977737969277236761216188345008992802599469028974272792739148731925073313783471954603508323866672652758430597606966491795265738008259225816609241423349386435424699928506067686002421511558241026003203238367825232367251109651764616811709286269629304983542168484206894483768339711977040808383323954642689392216747899791618860672615069598502148874328836931677709668597188573111178845845803397543670741574484040782938258513734873508046945173929443570912611544282548106088780580712307493945990040438209260639107490073644239325661631069350506336472705651827226730186442573134134407188329683570186121720029700099986756947150076045870413410157524774678278505562747882291755037650989079866017985051542113538158758832724297326739976464147136909101873538796351029660773078770778096463161193171477444673299145645035157396894968718584076841805249132915736694096476324410804977617847756704079698371483093746453137112373441596772174276914852235501454155279873748821966237491497471416128556844951981343388356370613374236497413869982638009824378073057000506619962418892860024708135323657331607549578088876863110338073105768195332909122853095312191923211643454584958652335503585196597751107962924420022991914295575583705503027432258667373485538965129028652466659202627091140415032402874024216093379556609038123266022149187635145021115217831909954895863778369308382827164255245921977072383066146224959557912474627171338262446117071912036720159651964389548802106362853855290322781981649700105829398344263413101701827443146880533376801666185915836768906071734191594599076248651428388914464839400384882141796657367096199385893233424360263150692282201770258881140228288953136886706907194754779069251280312636203983597983945790245881472615795889145594121945191317595910742456484335302502980888782025813567152100057388682725861424672610829029946562182846158286513681886147422267170790967484035485915976880864378905563758060677230260052935438117770732318205144896900564764581608286805947190861567705699392517654397467508881846871282658175028164869570647693998200240168801443405246236563723213995019785125848988607231690906209374748245927225947756830663721016857032482620068716200545403976517200030288855238522694135464808192722725565912292569493118784591382299631021658805416111568464626972859928087057870054144521535618842921098354463057949326960782600515180320560524349409885680142803597643056195394103153605435650443978745103834738033528446195566877094108317019449787836745057007653477864350657075065646319495202668747784908902420)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [20284588605422479766244762825153541,309521022099644417903713333,20771604159091850724716283287854134,170160981271278016495393566037111692347,162184964378315538614845519551117319230,113022131263,302264220284781501362625619,34536322565478410050644,1339498958115557432478834268451795490364511,730363888961790196260771543716478843567553877696404820,454574999820965605759802709,3783299521305050712449117707606,85080896363042316620249683705732291927,957898874543285571738128473933401007071237837364944222,28041825482103433354593,16815458861066192632015828911533701126926523753,3763491271455571158033459764587,3367452007324336988888010218868,20771604154241683289124838149250423,109799398784,3289322497582041580842864728565955716241141715323988366084684129066394,3387157494051966750932156603807,236630168396481928782963299904695983524,288960574339203587943062950,11419342834629717435670828586998769538481216939,3387128480717757740762035609004,16714448743360997212434284463807917,730363888783362451948502234450515942158283416531426734,730371197763420072290138704349714084796257124705983919,5983392441790548470341824057601550592986714058376243404208,5983392443982800926338178434907077842061138587860142218673,730398966294551140176091443173701211396732090940218802,5983140978374985287770234571517890824449085206245381922227,730363888961790196260771543710433033805800220545080756,5983392420964150138376457473199041726779681028279204666805,5983428343212894094639284001568545060300021151445178473913,5983392414020723896052423328720511488390538224783900302778,4305962470803561916,49014773794873952567836170101245849657635883452633680074857917,2972677039846907326,49014773794884184328139217539388171383510930463833173088886207,53034938601527977081447179093580849120311068476264985858989504,37783165745836175875521,295005056800081646619352514,295009778283799621041970629,295012141034357511824367046,401541078962939360035858822033731549553904876692712863555555777991,36012007788691680157128,49017005012597193574610401278493486736967860214564432250494409,3723869933544035845960016649674,3505194588523891846850006217913786281387021392385459335922489741204939,3723874771755891354516119674316,454574852319145377717312973,411052636684676875802009038,2416637897188451127073810570703,3451274720703410446195750010665292470948506995287014438112286359510483,413470488450011326329347540,302267466641313578116734421,297431761831604795537120726,265991426614281858456247767,261150114426746624975330776,253904972629681872006569433,253896560373899528607063514,227304325025471571130572251,3289416301586652000781929207140341660694266765853194166990567725686236,421298182600463260630697020589039359442524855078055888203071184349,268403669200385184256384478,413471373767621662277950943,309521315283707463119887840,3723985993964926137249604328929,28558900489820425064035816133418466,3387146615047755792576671964643,730363888783362451948502234450515942158283416531426788,19797771083476427995244874611613157,4278467070700948196155867684326,3451278016533289924111752554165704866849622995588114226327592788123111,3367459261469784698387616652776,28559781940611000341638938524409321,18093177169400029696838260629396970,27748544975167638985794910595898859,20771386279225018552927245278469614,28884458940920835214720812751183343,85080409565396324542186070927821397488,691530872677321210459296418401600739630577,236627572248052661368698637317915696626,126291588978356365786490441421923311091,166828499292906827820281540474875928052,9679046146374939158731400520604048405415124469,14814362201448897092842027073485051260957485219474791129088861247363344636572154289654,5983149968438002442373943053525584813002814082335059303927,1904769033208095433853906211293725957996590425479847944697482223097373931369750015]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 14112127103001653519287562382570893508381347723439686652130879388174481971995150207226922465424711039478097504360531476994313747051902432405041625312174864794484413103604287558858716762737157202454283618233248593247033134358388679605439282696372533233264439312696895056337651166826049216219053983358711042130279386957638848752892479657175190242264005007709023744677740331398009546229176299016326731238075136659751306543892917095411640005985461809624243155399082196994964048108225508871773062069080293964237012538644790012976866683365353038926946506387419602211113971211394989625858974964371416717428885512845070892441639334950397384864949663208501235529134435837502803477184140979011037676756771027861473080294732389204037278121968099626385641559549329042420147435942958197993516836747853863353446938128622239983987723810336537387975314372126370728328063114338173320003173901381260208472810914930089297676751863499049219432846526409708671135305178633715642657050561101008377367006218527501309177945187704254959232083030179980619895278962579906428748379023083398565337281796077363819287005345511109516363441870931806274786447699510115418512971807596857919725680598807335484966110924238202380755014790186940717919595826769852695523088277628885036123959845672696180399794376293778551774501956202579642632912706603514696860021204744777339961076939256249079701131149278714012436495704309233664554520336012743277893045371364913839311636859535101125074510157455502475184031125983344661702494853334993345923516694792454655108923697083550656470651734614458821255065247360526664677464353161461415710565278047945858362998434762428124718595903628978581764014411158307818111583915779172039894889183725864367546936726303544183996799629735697647868088861348777339881302454211584298906353827968971273961810593770858856221260033213812695446536354751090930629558492104216448332895199665408653825307761176252741937369301653710217754425428618703131295004270543157037373256794224642766998638871968527735764069275195539902566018997460003824146456137372511068991010743802905144003018891954774694279671087631660780959261905193574313788945253173500428148813629078957860616387364414149331532071987813176246004707310989770907761908178670060467438944879764206397268703249747137993427113659451399305544873873051148259281422574414277756340274677203075225881490501799948911125218315655548673451050683743270712429875103421249912333633979421762392987992731453326092142988237440144702288642662997437226283752509139182506145341110675481788849017218907375651049000037037021004187681733913994123308924655200518877934397991276051416767821326134720667702647136829523189307240402964231225270943073044476810216759137186139305352588512715080966860691087139842610540586558488020929245090966133021702227355527349689843211687639232536528730614651089036963951483611401276569919870683733803033960811685518455061583348184593334766090149858957869002958496389019207427587019631134333655122046106340549776418534657620041710379927229249695717012573742964025146051738790686185564113381702870558595840328139764549237058802152286721581291054257246226694990446816538424998676751443169776002756268)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [401540075484955001024176266577779419044726792603084860764619103749,401528423614762899025471742942588672430979121979243339126181092871,295005646213179892297686540,26947423979281629837065316075399466399635809474340677112146886786091146788,59621714433636843150885,60212082380763015044646,59621786596798494793255,4278468282136083506145896521256,4090301396164705704361229639209,111947931178,5621550401895217070731366902244827289267537229554894275689123145768492,4169529558678970041954773589550,873017064447535,58588768928670759902769,881813157469747,59179064712635280154165,59769360522993985805879,295010368579662763821948472,295010665294831615060237881,49016612717688360531578060264956030947129850297258216824331835,309521019667412536605335101,1584749439177856331954713943616,411425156335314100424630302535477542258833654113025807281109425730,3050387024349236269296121994819,222464193483615634893594181,286547592640418585009413703,1238086335987229891461845376585,30831134517649564064307393183243852,1198462580962231474401328520782,17606389428134829904078548920491600,26947343097796123950424368936094935494128470679034245944985992129499717202,170160981271255042772750129798134521428,249919852403992775761147759165726056021,49017005347845941627238630558071337297307183141534952594366039,10385792185696870026214208710008409,19229903342308632714966078421950042,3289470598014543915778426539094111440334254904125269035349636790443612,549954797872882535423000510619183611534941,588077058090127572922502725360445660225118,11419097784793466888600653375239019559299604064,295005056259649692946292322,297428516934245581159390819,309521317301386068491066980,2535528504485291532071268736613,3289317558456972695669379161468075848008787065565383551435665008320105,2535528504485832034396907986538,20771604154251276929176833787715182,223678138060719571755392623,2535596210826101321869578100336,162183340676215143111669282402397380220,3451274701819485191776605422316233995470343601871398512528006673161856,33945450215193973841537,49014062621149961701306548315078394058796907123407801270197890,4129922732009881355041239883395,696982702843496172789981111226475985133190,78745947309671821490118572571039450760666316376789671223811733,20771663611648759716404789316116118,3774794055195888679289079506127028600913478005370054157850993729494681,1434212593024582044855484655523209285483414648807813464831448517349292403947476777208795192989,295010369642523277441130143,309521022099574049157308065,20771623995146403237001118296858275,412262447948007033103244964,1017766367095005093505966152298068630227190537221988008,15255103678543313638742456420062008920461074089,309521021252760979771416234,2198811229291168968606778941099,36012007784290412420783,50222797116877176538379165489633763888189399151207013363048114,295012731402225464567684788,2198845085706867772596064837304,2270526135761755632660531070170253995204286,253896265442083553451728575,2198847497065253061516075753153,2476148488144792685570142789317,2416724938961929592845931699911,230931693194456982004686536,2156256384372692548474198232056319850110665,4248764971648702724182182485706,261155133310233358740512459,5983149968438091710688951624838335940843829302680579825364,1140438963039358669932261624527632754976578195153313530,49013890960706066437246648569696932759695748763299696657981337,401540274709252579603756185851070487170224341672180068589064576956,2020512801981003878644224778173,3289449201232357777399698461446512687413424899415487050981461392449477,26946129847532523537738569660580822555737492627250727982161195041900879865,2816284359242105393948262712339941487531276282214749383063600332561750726818553853,204720340303358077106284402673322745854,1822441188097977309487610748927]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 357319964304622881581919677500741137564486789604414184976461914065226326385159617845320214372586200711610646409524884112406140165714603912143257585890024807426036073097889308217995218085402150015815836217346205868441241080640350816118259510857153274086682312351098898400127237028063921334101317134114287611085794519633199904590282169529195738915524801236605117592443281484925688005878750124356157775155150931982391684484407663520942346672390314047934946395186359622440695565218688460507681793577605031061678228805114635618135971807739127501871589153289065692171125795203394612843519975023495558915318123071832627092116320563333261801898066651404290619956738344845768407280784712659304368249311124965593770177569671799575072365317646382691268066760601753122184286896656737360638841790051305302336766286416866114749847289841482237577137219386003891363145750609698720408653514638309286254059837159288769078175150993411780144746424791000730068519692234140707785953811037951640619411754621591852866835432664331122754589605273218109998341606544814255766442388346098195148585461204085647164886494636964837795142420699720245680382438290740159882704752376045021137845960459579528584823974942983842944871913874893931330405244787209779306132353243357503013657592802507912174880155979330976514619470703712023300721276771217094413904880620263664229705105769725813638163869625610487034220771880053681454577431796330384663335428165183960557030367381500044881137437285523404351566819820750999310631835249654554605600712379702681141895983445030374715802537496852555338161773765853331499094317092469858038332133590130252526908293378860588813798764400450116941042463952604622289125126341675880202291862075863436564163695938693974227991720545214589588257811034768075812816115352020145519076071819293655272694797619844214577464889065554957458420025832197051057758563814470114093094425585452261854519562569363688696227704660364053586727282312290417368499676479960833825180161724971100261771609987621136094127420961989162007966407797180750627098225603060037723529315461047493125876318462466418153265958675924390926245333787004105535315838554011491063884415155364988797479805036281089145374991521300296088852141416023198557614476112752024168650865711650236941087399727335625478048070531163967031137228395427653113389788245640424692607657282118285127469333168473979398106397782446791775418420488157961369048900743294328217903560114953491927381598204202562028315464375963005091054635083614332547819819455793370356249287451688606244265841440716775541036255762591699425260021249636001164007512957840980760430386725734248392822233540937880855791229639282946374520535643916905652753881765590424438445713998820735212453379811068819832351530599169512692516263996215406678376966736104332630435106711826487640599121603688460110194573875497488704916121271205593117322780364017182074180455755774190521265248118566948868531154803755609509191433884951479237563386115803957093219360171807580766352244606577384089361471417792309235852329538005638957844778659467496405643881288825465828591088106208689346873992259476808320200915802466731756174843308)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [401546502403439496977468735923683009892989979068219010884668317777,649561485373487827235755832063880149168137998030135388,114741616453826454426903715431179524102084602814715,401521794701007368994504281521137026514407023988290626859768898036,994178004045361108964222159080520848478287920891213924363659664805432778941303616680065655295]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 33793907528879172826679456469683627999778061076160006155531835209577897942651916783418970370350496716510642011853790071483260993448355335952903380256711494034141033103356334679958701411925750774341315579340268948069329310471405297611129939334455460160563001442195766281204371042214290616632275774778138368754147508020310168132828141809142863920405461174918468562351978716186724009782440015160379114600732956278033001519308338410793823145657101711756424611660582330749165729902748171504782621433379415920617688010724882578749055956337007929663600392479593881144578178546430407734585154599567946652011107336442048087341950087911373652665243614396956462818445790600844405886382148985618236595391186964429662332491379745651409050019577053834893798587381360326414315813202521078009483850864331363354327807088722369433197048662697014962204805724874185375298688659516050766743789965010038059168575775014473519978273055117732215403437832884764211016827470457477417712608253261205158190976349334678263941075867596694329567061472654325982825099569728853627117446182357223433135194075317546377579866215240420834710940091587253114984306433352876579682225338489147789994681207904632611085872152459953054784355409694486450997188140199068431329861836287334596928971904449386854740478338289000236586597983476694656643322456149245299745975877616307269619995205902251214060883354441231247936185876710809106215434992759408724703162371376265854681213009594218580780729621270075135162339781799710966270822575634607661244816130847074467408026088558217340920139334791458401618679827288104167112202590288199989971314615439561526535829646912617286497983021286395350311194546175553959769555216742931366866746579718456324805976577926580855164502721228874428870679983136461423127597085837459644003398148898134326798032292252002071463517447036828970355657342468447430632031646059921397177693109324120817499840579900037159247941400364016501842096069618882819282674754773244668607273100952699316809684940824355579141920597566950221904440455493809542657100665347833380298866316866872938064807885658466422269192139725236969089159432546825657448628616957202638173049944298652692405834587509815193995553541881180395776151025640124915510303475584066354919215346817738696151865978524043482645010804715813799803414700318574960444290972503227997178361197685850106172490877193479182468055572225791419000960520372318750016833842612642911450847665805152627016341100952567965661590577838161797498103039356672365497204971753349242106242474771089229716222238698809608800703928194266284368107054475465089518091862580181932069331174847497398972217274060022034536977514429459391499731144854490993148174466415384117043551052809668556432396164786751480868800704108061661648738419601854253652758368371457863369950864)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [5983140985682493474422755077094291576813696431159700251146,2416724943979443842336330506798,696954784917943419850766515666373256733233,24990275915936674039195353844703818,401522598390708856374330048105785169005352807530885951850625262300,2179001769923538232430102602462,294995610878112840958042906,5983200852077937232202810351425353920594622205747853157238,251480184870600885228037013,3289319205568394417531330771514917418123486509040803939768281992684446,1393960087801413921185279660305341567787950,341070833975163026469904451427386586971967051651333895102757789321042946778046,9366995916065648184108980874641628469061853354594860098501,3289322497581845337605284003667008840537723101088912078042254211965909,249912469606897050685832703600873989080,10313806591781210738207049417360270192112322722185201667470696571017511458000233806840789694047202,3289319200144291945187692271642002840496224165952343600438043711267825,14814458536848087463221897032519343043766109857936779375777211264860400427994127426559]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 1242357015129231979890703957317256753368703374915128183687160477200921926074903571545425156306443034950439602346952517225350784097780086284882724612121810619114075689642086314606420373322166831355509513849985659826973071318879869599135124217540451367227781124067007017562019890238128799139124858792308662806835863539080583702243216335137382599888955726349725617780283214349758508324963201819825165733100587875085337718516465559284080984314689076810846228529662711782528419510187097117444919117646750197358571036386644713922139787065498861633837406711732671108649435594317770831706594082351292508407817650133027172821231236237464719795901905906073315594525630812835876981320729795981683890048206039979527331330672026248576099411049695942171137529594790762678463739508244291806940760837830592642164441366159000480099919651476671759941916220529600572081052542004912063479175881913028160432916376280968952945765321354065306778935118638065298011562264824829410439712196222542550845326643321331498792045067018832790864614292193966866459066392724821397663554103686491987092568841679311252177707569398701086753815716678972322885815835362189833011948456249378962272798959396008638555571061481433479255240208017138483478851334975440222225935352220805318961134335454414931972623740384152134480736496309670935995000822655728808245006666731924237493364007903033749772116089478480072163566538661636243897054924789071563268647423964978196037450322141345351559474407578128789307548002453326707820721575745622428504462279991304532507567163785812683337379595682730994287284091358884352026768873195505912166344184800602391313169642959922213982006979942442623295673366450540730860632358301538400002842273678185760116742818690594640827669603008581612014480901196342492268563614088615769162328826369770549992196103510774760938401135429690112687528424676110454421276419097097570794856519848848347834199924831628592535597048016083362575719579421783530587135845161626531365158212067406180257808489865488547440529458277092815307813428886635174926230518086244235893729610935599859006883805115875124695459746585311574308005582703448033234498911674853415328952039338316188277331039829132828766616967852701974988683387406096166281273052960222685308823012099814354931026675435292886169470432574940492232974151731609441271771457555701796240236280913207892282048710620019271074762887711855752709976040309113064968834322602703259593678032582513484885809466189972004324118642280392977490809431932111082032485526047251961351915611591617007984407036745945569269813904993864948336341980763907934321903122598530994600540686772509637097319308890069280071948915360128001892638287439806779947739919435890703993391276566151029362818649482168220696114085646116718131480197309566017900288619469246949423523973752101365381218558178155957220423709007418553468560)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [49013890897841034830651115238414652386601796303224011913323653,49014675619366308056849891653564656392186342576804365662053680,3451274714274603774531198996138874697797346867207744098887495047537970,5040518369665793692715454110888896775879976248,26946143383460243896260662579843903742198564810118264578435972184502855107,189994476469670544077886915631038287173330170992077218146546342026072562953792272359581131,220749653952051222991515418520465611143227698359752302923727137461726901528015,401547305823340936430868575115435382038254766271859688048498927056,14814599384356032385214079749687619871564981456945170854182145301952674313135033050616,6459119299515580279387411762381788165173594295304108965487165310342283216090917373928654439077345888733128191]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 31125106071096946949897448281853916390335930083444574400528861753386777881371631378034807958738548770261214462856093625917233883734149883491621829959365567213282488956213741619094246405351259609970317502590890794950676434247625521563123120410931357672573019795735736645992394859661873720231942651350932026375684821006506629696981129777973143132448052978950546601356884738290347799838157212378646542818612539650093301619107009203775439053224063180548420424207273586084369676338185217291431636445771173587637193236744556112098648393198076324643107312619959003650660909471837494967892508043430478349200013306242140832975918603270888115606162691333557049284733848887593572480480791393852376176267761763006252171661666373384799749616841560463251792416308765711855812152109087655575142551030549819468491015849131065803782990742815370915238769550735014008537002367480678906268597082319165347574145957900724961975848115481609622065165476431239865487573409248829684654773828744719209374031167399231846753593958241791196232906745928248228338183064003233890479033246638279046989955818643045929524436868557332614901357749902388715037196994778359666282248910053267361723157562744965038594381987801922222677474073876702658910984324499874549230568618268656691853517196016226777038421038226801598123931517840455645735858267717845010926997597489203713305337825458149630539809819644612473902828553707482676845648680501103732434998786875364007069765099292060817784807976347387034812438181165103780533006562955178389349011666958652679072378439182264254921466286821250920283198392308176651619735806305853616448584459307770975619542261919027277654540054400503261195541474297398715371072344597033878776302870296170612056292567656943201510874573455990913968762100899794913638069905514959496299314105845558510709814495121811291313082930982273838297292974639096584017932034626088439056608561138171220303645427676485525903375850503217426786198390661537119513270086383206349487867603973935824903319882452171929477379291197169512172581952781194690569871916296889140101057518524133273989601181085699551319993127169809881463933858798402007705310287900635940148204086037731913384082818109186764834856410372311278923606438081957849272910488834496699411585086782400039884991542279263139251666208524239458182139937560921494345542830872211228177044974552863037465955374082894767150712426645318796436950359722679313558127702819077425180899037135204838567413883616202564688779957092342313281866678003994425101540497143860991353325753048215918488191156149525640826553201110883783872066255901995996975772925060210773279405441806883929850021366942538799129042776039404668980634752656793642661097369656232003324078668653862548030457978540123389418366796709798893227500428772414201172915382852090630)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [5983140976913305206362129898891203944761345717821763905212,401547307392616368815858673774583867751883828035877962411588085440,1881862310573575060661037983425,279811905220483191107787495941193787095,49014577539662288705277680973180876466071538681988453763540772,5983236769942176276470934039741779344749309396580684949441,5983140976913394447456543445379616437642907719778081073093,26946493862766916756480319703503647707470037266951655935023642398016563181,2481681214991492380394105550697109917095933501967176772158037344548610066012962611971255933122625969428936108393204443135]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1003505340598746501170256358660342605670181819428813721183024209007555380860751592157795633150691065119711416093584449910860724644347833777896360628175179945489586431591773952200521801493519624120021837838523380287407202550639884075577275656738574514659027858723447230586437163290892995213789209350751552378438401521010285864180046431551908730893540202694543083596458135536814501874337160822370505519575809152725420981365261130951362672120072997207211094840371091868352784577649852000121372314567979833880474057063472958609842847497967180009915338675200114434158111917026542488585318675385860663173344830773429701330770790420745682154228893052102058905913648199866228490397732221364020806380292937664608102838947869588043144979346515497391034238386223844768701481757415535700679328342479453356654104221232707694025987578736348031409557201711671621778288454580718422936087139457260502158952729781044285372922452263770464835384181579894497824527301132630464510852356607462437409766016967296450962428051311829708364538824359312467039501013088215314671884829351147263884886154152001674848160568643092291718292655333003523399208411402380363700377176922792086452156655346479477915677233393176995600446168930941930032047041984196046055105520195830639371408369882894997931519710111997531201681322558944523557285511875726812123017495259458906752264040548857572243073505071432200528903868880512737216194693346483722827207547824512849410793359759516580470353629343742236341694573618685661229195209790195252015650758124729993748080870892248197963783666307750259372264454730392601624291014948736756795365463287184992084747955695895169317383643018979473396850207852579458034520678742996351001966294182085366480032163751043716712496669187998373610459807151664298038600166521564344631740622757219860188434941147032710158014120418030900345025369758108408613149380836832945847350765519492482185174613487817480808478328490006837391530052561638950258713800732827806003412908298449454718088561110034290668506504945042849832209656127615285912239653759313739266878702723319129713794666408406704357189009378789565326477327873985367943829936912485237693698918526525746151948492212047972865471743987804299001505462587301658938822509820715596177703311859370693591161126555958386329460647769429569740281566245272548679627982573654608023671692248181641683378615974261776082310650630639058345389898344776580482999075832023969916937499288591176394384109627139327466909340653914549501220535417379133436029502879250472976063146063807748945046208170409430215124214182392661340908564764013796834407692467369779240982198671930434557559445859828609592211529682363897679569896122540884353753571356604605439486294965811301189490696380606346284160490268150230508217442015468669249365991298715544329460425174929583342277718282772)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [309517479982376745077565515,461828406732355221535451213,3289475529707303687860342834977888718717693638111208180842199161333909,730363888783362451948502184923242669038250207815821545,85080896432358496339493670092348057899,295005056259504555800029484,401528826060351895100188468044110507870294421908157492431564466545,401528825349273964138416037765837487272550960709062539738373056954,3289376799835500825893665740564435567487011339424455280348776043538915,121355855476292750137081805349972497886734727070208341521568858997915246616041136616729065,3289416298373315362666954683521572672110234883840266402768275468872178,8144053600762367696204318628120643183703965183138741106103891938281226761937939389553336239352319]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 1267871825895772881944266159813078308642036176639244219336343592095526074821177677516279496176479466063444244375629685170070155389762994515605420600619147794747299773073417322623908676926365118419142376739297210353868283370707498887621593371132404765595034777424656788600260350987528475060411663774373997586641952807463148074080137791055909582522123471077869947588097469830119350243868026944537558475550735958560833163449152453726373539609583047749369186231800985572472119535701355983448795978220118551453546771619825566248782242900980229351589609039340360718901024979475790427366074321932707100795453665299648735765741986140419608098553361800180521844492365849920639339076675933065503315893492845904789333725947309789449010772063397997788937024429341419682737412816750555637208485013129548506790108040860334092802363831065360109381824294217063493869182950544691993294417726025314443794555149801022665812880622648709262191229501595691519757437162480786555864655281121737994514001506770740039535714505005485723812890269303399992724806378210621625987140017134982187387818367851438288263487779115426834881230331082649431446116632348606141602160642659600946032016039134973932753522840693485486017333868941206909423531795396946137399470830830681058446336925324589024649690387470793036336231025634431255368418803021990292344163260896296791238251834065237777894000750271743295107307455098328028708992164538251916621506339674010560947155700078169641925252474054099513339764036643973990043759722406229403908616339313350343849499981917309320662265985222689257069620528043929176825686902274305589371460431419143586833293773244304439279271635117825745236109693750649630513820298078333928401960177644912987452001549719225137253573491890888507625380074190560015843396203474271929122660040669984303972858878025906456976587392825011571798985286101265250576358529592841493801275975710653183858447975989196854642840835588533774146921496021800380533986223101884975713701995885003105462071668857907268746119349011257088085252727269106720734987065640926456526221984527081044242733592759107102440643208219243790245704154160457803771989844609085099175689223238074435175593524030027914744100090676021681510411456217303180838317214813170511877427600216660185204616746203281724929024501959111660363850092018587780176691968688728024513308434108906236886369431732811304159396744670601407306309808093971039791787317959886292088754547102326596952356631239587743323045935447430963544507037793643697328723373719609050525417718004126136977111957917693629553627796640646992998474575113020192492845674143188456856539933006620495205541209649612105495983752034080655454846580118287826396204956360124887640611761189916867090597938959765995209167285948706401647469969720154746035606931224267981745737732009164039937524831425460532248406614336396642753238291848630054748872)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [696982703249649478249851419846925911845649,3783299521305104727055732304695,730363888783362451948502184923242373872324032883747676,162183422202011298793354463290598517666,36011359208764097850275,3289324143087064780702464900432927205514419143776667220387682671029192,3289324142082140024752903476897591292542766798473780753450518645730268,401528624408440686140198589021523640782859840024523500167818013664,461828554846790351815928802,3289324142082066441014391356986990114814107705853156587761736740137968,1099418914305411901283685788657,295005646159143301087685620,3289324142082066441014391356997881144397571414057793930910143743421435,7009720237176824466089026580516896649330028469976868907993865801734210373135212314401985416339548136679238655]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 2074804191875337556751465876114911481642784397169320724684587112073096186380013108781106075369838899690184276056124787507675732234650321749409860593288278682206680162509663064942835726050234992426743004672590511448375191906564376437329585263388234558521376759057873546184326784732979357798211331324271742783633513307885266972812698738384479014900006644707131756006738509947217937878108500744559683596934226282629664351075561270205290623795847050117061856268312706592992000876443591057235179438301959627173997088054168141998793756829974850230708529180541439494952354227670933602999908318173130287445082861598054244048000891646935938980592782621842291967337549887054041312258876730562396571874322680005067854113965646148729693980832373744637407113141976752667885465545157943053742823133554521806645134253639423094722497877546669972139411941654373079790763412337238156646398703784715417405374770870726238125569014277031087402647164641305277912444040582056817701805087624705085459367908951654764560345249905832149728702010452211304080700488670426537748270587308795625817828333280964583718378936717175855415181586369162005901201679656667883722677963594964340077459284714949733814214189200174384440507241350376231699223533025536550316885120756054436280066976026618455350986111637708395256556933000240034176658488541542069955538512522859409308060620119429268977874461965979214247158294079479749632946015067904860092153101225336903946981093390229047651822139918386900893905876040227811000840341244310997566620360772222948832807659047437017829018556580927754743311483456532387966861188555751989657209218100522732803681298926351165749832723854087960395563116512988550490610304780360672664441931398958746198729100718193623598536731534279730322829793983703024441089383061285280421707818778442247675155688598665215410771602280435283821606826772406651088160669151121645342505631102857720808194928562744434749012304594626514682752817134097470974654472743976380430093380724710512420033435969959501759542902028624468069697834963950513759100028600317948218711087149887710664536586927957790221133268621601153073467331812105295895641307684752609961146751403660564827276188790111286095760314400091577133179463218727607711303555885913206642758539491116138548627717651637930522858171515852727438991151771843817743059231448543672059481063366106409256844428731600836067670377813274323183361583277818742745853867170645439302890271774786179900281922946031805363852721248474316886726164122320198577943954289246386378500141330842895456114409672202118651975489701535055025403614786888398735464745976885116352193638165565003675400464590559584822351012801158533809949613000640297759043104764325259761701384077056346987983829331450163225907884201130044330371122392206041404537525888369295142088287362160006263204991043872004192433561830805700388763499029427015886756)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [26947383646330474605454412444549000480833599283781377719165960402395294754,3451274714274603774531198996138876027593279838841542169028965421378603,28272936911311599942884305472323110252503946430060014295614546888369007696,401528424203250168741839118694445546444517339043246861146993028308,17000250165318160726803357875507012704406575612421335791126967624079191282565010320600,49014749259979522839375798426512608227102938337465434525560062,49014749179161404406221720914460318686129189010597216524856779,147628703836735575465451255319713480611032212434385,994167062933967394812672820754651829792740754059065173962470986768919985072489863392581283327]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 96531922765405100636015581328439806702318719115394187722717609076230507814068291594248518861074720081769649065165478195240401679861261083820503888013104567774220358962117324643981910068735585921151831626568801483174240941070422581357224606404423065451155209751705038299432806039254819200384954843262038458481652533838692573470929269747325293416699980113790135520215974037075835278010951532380604382630478352510284270410506654578724577777564615735743660435249139352420796997319531013410432852508395806024786302042076959530295571709321209417481669652104673821582109811349288544720515261279648755856565266357001599072817811353467534216828543686333686009689566315638407477299558516905682942647719664317043712103067546799677956944762305107782380785230090042343579435430511640747331717790883373804621696532623287692613023086349349510330140403874729550813150364943968455475038271303112139893586544087112586216565483587391753437236234474567444311147553580327129943824679918089549796911403772986324556296876213851061667250832055825125111519744491950255754118429574285282748308624920527942976773057686303481909743509188408538031909540734209606563359715236043474293102211193158724050164728330956901727310931689880686586414707597317795883813389717083729265299629600314558603600858400094765553226421928725127477178962750701213722727055524968285881280535870413575689954875473487241498722165491591042006926172797381940833427965402343213543488911699047039277063627725175075367556804942436427301583079115485331470044498408743393141806605105163838432508879482544399254937859957841115821432425331025220027161669125000989985803073905694582364368836701932518268516329904310517737499139101995174352061020485620408342459767677073102640147264998306911270226346612150487572199758283065307609047557990290236273088076286870230305218782523137865681346928023136634487496133065983593992686555065176022866290172647007577603111513821900815160221884813198305884414914883492518285196024743555966628641914622769809733763629319887708815133028275108967353336624201794945995263956823532285139013601729572416926573877667538955218442016424870531189890014109208584970545539973551458343342205716908815606519350364548042501889636159825073777239190059478124188731075158645606565519231961646515467512161680756292464184855891068448551103761166632958318966064562907200770205282448890781444153756893413447972206991742515997408330690975846086239391342038970342588875485229013310188868562413077172923525319080318654157362427806097912388358224385365034633853562440104451342808958438319520804539197934186852214495987139223000178569854862637209469351128458139290064210367175362381904239572598877502676074177661799715615888508048782120948954293626590259663233177472090682242805700077610310978442608845863197117722586499705519217257)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [5983245749409351096581114038712123244124400943824598625930,26947383491636372371312781055802132305363278323220766154880795880202858428,49014749274945298713614436367693415252688945552807723526418423,1808408307147895301655575334556705407125943445412122641853689558417887575713148922,3179564876625501240839622862351844969146616673611254402183424700786354426357280767]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 11806486895987502361741689546165976645040755792239559487809620341761230097364183875192429172151421287385064691674579374463310464286002465499794678935396955093002940687751634839381974953608846027496735485480609104222876702500599809589673915539601516461279132859019353447204861121689014970557574269996877288587540495804701993173716648469149052788211112902645667134349202268314228978938434526014464648875340999407707460888434339810057190495533657866069925366406720196000505572216065741842300118023378568157708050097385543977065097845577857805532055106648208775759918965957627228913104486487156717832886846386837246321502475852365816556564828938162109216373882123037134983848894512469370980419984730456412688047874322200925329854965963150735279984518367312484400136728414399983019645662730245173549655633552289829194218087502949606460688249215915450274769298148156460652373910174585585668520036203606063635631869143662457124801393587754916817433798038648696028917802252007942143956418347886930867672994380046969832701334075753939500646301338990809881219012840553206806602559945677994113532007645623939627395112353653153575354433921692184247280409713150675258523552753393370747033648643645926207712166421045432325154959171530045368804267421391101733067643774651513915441058640530634521358610510653152010376225784224761606390214132534829585346093586318565685846569006787632601930273003227952057919920926178890302744519534021555943118594899187822842404600778990687583686413487602748626101700120541617092195803101139816755048652282154695508639936856644380511690314966953088179274837131976431273593916189484110960786765579432887374344389272638038798490875790322030465335946617173235127294194049433015340527821150421590267253736086505088493296210371521679471324571310336293600328452691685302058131871233071330371459814319500433712316947019456165207930377804387192057719207707417452975883061537080060091473713207785422548939468301101514119447825107044649186881268101740820224996405701738850237034051002612011943194531109695337575691655209322853023662527129386172316658865022795184182003596366181869085467785739627435435546914250113954372213668073990692095386676106419352330086066066520646785701199196962275395439673468217056110844245424151824261579048971356271071724852012484330415283913837152110983019987161339865981718060177115885926295028668015091706256942681138688257645424634184999522965689020127698642330224028718350831116169254205986781222311570321655097780238084223421353266426139567954456950650093891706498690741662684751025468236842773218660087071441381139489006269505556839840964607898708199668942861670337385440253235840768944923927249902960798261640819661229948495067510915403655607468720593439534395339048916067144969604835257243879555536350725522603984290330625427207880)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [28272842487315549841421103432995457566349957598838064840734407481277116545,170160980835414313440000089880857571461,730376678394560063176081968161790961095827175690891677,3289475529505749853372113049943251720645581183011243102866308411584942,26947383689097522072363325689095688485064755992784309085745854923961430456,26947383537715924103376655164637288185168433190997785758979213310577504715,220741481003635982311627540317801427481178904645769321735312086530344660398547,3289304390603815567594043270424120937933016810716374582759428184240600,220752634670624177440507826596252524180145697565772870719160090003231063044577,56449093566080844410529928975406460423942207923784889011827177,3450143129501444151554469453162284033853439192078421517716531950205906962104809703043173188264127095706980342660711477759]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 825511539388842109660106822954336774346987087359638824350564380678950521667472381294692408337265400354346208440383716992133941477602797855773120413074946297828333741760159120564429887725249340844017245828715858198737095958804360616103391769473451508369248778299751970839086254117558341084271847689023364189451200533333214390130140424210982768142952816574322400692220192671306466888141646382977814960507193963745888566774816484925540251783478186658040624602330304246315550388767692570205234256165106141041294118748861502538977028024958766575568460131416935131659244459916811320810713230317650163895289130108425799295667858582800425901339261087590335473087201810873358140456394478498795100183485069455283876732126439189799119865132991670634011236056716805278110309846076114905965339775471504374291393405709255351925786171818582910822347398280381704942317106577187403011471327337237878582645149739375051437235692033785825282065095451482036968833997181569714724614764106769828727093439616692762421604820985625262225342906457311590644772428096071190017925602184726183583950960374100617149044319275130593376637411046593770595602811772870650097828005229690096753601455601606950209593888824239326371650608718452503085216342930740186044474570372395378149436969656467962865975229190055297951920389971380828684484211774281151807616977578037968978476925701926934371778112930630544729262537527193849517968403173475416520744647063411248243396886392736866785956672291651695840136724552634904371570639056248463703130379949867172925705691460380747707346769006943757801422198416401709775147770306973594546058703068345673892749262955355694980059839576470939631372628069381061874457260213850544993522460035397971851230628723921814692190183133408469753153373363107111666811126928416832863310525244143876505481109944255099092245111091409563828300753030326775522657376864776925015017016835390953052257829422919247119013119599490319567729355743709423449142167432924254494372730334299371206629092898203328405527804415397898728119371093129609150995939353867656284219019325974130148486569880828736399041275497612114802102354870640870684716099072912724088410149633000319126758274946632369644347360057747961628994300659810974689740138399519130281994466139788663153031995272206044030849360550235060475125408218967379405989619744375504752751393816480728793164655472982070939528633176420080857525544074490004357187823621049545623325404597125729316313656262508261380209850473080295402137112616848173040936145458709020139899923068960035799524756753298540773876610016203959366768856052077507683193125765230476469220504345254706454195814015371221067435132173562476139028557681726392964978211244690197861231606268205008004715513214516903459255720143147363372618285240769512648912230468336996958290773551276506094301)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [89155748142500299310119895620512985091834819015623]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 456 s49 29184 (Replay.Compact.unpack 456 29184 33085789061406150906354918405509793523373345738729246696277709949477076307795004959778523289274944735884520903958947908525017424135425031754206653015631728302195820381837958179473069664822732602170620086647815469943717544675128698104524779011394223251613823732974846648815180380125826931970804421026163987633967716615297627931142120630777231515671457448817828005216015178120473654859892119862619367620277092508422543490641182125151123978781992632395245349707137056325630252172517932683673365243898871037824125220771008430411325740718779305476576412065599811721104887216804581453861642369694182837198848773756130429972278750446283503358989003982155160543298773064645934909921160829915140949847875348652696866338534392636420876136697206465829174603303431518467713670482136457026959047746702117646190241587150228518248295580318405438021275552062315589139772716442738042231378118649797049012682654699375447675213963827094327330635296479128545130286115789507928439148278710352114295599400400041945611855236116303786184080763700620427077731671484574424282110392080553735458047985632556044540948163457685965947258330819124720658988999475101450535215967140065195782652500928437212501684560540473243275544675074965771382493614005247100668428090087650946249687936238140120126099819070593393104472327883695920678458096697476106040831909270329939495875996081962482859100385353124848230722614024953389128778434152427297135712372081917654818369412400049136903769662877038548870678211605477627969100714994863507521531739502306682073968530348933116003770860337198704060308207300434505630361635174847918978497278808040364782943808097456434550674855731168585029659512035819705987628612716973253493953786566191232177665118764430506627334807117581305086387440041716213033701959544547961084769963723385269935139142963209019324057431396298704684742619553827055927738162401605695256248192998685075214836523022007391617066018070226579277422871782981112061204562150710444439284316335472229903859677210628161164565471637506034611966558173413288790263114559614283332643749484779559531625070330143629446942534823726866902556732332971371194562112455101667463445564458400488797202418634287863169762543619116741812757216884569252681221537206443478524208781143716117030192999581070291795883388655377876342363670959309450730110062971812604317903270150690801036127041075367455232978323148511538922354990575359870466614803343476325444904223342199931184882579043091685852245919272362228218204909448165768985548)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 28269553036454149273332760011886696253239742359913423645454354941426798592 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29639
  rw [show get s50 29639 = 28269553036454149273332760011886696253239742359913423645454354941426798592 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have bit4 : assign z 24 = true := by
    have eq : assign z 24 = true ↔ Seen z 23 0 := cell (x:=23) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 6 = false := by
    have eq : assign z 6 = true ↔ Seen z 5 0 := cell (x:=5) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h5.mp (eq.mp u))
  have bit6 : assign z 16 = false := by
    have eq : assign z 16 = true ↔ Seen z 15 0 := cell (x:=15) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 30 = false := by
    have eq : assign z 30 = true ↔ Seen z 29 0 := cell (x:=29) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have bit8 : assign z 46 = true := by
    have eq : assign z 46 = true ↔ Seen z 45 0 := cell (x:=45) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 13 = true := by
    have eq : assign z 13 = true ↔ Seen z 12 0 := cell (x:=12) (s:=0) (by decide) (by decide)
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
  have choices : ∀ i : Nat, (28269553036454149273332760011886696253239742359913423645454354941426798592 : Nat).testBit i → i=12 ∨ i=18 ∨ i=27 ∨ i=28 ∨ i=32 ∨ i=40 ∨ i=46 ∨ i=49 ∨ i=56 ∨ i=60 ∨ i=93 ∨ i=244 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (28269553036454149273332760011886696253239742359913423645454354941426798592 : Nat) < 2^k := lt_of_lt_of_le (show (28269553036454149273332760011886696253239742359913423645454354941426798592 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (28269553036454149273332760011886696253239742359913423645454354941426798592 : Nat).testBit i.val → i.val=12 ∨ i.val=18 ∨ i.val=27 ∨ i.val=28 ∨ i.val=32 ∨ i.val=40 ∨ i.val=46 ∨ i.val=49 ∨ i.val=56 ∨ i.val=60 ∨ i.val=93 ∨ i.val=244 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
