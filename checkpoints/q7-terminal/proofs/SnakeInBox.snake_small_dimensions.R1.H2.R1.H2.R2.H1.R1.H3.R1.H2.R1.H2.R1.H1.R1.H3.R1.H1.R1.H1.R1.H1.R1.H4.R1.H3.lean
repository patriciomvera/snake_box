import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,107763146592284,90169885888541,107763145674782,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,384874976874540,525613539889197,420060422705198,525617834987567,525613538971696,406868431835185,420063108370482,406868430917683,543208410681396,420062571368501,420062570450998,3268289863133344099724308058167,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,239715280654399,178141553659968,204529834561601,239714206650434,169343313154115,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,521227842523210,486039173369931,521223545458764,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042933760088,552014168559705,486042931925082,244119770468443,244119232548956,512434434576477,525629111111774,512434433658975,525628574109792,525628573192289,244120305373282,525630184984675,521231599505508,525629647851621,525629646016614,516831405510759,31947657320,33021399145,31409672298,31408623723,33021464684,31947067501,31946543214,31945494639,33020809328,33020285041,33019236466,26577834099,26576785524,22281818229,3664450022650534889795930886262,66311590007,67385331832,65774129273,65773604986,65772556411,67385397372,66311000189,66310475902,66309427327,67384742016,67384217729,67383169154,60941766787,60940718212,56645750917,302267762492004626020765830,274910391472263,266113224183944,266113223659657,266113222611082,274909317206155,274909316681868,274909315633293,257312835670158,257312834621583,257308539654288,556419732115601,547622564827282,547622564302995,547622563254420,556418657849493,556418657325206,556418656276631,538822176313496,538822175264921,538817880297626,279308438048923,266113760596124,279307900129437,560817778692254,547623101763743,547623101239456,547623100190881,560817241297058,560817240772771,560817239724196,543220759761061,543216463745190,279309511921831,274910928015528,274910927491241,560818852565162,556420268658859,556420268134572,556420267085997,560818315169966,560818314645679,560818313597104,552017925607601,3723878398533908750322635641011,295011697808224143180173500,398064284766402,398065358508232,19797929666750622442888318721102028,25962752079892577304330685226324174,305892473645230301950415057,468440545136855,30506893365331175986269552153202907,2416735833167861125340178551005,25962752079897299832967334202347742,454574999821002989960433888,468433028944102,3723878398533656513549465063656,130083280804198016664320581103066182614669075943672,3763492480381300689685440237817,16950504684325989337030410764894259761806741756,27585315141255268490995351576252669,36011917996005155180801,28883389355891336869634975299932418,345287726633224,111413072137,102286266634,36750057930947762262286,113023029519,102285611280,112484978961,696956778759917285346620280948422588240148,113558720789,99063206166,468434102685980,111950074141,102285480222,109798592799,295011403236843491831714080,111412810029,101212262720,3733781917667420008022474756417,236619865813851644096680911161841193287,32470161148251430588745,9501146572807858210608820046801158295894430109,17282603826867026243898903331508651,295005647095979992025797036,696981373615926283982748220930853237166510,9501211932942415326742920169915236479701914100,1938453072505124126963317885607733932200438,250568889313218673551303019961871634938,1101560099293302609765569849315563717596550706109649407]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 86921211836841242474975208666286752194798109766844033117754548799526011666532442208290962513348347974567268749363301824567319810154989410920439024350657510763028635192830597853997550733105416894707229851523887406305979941748957534136156494113110253397893629609850816898768786454803834835655036144367202836077717599888955284976872204743472650337735125384514982326513543079945938520361767200987316697680494641731772666709543253114431212890063151769088877063547937562650455124841851660397157521354579156364826723919579514235159356279441516896917638602765403925120348925746696224024706225213416526445739296865877456352633662221025639002240010078694944321741977592640089943105153040316965764661270228388130324452909625010600714177940198202742971371403094493716286481802472108191451057590496796754481774334069923205025279642357971514888965336274208890236631370742424648855131572740967583018324921142355907929684014564087987483484870583361769303408702069550973190545707741279040935563664832572566415302890760521051872085035081943210412105517717242945691850936539934685956967519602150536700317167295663747217021660608988451904367422294858486223697245382450205733042643846164924472629548122970618674314562843428219064737747834903194425449656320209893329204250038990306632489277272147677878425224494988998695106230477273308696416682250486202196874398495965921506448271858734843917243028920833008432435686494354361668332634785342820553180072923329209003035285491726508650012266585879749489315086537087129787118453332766175139368933670267087016055313149946629177444593024874724889532130289679440247274939543060322892162139914416557727420441290813578200362977869489376832561999933512049648551222616518282443650354598438905524279960335565290000320745348465447177696482047727535448522073515661049120473693185361724720339580262992182790642743958678100731985963573217420390512330990409906805934659744440076531281753660686146507884342322425846353462089789296784628490888382371576302020146930667348210652958930229147811977594179142677472077080751632815836022264125190062378979249898895501751597631448469599597611490526510105603825216176157966074466875177525722254712726082863758657370987379519554877599970742375110378736529543052678664376603798949026886526201908197563852679566251600149209645271516777204884120362381970939063878621497037538332124178352506151779647692525685691291620696232681474660367343653625994866484529736146608788753990436346660796754061130033389845730498422457841154072194193008725217585025221392202832892691975582284602054995211320327980411377793857867194440919595105548282528686895807740333325708892035176394617681398607934953307748270862592506109969567363558693128736533426901596227797370144823143811946585028769281557492687088217326300590069741028488518183298817689337106174056385286737047415829101551495364333750099375543554092531105571307267058709470357306232308358548415136684349135263615802288916241592103939496592376365123975671981590730391442837995470253333200116469853509802891169150900656785963417038956003052810234210539260478923229167683543237611206011356708494288332597714352375867398582420813936625643585237637922831172834543155235180903819276036413021915156716113144833412027292471932465553828291542906531115850455727462782457430110406086709879940490610037959044845702746187167266019063019095443800573899503046965799637284318153044881394108043955992787315910093898970946987339987687239065805340776074265588760688255969727269011423308293010325382905791404723955491414016649985784649979014528855036115149695247728068463079416482641126917958370902685401500548070700347145409612479021564982099576330417785560014228245281496411165465509890)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641554009,236971304111765484544889438,3723878398533872666546276143711,3723878398533872686337485443680,3724023470665244109966185075297,30506576413988409151515739703448163,2416739461273719718727813075557,3733781910583005487027845075571,33207976841616005436043,16771336546733791791863159814881778714424382100,137390788881926944998404127661442994149247440425626,2828570663971066523,112486027932,101211738781,3733781915305948501027127825054,28558900489821458297997672261128864,3763492480381300689685441286817,2069153403848387370242970064074012760347298,110875087523,94768960164,696976719776339251570046730901849629299367,27747505066844585657975377033466536,3477194569871594153,77833928154670248612746537212405040129338282119988,32470107067667943396150,3723878398533872701730917684023,30506011840789485334709264214954808,30506972598331164416485742591906621,3909597323735077694,249912470448704741061580556596462392133,3050483746679072898637832459078,25962752021863400039028937999553351,17850630138011716246702509595726671,3909592900726428497,111412286290,3773395996563080669823899800403,696981372966780231897218115868670189933398,696982703574168056091517517974264265315161,162183665868291610893845926274540934009,2416716486811801264502432109440,4179440331810156906986159477634,637615174067818147227969140173877003282042797471798228,2179001770811017834515887461333,2228558062140731386156382589910,10036495151924844485931752929312022621781464044,309521907741522755330184173,3763492480381354750475570648046,13600312794523975644660281008381352673734680076618435950890555841462318891286049625084,3733781915305984529824146789375]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 3256652176624278301910910163621518980125954487530801770811548032269998601860346449997518956154716178623948761329194986567635184002514935260382115860446940201277351535043898065660975888598838844050410043518185199735186130659669641448250130521078213488454442515135130806898873697409712679660813826537843174920291413780625830717660998778474983596296235163621575476979118698041320138541937051220288999070473113545148206890062532280001982822514118672888262191163057367703960169337983195493484718023424205580500457045423968433232491543701135610657510922083266907872547672140711213664626571942994276770180915879459644878695313149203120799166756859313903405381395315735465243509258451598559767129309195655888646123998485078280810246006928672077431663509564092070003819853847503442810761053766864537994731864731114156856183163342083257383460937000572650041707874464107179805422042362891693834267499528378084207991823770625165015808735407447698693026226765570489604671742930679488861008022819884925943131542944687676634218000134702993258905087845607230922156878692729081839110273243994424022032789730916595369948553613831368978029499654529109447591574662744160469126221796428030239768148000070772184603293174801911452580981490432630533254957690856600674442068996161224438739820839163070107647076239750755355425050018525148029920250002215168987044738652288399314498862676444509215128788367972167737136955273531365241156421162262639668683665566075721632303039449067927038688391132348474396276266974558145137408359537619183808579293210504572448653975568535356502297819740914919163415310712359987248769083676868234715786784108003221017228929446080427725975809629712758041575062442043067469124167820160711842348161265658433393484356469328181388954443908107024882623127416927116309541469639281627168694026141544620419215740175899132156695909027086266320509886121874353439626268422027037341888665618653996542994053665878852728778653912558294121881152196588040078665714194518908973035018204203330115762025152538939720120206174288112628452153847067004605584456832437188492855485294684426745719209020295373919043394621351937517390263542866671621721443568645846200410265065656161343802227737384969844097453296138854669570434253553923855022568219516064375107749101854136095784063223604052481959039683338533963775082284962944021974192416840192642167000622265905918020852567363557256742929218743215325872547930617124813909369654122779822074677948284821168190322095104380540212628380085137211864426720249607270118583761319351944994538696233621955528710068547917753932440707568353427970562081317316968330043971538162683266099059770524684736336567575769873269532309159656084080359175579198918326649161876281851181210061660449320190563356962246939387009767246194574923051439636723355129196451096684258481128933453345260316070178175342671362691820364858570599305693236494094296420694584968822972146445695155622143722280)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080571636514735578580199012127511628,2972668251002508383,257530126738967899341624470,2468265072335000805,28558900489821458225924685060412675,301055737060873274921719045,3098725050708694278,114097165575,2179001770811017834512662402342,2416686261009979831326678324521,2179001770663443881926211048749,295012731510465797989471534,2179001770368223919152820294960,9501184684432953236851509859863044094067447207,3603145811899356584,4107722697297139113,236611995357473429665866564333782472106,295005647204097169408267709,92450728680177884885553004069825206714812109821427,33207976830610420045302,162183341597344095097311435444065572350,2416685052970198506357725468159]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 66869806378924347837989740555191312717725290446183005307444357905118104848211380090299266395535890794403821627229558982039495303402216661288281392160935842165439293188653103170994718530001751019998301991307780298892878413675123663886704771261387615761232470972038598627776058818029770977748504012892306313661133260275189062475335773514347074159916458145936395603610189539492587581171212411436437662849268058440374666776612578235348581071556746325994294844784556783301015089471012836271598088037751139212169156986486876600045147030159797742022900841198592947878486297327218471151122831332774438726997110956134115457230048925931667817693763234337656109098617220908699760264543916388864525255584447124816295367101855825197901446550928461608054809354251297223460962892571259765523753273118324231858957317025606353926927674488339750200110202305805530862868811715264517285606965420992018122359731471145438537035387839370609408588011543229327330003488716927452361653128880201351301235534542539502547418819957412636237567302360195932816965306764300105390170042053420582404338874726475524437822214320140690210234530007021623324251236893598123017984250471098494503379156431759279052903192136360595401015704604720120848756421992436778632971041533164780905083196982346160648548656018664424622527607021638756978392794482017432866002347842310569963279285663206707868225192711419067684521716331347241698055457785908957772626845688902256489639082768614712943997431161302633383906382302625990395249261507390413640187953135296718270389360181991705770884821469953081679861501011656284046005970386913823772726791356564110261920694945148536516901704134050147440391145973337260711943598104977256981931530978658411808871692509553164749507431724098776571135357702964512242449868897680917028422306447033198074195872984520205828125302046486941550256619388487000115143213610572492379495413254981480716609689305958778613348834747414227823928537411425888269458987822361699801837992399802281808318765358388505636132406148707529241270278595505821461208155241926981801680829642362482791168256622288776789790668989277865257750946834141676279360580107379012629707210603823703915552026005127840241707591537761407532003080687623615681710478013535009286960334318572399896020954178370813651326228504610707201832009147917162545646831768456018192202957155993349095124740283643189738240573110233059188168239597469702379920212646753824880944480901441795402998754083919553830457847523608343052216832737394446797120372388751449553706275880718638650788971192482371375090626059587127645198689166746019476065594012795230340411969655516236460039973056494415006935437232887061376524504273912216045491724053404899515124502173768502937997795347690355257488414606898609203808978884002887743946905577716735027866938513906364581792327889241242615332391835721512709622965051447561571605)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [30506893365324092436534248543589899,567352831907348,39195907608,29517817253581004346905,29517817271173190391322,324003336069786156507731483,324003336069812544786798108,30107896891158669956637,30108185121534821668382,30108185147923100735007,3711348765417248289,26861305980577678693922,31584104822205959607843,31584104822205691008548,27451601799733551109669,32173968282603196323366,32174472690159777060391,32174472690159508330024,33649960036470056162857,33650104151658132018730,4143711926126646828,43978947525521274410542,4215751927441757744,4215778316257695282,402469848454707,411265941476916,398071264024117,411266478347830,402469310535223,411265403557432,27452034198080779261497,391704363136410020340700730,391706724319651455163307579,31289353326164871091772,33650536567599693698621,33650680691583862576702,3855534333513406016,4143764709665117762,4143782303461774916,48701314078768254817862,4215848693592888904,191337842972233,472847183615562,481643276637771,468448598136396,481643813508685,472846644647502,481642737669711,32174977212080062010960,235322603574865,508035851195986,516831944218195,516832481089108,4215875087778289238,2047375332365407694500056957029581749098096,4486062474086585971,128159419940173977735010058,3763488852275532137509664200459,295012731618618168333965076,2416739460830457272853517997846,401545901518178664796789801688065134340832058677796685493072697117,2416732202847744546635873949471,899405343495980,727881529562925,10883961595050997543516239848597647362413991726,220755286114104092424835698910874808139061682663413817313976580965335077885804,101211412333,111411238766,3773395991840137655824617052016,5709469936918560072515004448829761915332368255,609134273763202,101557443197612856434628483,1808427304619965539706949640551613479142660535478651088833202613225876772205238206,25962752021863400093065536457971651,4060585995976298829747195680708,19798018802064361204413032713820103,37635699906033354151881,92082575307,4467854537908066252,20203696715578226576073568141580239,3083069339140420491049578250156674494156745776934985932221049543599692765554939876,2816342262576559026950325538641773868169812779593426277057468517065641938952558583,3289510105391498505107728305955940831623029635646442411445392805402623]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 106667397314537974556208158378013828176931660864381549115715125558821785359103677058678309924674772633093361224942516258453341340500645623480804212189691908733250026977072312029829532162737392960143641802401408426722594151163563589417875108939545007531915134357101695720557155407336430556642430378187525582362448488843043701777991763852439622192543743581550678398478516204204737320275455314312473697313837430530013184551707311150368066095998615020858043748896799013258858819075938434681229630022735390617698743019987063365103815939588019387291798658518581232229967366568481399719769416750499502031590088667502834766748284417504370223167192645463504727796381712589047548102782724416212645510603706831105312316533359377086542166660010523175879404791334668598117755664714269228654036077588096623658225009090219669098894146320038511465685991316834389434455127573955051873322383661724493603613720208616308304797101288425618822398601876998218972587554911025767436284024255999333205633249921392347424389808059124389400769514967157376154190301943715611218657362175018673273760209365368911884752873843175699238599358864845527363743275928743240227175298825354545367197404294836077337770706144876590228101716529921953229152181564861062347588430248747644871352967737207534042033085860006376593207477369500904432318216212844113845351782400720577253459113910115564082031600716950515822191230434809943022411961071405117431777511322396139349067126331842972937209700934853934669305041572820549016224788526406250394417244790163977361997439389319472982193926637337726592025373393296884139002561216158033358463082338568816232024224435180036155718009462294582008424243215196788824757313197339304039774367434406606868943980211317702222095142193072444337203882384240517283999547814522296947934710023402238943965930582557862327763834035567356751540661307891848963286072826429500726483437409256079998516752262817393812975345579018679024803562409113663489308546075233347387487635495655105404128524418902954608115862032581586479334956484149741445412653375976863731586654317550701953960876670517759217334614409198727017673165897207348063095122988299812669749861327065114536569285906248508641908251177652518175106083403407290160709592642966889764461931861206536515485644590563295622017538080425174058864171810526322405097358623688426131768741822471920873261836599282396145400540813249402169937720530862367205818731760884240419991608507162073804028829235065490826998780297494690063298432841527610838112234897581332744802483416119743847851568762940259879622962536602526191103735063519467308773846382020755132359564975363593903086065939640794365345026076203684206145674800966549740224692109004480573115457110997394820647753099404214724574344556873737255918063424923240577310709107124858252790805326500709378395472325740434200479434321338116658008634983823397978801353274382172356816149968384583451151081500540430842634224934552685436348658036907572436460805317037199637129564277514548510742423447892901348386792885728849743767411887129081294407100507212624717818150378781434510016706885741938170427474191494063118337330392)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [32027385062549857802313,2416692306082340262381890443338,2466271571725911845520245135435,2466271564641497293737410828422,20771713129250330392972684065052810,4139811735620833014505708591243,4169522296563682141103287572620,2525698738683375951245570021519,301058098604371898172446864,2535609513438380746304740890769,301058541002038669656856723,3763492480381030438512956446874,459410703171527897864083612,3763492480381300654490598873245,393640733710568,26417989447521752488169,1181601951116881242089172329829217628231921,49016833681418294042576880088875138469338079953306314332051743,2416744296976998177242364418336,2416750341606096250388237949217,30506893365320402961618717065877803,19554352559233979247999911381571885,36011990053599193241904,547623098325297,218002235469401622465695805461166823730,3981650504696469922,275160580959274943604685319674409392548,220755286114104095638809867143469794866233060201914886817362518311736247982584,295005647258146966304594425,295005647150023187554441722,19797493833268793159431188872239612,2416657242362676021826424740349,251482546378110312668207614,2535609513437948295185249835519]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 550582274760466427040586525829025513307295404582796847621429771973234249902268767059216922075968722912726242114039337742757526914173963050525959161156457642822095541259148890540706403846473685981071417198397031857033960024981852484221233117239060928309123813868907098853230398863041226999099492563702286288683891824922696676043994148895093829794888621630930758954228284510057693459675888760396796026324793521119475628599284651982808352281657287605388481028756592578494715086629452356197508415991372699400780490508436431880004764576725793996475758494280118433475477584754632414838521521462260599046075145119493150431421706003246938871184843529418757107094782927234888682320800410096454804202235860711830682696633684149567428441172835795782417780577411734829827731584192735928087784022694005911274916318125781236473694462370118196255281773291245135776267219831564484964099940133564801320804375169120463020193498786811425760479592505167836570012334614984489358758802829582888156396476306845997467621975273811268862554291929514157545631745696497561826667083928455280747574671671791305471981468914012891094016828089956686820303373913563925460655540645373907245125891698614870492923767753052437579156399972669475210027542170221368176789026017438647614411862547716910681076682415704651732715359896192947918785010975561550681460284117141650758342323008101727543786367256630188969139494221954843453023772490740265922466961184400722673469140334300502878444704191795977062776749871262106953693223141817308715991409947372363003813496902753206841920214104299298491445186277176123900992246475878697809615400896728892863720797554270766713632811272753177607971655688575066161932757402672251592943725433387643514442614499946757753960284349373161280714877225879974613514004325677757513993028721183000597691594789661748684538396486379991477866200643727860275618717158520794378401248586863695319868961291726054057926644158650231051407252760273988587873441251534107374784330163491960320994613880689075107703542821787268896016785311031068024195565226781743427155544073900695891579602144963505287954627778620650954025590099892825283221785286367068266737293256837588347591870662104081976359145583746882764351331004415009334311928804250784678364145204324560831817370507089790622041808171668712195869662582946206117880533653951458230552733624599638953603339179336905019636698109368234191229008281240385633677450388396256180680223535705933201735190032189233214113131270037997093900566153905153646376607843108795378442394598244400528944099753405739524742316107555798424820966285299821717002169224642822879161986892561152619229882066055255504634827610889304139517977629624530672318365053239578013616172898434907915558416042999523003213917782582223553721444928562955992683985430772579559191454326123198595794999071694967830470750729602324894338489742840008259584656290411259866375544721514472465153480492369780078196731332971827174708)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [272039746142385536235870722,113023687171,3496097431305398786334775843332,468448596138501,2416716486811801317281138252296,2416686261453242209024809802249,278080538119499985328544267,2386998669362771676685198957068,70524635696044376831612986040410411586435039402527,98526665323,2178983636923723615076922235501,228512513029489593291676272,2416681425749873643331191478902,1388496958548881500465190639003944322734714,5983500205251256596994248057724015926432799008462326602463,2069121502376488532262019579972065099389676,1181601951116881242091386101238852461435636,101553901350693110162791165,13737890662200313272906749523541115590641064702,3723878398533872666537954482943,733411126521987719570601037040784512413757382213114661,2259616495039457495967058600247224975498037,22717170371063667404800010553137981,309522645683396082896182078,6008103948468123398722363695438106725693248288907566652369,4233764126655847378,343781288717165463126053376831361693386143221875667358142728405790302216002554,5069055843757297484429056291849910924952406776419695443021756495961086,2476167837747515523380887231487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 711182366390201599790311634792055231736274208498254619714233382779754480046139795694670955907848236252592600998950207591341456002500391282497383370086586405064909858972998722992781459522685321265426041809507688843830343613192807850871811948507960221939791976816650878880606822467684139688043620563458780646437575847473718185256584722242986089285999199631676548086872869806098992868584663379403149808116706782677206233388196379880124916978201312344343218447769870741136971302260276075267020814088395921316570899496118032399936586645046716454394548703161346744819576311529837771466495674607514672017874955398481675178959754306187854184824265831837716450879242661642786288090448228732593871006696789108005058905769616924820791870962713627065234815395550529656907916084506061190326634592987636005782063709136899070825996302812163485707749359461584077224838513699210674288218733549491544230090653316641656326012435050166126277485089411142385136600288253638006609602084885926619438280632034187672452487737359408024063703756143900482315305529166315761414464522817542093947484585851583072501066663201094337448300872092232642444328786871604022305568666256068100243085596988433509202188284438694080841720961673061665902418170026302674248338484719552472047858493282396047531927251347134437729812925821571079260416825936523649549119556805225125191102966708020764404298136272569860326116217111165662234588518576147186225012804605225916761871993694660753816857404815370602616141412461536739506780682031685733109150443513847447877364734257815323556108617859604036588944228014044927755395383778503957549715771101034555646539040079842937410792027349916952740850185727841063148734504286031713502419436950434109329767815049582309971422713067934579379340743372146509275277268929895443888320213931485368018804136730512930682471023550845175736402537046866287642978342631885102676082903087631270035439428523836257326346191513121672633486823537115820832737923450327354211442211200847542824117777349029552833451970059861297981890882048736875133460627473336141481528575745365975418931565436854512442961961507855347313628035187965740735305552258602270252685028832808962544693947611043442520876729440863427679605275195337227379845522076182085688316145085985848718217796949086027557195454823441478210062140997773788976530864849826767747890143745059281131348556681016435578446179258039388925399747711944207159530051993287023772292354945226833309795667555627518432221542188839868298661977490172493880363257071663535924633216548834981716391868466624252088706337417590404346139967490834774628243918214054081854877356758668119984859455646681321483428012036206258356177670264123356250080947138036324960810723282472706929803707360974389399859478774442294606227252708770066072055956028876911714174626576450154344915905556357877047831984042424901020339442864136533362915959585226222691934748790846318448530)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [637613710826493963261263729208873585241475457543707835,297428516934245611226209468,295010370129103360006692046,3733781915305984529824146791631,362053791946310293114184144400091058967627254085663794228573117671,20771713134087215127826616226356456,166173703189637101787670385428721016044,309521907705489559727774957,20690533973234595540424794495196410,396610794333890454909751182697417842597315752923015335197934755068,2535609509748563508814213520637,2864634651268160766,3302943991540140998290880592751589601956037983725735278931807620439299,114634300676,309522350427347328759078161,220755286208491882551409718487732332653322450254032668354593754911420438420791,220755286208496827100066154518008991270877921377973290269575861899609331866972,121361502017395757624436182876582380725653854577843737340171549101699656018714437441691038,115168026015,101209382304,8244569160181971010159260351596865668261833526526541454555507972856320378993229093074037767282124,114632465869,309517775202462680950513102,2178983636923723615076922236368,220755286208493536090951512105924681332512806676963324797844594739882634649081,152372518986986250861157029817546456828239507758591]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 19555503665543946019851160148441635856248469183309265527639346631499111545832825715907946825130192995002028805169397000080487135563582665119259498681664417522762318965175251423236162236235862259837863160361302660241608733551618058817029156401657106735844604700062126885399787634952878279888327943623764096306066683984358882673188235971256800239397631529669410893088303181478378530567294806375921799944241779368637487067578872418710645963614429856436980168691789734919845955933086111696904975667653914821893534974268770705502821059238127716058670791076248983767196282323773989656591285594638706268289592488613885100548246475873457077528048966087276423239430131292288636348969087936125053765491529773788633317343314592514382326237006026152041989608805115316771476462084606800777243685487092613974718878965826025552128098377939117733375880604808297693705330627655690076018336081480097671662453286468811659632509459065784841324403428394078334718362698490204595643943219834093295977068673881387094720168196844325851932249955353100508175203752384692540286355597515773430392037125958281311152905573636207039912507529568854878933372677769874405236370709918829228927875364981285724678679746450524177013678419239011172598387084272946229964157954489856491907658927760996407391168573755646329231442981880485228147223744926860549986270201808939234845292181396947870818732531857069631748536540971173640310254735675940649457520468160855874768685694204768546007981127817213704965093394352912360137596277559949150679193207915790529248793524988522055273539278712660055042088346439075683751616389824234225709644696124851136196646420743078494377451420367980410878949926053832073121981289752007871920992870587420126078287329290560817872058738821063373366247522893347938401345589278208137736720893785432494000009237560133010555360398677850446103421195238153038315358829978583637382202857963753087240253853882081639714819319066007607005045918775412602860287583073559978514037293766312157196127610178285203144123230179414656467529484493671781626333856037032326708208727982013834023686017267798416495443014886469216445975273395773605192505832496002829757282816502591684961802625471980396649808385355130745302707665803477364863112869277674585252070353417064226933808257017112069829959466365088533695435942516164340086422878024251609608955327174740129141679732813321298497969795748260048554154515954441827433163785710486743601830254716355799343422272536998190598897925049478390841788768834633486112616258858691699245099800773519913509372355050048831920775063289258871270548198205848031527191875084322600323042597873700507917629843511106928776708962938672893744561990079887608239672601432732087741620657342966075249386839123363561152683432780923995656338014367033882180516788311064989674253835330002499050508096615338873396)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [2535609512109710710468713061984,37783526058004213341794,85080409416844732296273599627350253159,112486948585,3733781919438559667069225148139,212696033321576718561003085986099109618,2525698738978848183778019122933,75531384962498129181355072063979795619582669048610158486363900,5909940410886059517140355620749613297500472167575901577044,26616099862829574374350941633048937308295949718665893721693636865885871981,170161711675713076072135289223885758324,33588908374265346747397268000874360,3050507925195465184623451053945,152738340438469467284614626496440655161901146316672,15255386704402389134323853353212505493435359110,20771415992205140432098727211343766,257529684179334276776271769,3249024104633591895738969166382737588259592499297419814962789355757532,1043087760153290758866367662039445572059964663559157571548106518642999711119666998948168605695]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 3531080241696442679562052925584915317811700062139274084323222521239778207275266022378828972514415427788750501890182750961929278818172319354415347272704432325602419039017451436700854566799924617200061186879864976606656533956669289197303471627609054015043184660146257486035455303865577007169078677870246351131645783331014944172121555581176212318648034769928830876782895702779376215398669020155896259544153065282399277688233422625838637435969735438914161686932532254758713495973926514179818255066740021983958041389156088561440929885793669334089626410712676918749569414308810376267130071562810872899807131033553351254322469343072847426414050708097884389581808560844481049140345691344144410728140519716320342204668649732639938151836363667224910832273409865727987681411379451367184729773868133556967953026266496521225316791181264360125472315417971094935268298580147944228557932041410403625950452402328555278750963189669335568560861228822835065098066940380300504205201491613927731091761162049848798519102799075117904701227841522435217671471757007869979752397325921531723849043057294757187020140918247056377957614005084056775028651392603588211896064506101389303529563665714961666128954984886489136135042671757970879144205736421996236791878848046624288966747922034996592142132959668464158166147242697616058713211061118157521113688476553432219199609568842583269121149199094552100659698174696046832123143963981106428609083511171514207678953569254117741482071653618310384613816701402690617619286446713604312676982908530581348440308486360856303739669882990879741245439879943578808938220570853429777909659006359350854002402736467054371117053359207826485067424778297729152156867355747825328907279996866293300611350855299256192435184953180953990039071135659143096167136176569795921630118335486626771034009963252874252072789706290189270467729095438443141765254587349861268595956553181065285358057670852625574445576952872413200169423195813154385974863912193627255664195009923573673891975999090065149959421953349417091087159342267984894172742185778582081375582531137879160430045741247462433674610288516311169996299340254174377734561242186467671236062269357162532354970894849954260271524020822533426083773177005557958332290949749534909043671049721893184183771531587301671654989800492186429107748475654444050063119247925167216003059636710800098179684486382822604827072434158026905716563974946999180383945215036782760566020106305690408190047921265429224399489389100991904320304033334200726557380361691628770617587504208134296267398328402634938797153414372326086003112997687072985762018759479469779315980707144097220895607852028303463277349685420381969245678354811095939084496045121250975774619795196174463181575731828863486900469243819226948630916154618362442958605250304708150562492803454589580486970253101371956)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [101211873327,3535711512562530955135843835952,20771693319789193640304440762835145,2535592584787088904005767176415,261155133526665655663468768,2535592583753909079911220322600,237277583079404843588110059891242180910,113021460783,102284042544,696981373615926288814909220071280999538998,309522350427347328489660727,2047375331797450693488095628601432407679367,2416724951801295813707712209290,111949291915,721428272099555916540138197916695162923458791001432519,696978713942792046971073328147257774088648,275167477691614204853775309866681639376,60156504566057015608941344825121049729529217808885332399701483315589067600404365066365935401113362916,71513966304028543440936034630053707886954468553264746049741292,322977879465916570660224428341449989205324740459866763107817557371046219358719]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 3052888669595892287856660726960449198995346760643610341339967559109099860139962382044423049554290756306457582011621236795137157997903399728055969878318770372003733561434435499854795107842758478637674160870445405852190156379590970954991050302332110519838517444889702769339074512740615409945422608714893953865660644103784977013420688515878718116089991524558956092126650451577442461322045370121807824125984735488352280035785296736317812182891400512925835579975986747379866606256616823439746256414978215220443239717048912055772489830092488866707174445486967995187530760598509303225283642634506601511774892686017929889422125055699820716911712090284663598784812412449577792739884422284063982713635242929710572283299786906484128572887821161694152675421424194237309770118851679025435449420355243944587687244776217636982265270986171689489300392865061399855793037771322965394221969820882125464109263675714068917446082136975602708796082554682816305950007041023187002455822122981393002981175493097352803267139798363771048349272413809990230567477847002534878393009393340279737760764825111279544307110400827128191374415318938857557194734545227947428728273126103134287316820344365778577481692138691085361344090698364570241489306331746570561975555876438641818039789153606879062463715746925139728523553258066689824144899787706105931119646668630832883255181393412884160259227348404946787713763103006915590190130856386163765895796007456487826430367464936445591743772809260398121759207679814444227547300305470296649239658462982642241119290979884153997888354329610306029571468222212228366299620294719224205822532155907493917105331587976053170835170252252309376260677283425828359347543698465252504815617819584908127168147885811872944663777759666394864256136834112989432938345116392565272613933261143168371646053404820117105167502208898244577311898822082237197838415433245495157984659067709477997122632450346549548434151014382716188629130701174430305069889921243326421383071288257761436400431635321621311433672886794457506710634629712139472026177656597991733470118785435737739549005765714178079782134324536692033883482606813376250911318183002752640674379887004986041038307870935023404519221823559117099773916864083483031040347939262251209450434779476508957285062039773420445330703948334377395749720977908395560830987071843578810534284200060127231590816646395495594591407969456976150791512566924944339841106141788439904621828593959249940664133006782294834476325410711270923630627224922143345954689145304528256821101958967858116414890548261869015130656108029178575841025313407800559681344790298074138313505151240648851420286827347490580646257218410219233382485639111875887862361770301762442864595222725118469788064921464468306355201666958996865690078156195650954915846677179381054420505299090020508027760875960613566744440072917515728)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [167502200840368185860295686196086317747,2900663432448320181,167502200840368185860079440819627008697,3486301506421700763510507578174,77831965416825008181882402584785477919477629854631,2265066331201468635775925357403515424580525,3621230587740169134,17525992690126003298043480203371441,28558900489821458297982288225346482,302259202013680962824381363,276497354882991776827773583994766992314,308312096280054001072415677,33650194232446772454334,25256333557667324917555139059313283083424462455173598239011476307409899855561751667711]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 13438920355989906855511764590637620657855435741357188523024063041237555527659035110662315697470026863689486712065274727887652042855728287304479310270447750046719597352450023446293710892461896858663628696919452832122192944700374161387354155177420497264692319607869810709181708159851981574605901885292503765009702476564112009303747464859522133863438513383180584781809844235632817751268744690426450014221625143565330038376228666562130476071559737392765398634119388380513010552289437238401112401918706071028523056278146570148182515732376508559838775811731287657202379111055414610659008410424012772827886430476225837634560535960121198981054189344969813761476823816816043112614600553921616985848919595951607716002484556713605374300296499943237504269467806971180264695520379583157041607499585536397530321266602102762926197673753964483663374556670340227519733831224738840750006270723861848391124292924642417953131504414520985722169291741389547498809125865748063370118865082374591793093282659439899630716788008839861129562561799546774954859333557272090889956501676473389096233488133238141918750896453763153853701323605367475611857121388628312111826457088180454147984696757537770102879532909318766612763962498957233709588003200724275034076621198398700399365128199869509144775164997478588817279748671636308128462065852153184164285579874036150675248495629927978469760635981528742053363128855059834991633670586226840292322201854880072277149834279892395490967876550127973788353176473999592868478914004184838353256030604024615692060965197437459784357211155486933682862726326579736257339896692316121758326191572183720584482738038288624065055493236993900622268305555229806037383491463527617886637495421841237434876016712735858253655737546230554742840749106463997442980904590861467199907395866287720029576900600509288174428633318041426157730328066848932943081321205230935626525087857359658420771029502506754404171631167961010934678423807057910355206118901082393634792109953190030117961235849300193475670697159055054509910201665319758448625311956328746546201189400487847776611459638268773519644235298896535810172802556407129966415122977848952737613879670728300543518675076613469664398619322966941514451697932238286333481538276856416401475200924200181296033842530864915599955311678826513366552590942938705623554213645906376725984005680318843503073308557283146324986665273260599525830859944780403315339887547751788305983376690706221249105235223332185447355593841564465183495403317517007698837371831857114486705894616603725775935243124420866897015227318420615379509532469183501860968401056032341681105463823438895493615600745506072252862256515556693911987650417324351638952532627291493582409376694841361994402149881128986437682293986424996946845752270674193814785637134693905779862693190993948458266931660572)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [2139403405146746744934171714566,45941421001217350274090710968386801791251261525645883151008177458098873467,27585552831790244359244673040819330,3621230590160053379,31732021037371931010180,2139420336602033732033748542598,36750112053307322606728,295011697808224134318662793,2179001774795568617424694125706,37767629745695074988313591307720406526740147910602085753824401,30506001942105612290022095569298578,28272909954656745228777516976565249631135133162927964327305196381428393114,113022510235,91545838748,309522645737434884141360285,3909566521305736350,3909566521306522783,94768899232,309522350517476503427228833,4558164037853521058,20528274693979708235415442967012517,115169993895,111948768424,101211350185,309521021829358088429118634,261157642067684695001965745,111946933426,279293744178296237845062836,2505885650621626557101383460022,111947719864,115708044473,116243080378,543216461882555,268413411711560621195207869,305890702523649436389352638,413470488450011326327760065,4169536812676609585301170169027,1007356113633579989809043786478882615469256,538817878435017,2139414284149948771611616126157,309522645665377284733543630,538809288500431,152736556182827011896477696010168569419336030364880,3367343204000553657863777166546,4053725690921362643,525612734588117,2139419128709628192471013139674,3733769825604958437173826888923,2828601454055204061,26043881727981985266321210938631398,393664624469223,3367337155829644656380692014312,372358007887384040822154474,411048357058066173695501548,2047372673909416101696358834950747172676847,308313424607778891958723826,2228549600396134266506838975738,115170387195,3981650504697390332,3723869932510838033847187842302,116241900799,4053699299419366656,646599390632283280168765286973482695975708757807047954,309521760131528172884665619,547622561391896,85078462236202976420017857306657695001,30505942512520507606339600282035482,4053730104537195809,388074043542374220093334818,2525703575124884535462131934499,36601799413621196596517,261159709220025824889742630,295009779743183624014013735,102285092136,3377255188124370147898277373225,116241769770,3377206820907361338047855207724,37340551996459176797486,308309292032646041167406384,393664624665905,20771713123204816301605542233122099,696978714916476474264982386933970236351799,4110115690790947402684741461305,327668424647995,111409931580,309522350427347328490186045,305885979526554850129716542,2535602258555117275268959970623,3763492480381246631094869960000,3763488851832684163550658045249,3723874771756413820453822178629,2535602259293131199588933608774,658851137543780115003681457103326474282324,3525793482629349026009961342293,116242687318,301054408678979835053253976,113020544345,20284875799048671740443613452084588,308313424553731295431009646,2505891698054791874441326798191,115168159088,3188933404172625265,2535602259293131225977212675442,2466273990020489103136084239731,3733733552221550857218802984308,696978715159736631650144885105955707692405,295010370147111160102135169,2505891698350282099383929152898,35569466286038946719108,2188929472002876404135522215302,114094941575,102283781512,3050430546416612128104173413770,25963187852927376764284967647618443,28558890615315806443604149726619020,4323598591941191053,15254194488525728526929091183093135,18256347678913287934654244387071378,1125508632103991030462686182256869025419969172814439831,37783417958417406109081,4159633288820155353187686032794,301056917436033109177443739,4630248034129552797,4125695326173930918,3367302095947641991225313732007,3242734684593890730,3723878398533872664338930378157,3723982367187467326339911820718,22717170371062338806881139238249903,3260977809439729072,658865094681134689894542967947734140200371,455778612383807453159630260,309521760131561166825891254,115708175799,2476164204180790063686679864760,2060181287704392399250813887931,558584391509436,3763492480381354750471275685309,229723652836803212342011326,3724005336778040008708385940927,2466248598445701970702373594560,1350402613336522243860871153350863326160322,76513322435,538817876075972,4630261234711537093,3405119383649789382,14686049306118177408229581032957384,3050435380791725033106872870345,85080409288097755299539031581388318155,696978713618332922894503631152354712757708,3387150241382492785279350121933,4486062470865823182,551988664083920,3387186512698874105117072893393,170161874024146978508079233787874289114,3405132584231773659,34399838300349620723728113476445663,272040189260608449105831392,301054408372735060392060385,3367340786149004507199608333794,2047364698541441415170712255066095569479139,205376111140952779020607747143664018921,35274390528624593085930,4323721752277722603,85080409565408419409273415886410098156,3723878398533872664343494796781,137391190420599654524171460926016194129685206803954,3723869935315049426208776005108,2525669720331436369244125242869,28558900489821458297999871284520438,276875892503038181134444023,11062394778565036960462012813493161023825815039]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 89489046044672802634879875622908169793582516195278366210623614350400111851627236819855783316221843235641810031483157735211432460572226424257265234733038285942167168039133898628997489299898665655229426327865860925279961211652700095520057594582652415417978832114811429439518376774491522018210939457321295624961633965394280668071564019049908411417916933151257329271634379748952232865565813076864391348904226387172387265150747529315417677154354313320829699046948807302274392124139541261244494197493087630416975216764097823012301882960654003948257518832908072843754310665222393264838074958220750389284364840087412197822447370577645910037124381745081953187821593098569279664490979103202498034204900763740227731682541165859316704477103929709230214182708099304651389609535016769464826363247589326313048724122535008761841091916703650322850022366596612016219367205850414013731207400167491771254238987406730792493341136672458157403179576072655189629511133925375198638576647236969248982142776414841708382965192113947990561051153695325613110622874504434009242111470953405397233229795482815193768996536039149199539585398654914074272313099300412484724157240525292642737580410158828827558481221838674052169569086526439318462254928892642496591177263787943292279211759078001340587553256293567753233280097794126293449068088707681761823965706690853605901025012754249335610344100005717538097465925657690806781969858416362404571929109922148340952043568115712995117177510529275710558351930495113386981624487399025514186722226366238564279111777502007554043381410709700938916721128396294610160827479885098827139181366296823823096103209063303981494428299055654637172422761400794888371030550908705447643170571639460122573018837578858484032668074590733565252987935870444844551882513599180987039944169144901836916610334224596161348176362569848989509027404577762129715309169692193514415491667590880435391198052261362612499305554978499105911652430602980675856547299488416547540459696573341782806370336280612645930299392815275389613206587387295170562947723587868454597959355559678846647433902333467235177223425892514261906029752466768674312594514357460787727733542575797966432235413478546502646534462621184422610822169233293735204741185028308565189679691215846984864316883656624762557943627197857893726176412416574643326817974028187492328990983671368702834343814645077142352000093802896372974023306258390839678889113986587465197576306296753310457980775582591385286427050101485183249811208856584896510196351937433390413150379975678981169086151655674463156674315572258125449715284105857064710062065510661800355290070961641350750589075184073912216536629111874718891072253560057889208580646415294226993009148766345210046537579760764493204226823642553699336193254667844186189394973355889474345867126092612928634708691947239364430609292997000893947193827021512482922460543699556690064135653007055776237561632647861224966323827893146411558450586257517101041116018892378173359423393897295851530937863297571164927011274723679955583710600922827659411586643766856696389491879941853445865053854118514100817489882455809275730183106782135717364225250079469828317490405399177232398370683279952353358466615364172074113124595738991818204972387621330419987935563313460872530954044338364343036620567804481612007025428950311878933309379012677074858786410663930355354819861867119485638187437618379272327644334743966845669856162145806992977946785316267820244209645588281118413210291892)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [298640689741153570307319296,272040188053505202720515589,261158970233148043407828486,168166652311554913960624999589125203467,464033369695756,10385792148216774912810595511838223,3405119387944756752,32470161110855148250641,3367343204000643734258934490643,301058541290275644221695509,33945288105427861022231,3525793482629348993020049106456,1938453072505084509250413354152988680791577,305894982708768070848751130,3060342538067312797524101572123,464033369761309,227301668694507496554767902,305890112173789270858409503,253902021276796855387792928,2228553227175755047148752348706,308309292032635029942904355,2505885651211994240328923129385,261159413819881673613485611,2047288275071379202564536148503400390862384,2828601454055204401,213350911158652800849216742856032134714,631625224633317973171051116414000811091516,4630248007016654397,29517763210385475905086,301049833021617679476106815,301050276302176912354682433,80427705743798627776626941007800313410,45677323447882897803023700617724596927443283355232,4630230441943574113,4119922483903759815498524796514,3763492480381300654496773187171,15745023091536398202709564798879574753651926634,2525669720921750189614031709803,1377625204962054981138424988636404317824626,3981527350535792245,146892432085930503468685570847589279360,199041508562257062501523934227715949417167869558231553539105213598787747653269,94768244374,541818489569212424795082836063683639720634992314558118,80757600544266084901756893431337685036722810922670,253897593932113977211168431,85080734143377154207030551772196120242,277818063068330149456789276096889235125,305894244658814945802495671,2535592586410618537690994747064,3733767402735228284338795325114,276875892503018377040209596,2069121502376488532259658396730630276261565,189425375231147869802389764286326646467,696978714916545807370400921198742957762246,10223433859156518355135774653359816,3723878398533908695342758241993,308313424697861878548539082,2535607095586705494855033202380,4594091676042864333,309521317409670403855230670,2069142770024421090913625362110526580729551,275160580959274943605189786606227826385,1170677028085536417465327225295806397327069,3367456857047807555323187472100,85080734133502650473727616095751120615,27666474501114692461457323891500783,3369037809536083696,2179001774795568617424693634801,9817686608908242480069699531581174,20528274693987530789730627412207354,295011108088938316237154044,309518217924320462598317822,170161711527160271948743985524848076545,3909592909584803586,37340479921228655142661,4125765703511385862,3050430545678742395942117091081,18555608517424745722449924143454641839319852816,2047284952002013639084030076255025559807769,32470161148255189772059,3783433712218764044866279122716,37783490024808610932510,4053593749522491167,4053593714894317344,4486128434318419746,3763492480381300687475947513636,30830500685096632955806379701872422,295011108088938300935808812,16771407327461332594139393022149968706108172085,16771407327461332594139391546356399613815596860,18466323858228413650384898394171765031155410767,33798488866542830004053,16771385549389606205713556529441638531110545240,500530266653338143456896858,137392037848919196018428872005521506458925913646941,33798524890939925079902,10385831803406527768505412305594215,10884026937243248534600095947478644943449499497,1531964954885699985209929252203808739072014000372534729104580316327143030758230432928774629294,10884026937243248534613395312752691284942170032,19960208737324494452344765805176755,9318321265368873911149021615724841558600435135439221630909,2387020436816935488611519834047,1778770054990900507871019696688504054746972584706619240572372876989848738259412941,1778770054990900573696223719976890860684816066323907842713525918117366432811591656,257530865419563517665388533,291385068013400438760286201,8544974931177215039137302333134474757318437241659823872587790793212126012127042848679431261530111]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 244103192910320579004592425535727251710107833306113586000990621625747402386724317176047177931448335974144168355600587032468861050679061759836980828965299941889302283579633945083221678392175545282451735423933128810681917826274744491161114281610456714463739353185244204668587893237526589466744638208838222839990117824337496037119162725845300458959838153222765017365176947688895647941326769151346440946063348008776482967582736208237269787064662445452223934730447690228358751828125106800234479634743393318746239650078128606454385398751872835757764942205425378321472040126357062036501625707839564197955662228426800941346665566723220446108424245742934428059544599316496690034521063816871651719105431228676951368740447696894961794718861160955571251736642485665622776899326336309849782171922830369572959287460706138198143312144342529840655354250725638552994992652214654873045319075075736328276924695005587367309919626073815650063993649002511594413709291656413676086143287182457692658180261315002390848269791856282053902445823358399271112653394064399769601598941679820421530791126278170836742427835038613734070743973903198605934116937450874330708110046223939637766164760205662697883542364891050779602237327163867188515326747715130866090015311397998079276220659610974599959557608035329679490374668729233556037513561292474711939775673597096770317705403118641448985328774075663448528717223531580555849548148954391950454698414986334603285158482413926407478147212632463234236149908278578161022246332027437079602284254592094175149060478089127307399398055289118798144919247301111505489880331321653352258845757190724692422174102912123486519868568819588412138851522916176870897914773170917451820350103424841937956963175478889341794105073072628815020987056322444351537591789184152749450591507658725205791793367173684945146520472079624177114222492599175406050096162122180438171638605078129446998720571659466039713297383109071858937042014845365751913298020862799977201906656545903209281089427542188851411358121250430051022653078494505852381199500614510778419451044526026670184328055482743338140467818736830039580953469102663270884600696477814209046740297062911067056852539666179598797207131800390234473502701138625790198572189367988081237653328629361769980193919765938663813116428431776161651807205713430703699598876092076103007489696497760570057772364508381815231484827545894726576528196601708577299071228878558007711194521429770050304329619807394983921319969883718399021318738252771868910378358024243407292276601965776415127588404788564646246783749752015036243812320031433394602258147587397428606816073369320222733860981620826503568294340575291341104384638385505728859352231908174435118592013675027951553402757637398248325764704755937768204023292171348534060228107292835533375959232580650485911516315655232277764280186370565233523337113012864401622188880390151626202165556364436496129628807507780724436953198888904251698117207405466669807810555453859974117054570519445985556971608646073279530318503802019532425290140949865437943779750468089274796331193637414511557995017442394465745475988461098219431579489958533603318756534653396774848575440790)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [199393368086580535796344335724540635178,2047223800130499298846135365848633000634412,2535609509748473419240485955630,3367337155829698741366789122095,2535609509748473419229479872561,37635573774458804381747,1393966072005891313583303992896390014183480,37635663831053085714489,20771713134087215055784415351220284,27747505066844585657975377033472061,302259497341747723753039934,37340551996411657496666,301058541002001273374517368,3179184777706134175467579648121,35274444571820121532538,58490900147502390790198005455852808317,3723869934872273547238477408394,3367308141019678125708655863955,114096777364,2436534410725430145578361464981,28558890615315806443604134425569431,105503631512,168166571379957879760149862661282048154,472846642587803,225993748123297664182642430146966595742,4269801720039975072,4558164054496520353,23041728506159402222755218484406434,4486062439458416803,15165900697084577683212991300057834766845225128,4209277832177764939280869238954,22717170354137377278219939782109357,22717893329258782513452153697872049,696978715322035523773821349377396588554421,115706865846,3152895787706755257,112546777481662147083346864021991273999884108835005,84415795329816962539971963397509621953,302259497341747719458072770,58441194949686898075845,512428528085192,17526121502389274152722544131090633,163513948826715592325604758328233830606,2535609513438380744113234323666,35274372424054317787347,35274372443847674570964,18466410986466946747482953167751821452758362332,28558900489821458297999880411326685,5397422866262004092265109251983708565042505950,696973397598874832533676277728827463968992,696973397598874853085415211177519138515170,85080409446566175637804836508893456611,4594223630059448549,93547390327539894691097195175040338261667124062438,27747218134252147845352,3387150244924393752633693907178,308311653612226236653709547,19797890041791246993900453969012974,2047288275395967057894539212131096501954811,3723995678507222218809292892417,3723877190198438995841274095874,261155133526670056931207429,3733781919438559667073520118024,673537788052867418446487827315413552198668100479101200,85080409416835059856608916077070035217,2535609513438380717723344644373,249914742197525363140272459833973418276,29856974738307892383735692444313893,296222099457449857416767786,18256278286563715567167150199843117,162847711562510269136046826814946322755,221658145058593640961147347281169412686557318973306779115156966917314235738533,16771494445728790800934387925812073243759389095,102808961806948063927874622671458544991998979351296552932105106236897007651389181293472818942762428927]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1526726741352510171510629788351401254128314382550216626335923700367473044043766556556196862458977436462735154034016555514872624983342349338944025557563990796904157793075158797836259947249975165548482212545106748606126411090269343849866453479570130908605784123668597977493943154383002205789016688344447140184304338777336872047212205148196395259549406307168664891804690254750619985045636753532041319224527858124597942030004027322155166308972949077416566357341854264555972144372466534925925030291473817017209264285656390104928151143210263467952508838742858590087148692271831769615162407816827469766665739668697459431916748162812041552369511717241360564749229562253220069200823768309912720309910411924779436050164229885143058203796578787804592259842985810025730552225996479612535539108340756854423237899237318084943371019899832452738817454584608381117518797399452628957708900969281061985674988098974280104169527199346011620174383978973221152000459636976084124344487417860486418494898121886240801146457162025422150184107949837953615172735349023179101969205242652812527219779954596486148479043741860307700215205317139152920848970508773696908870111405042403932340955794152795715851274437495938847373770050445421727177170933185442556604071763664944006524405826197995936534731214224575956195242839336324888874105292833706366439690742172519647201250862909621690641509818534494051582984655270134294248268225852286105624806865963841909682567495632750140895556779714328240278777787274113045588910925053307065058980847895801007147022285562959357806174709035878728944515835463275454567795834343696809733177069550354785882076726300358711296332404519794893874444450988795387481580001266340094164736611099557068129237275651294038190726374166949258161940037009348641084853836485640618492252983634153962730354439927274025134953732672136017088223816711086110729306147064630233320608362500723955812023833115833052318205852365537529495099094528147152594463001715125958319733880852488798216497779471827280815683527073485627975491831675320364008728859761381243539413775072375881444171451110706136960990250296854239852203563112180634868867689988330383316606928488010707521629002369604668533000539874519115838225598751175801580983704078966022283325804161462871471514052124710520553855833835467614514707807731744918212735600469650754455537829205280933340177367714108791057535994814563538090846118628725973229507427455541984558308535447333774515565659175456572890779422918939443881032150954540817289259451683179848649407387061334237319562232568388746107141462874471500422996326581740983662253941108606795491500960598575125847261671766828513671146187571623709273321308180308130185273651794549779212681759650113531175480029239772229960673042789498811283189266385680949109938293705547091990662620904467798242147947868219767153504582420060047794991829876229084969550527502582862319640208310678667003633043909052112474602911851770536035651530654647141481978903126174047287689792401801289745255885604279104316226846720309916600192204002566992515934043311600762621804)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3773392363734387113647961418400,696981374102783347463882910898697907350179,18256347675286510475810356862954308,658863766020897815031130392129531162438481,658863765777508899787310347042164147006290,733405280515422020530171732697330006510944336555944794,1334056434411364197856625074658787442437036,3050428136091370625695794998195,658573108305156260400954346303379627886815133409389505,10385792148212051807656014795910083,85080409446555289696609179166680165316,2525689064472805861821340199878,1388512247267268692208607853587410241465291,162847711354475891374839440759937182696,237277583079410889398664550437978123247,696981374021653717518251031100181190552564,2535609509748563508813944892405,17363010417613904281686655529266166,1388501613280131897311634493564652417068023,85080734133502651802055275002784918521,5709649635920062280552764076766525960737663998,4575800174832495615]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 2579938307024175732029402343641317105456996078385901900785929340298879411806211657600674947769669000420717245522862715701302352398275957417271521136493267303241735086677654650365189882570248431384901696606754914363640214173551173359053292222115653979779071764315436659667136895646431553423627878095420762655989975602900379993497328301149818065433394378726694191264525544313547286064171386400467336127773093842243709753539489895908026332307373672294854845322487418264870979182953670750428648994626034421441102184505769727338611105308720881197726754762226782305123809733147099268263116851344960110963152465440964791240986178522590726515023305173527472139566952241860150391395851266271080365403734063893735752113170023026712960024242585068539131456499472085570387268954977802908755132462464969626067451532364947958188019930255162975112817205864011926929370991839431295343680093363187338006861915338383609315020428445132911541769120405055515760824115924740757022618674773815710528548335578013065999566615010146730458307613170276808343817568444474607558672226857338284889771111237502796620277037943342857211970661253289967966507614354928980181666821179757635258677116277502776101287097582909295611948853659458574129999820201125470453492720024124281940595144342101398034946436270741839874001069202602301984905241592660762808742224153329973702042055304178125820763808989320019806273818651165465377526359672141599947107362918168444882600592371793543251320886642240299945499849649324438218994755925060189351101220517384924288999355672837489520483795017317117305905728242856503438374689933501708703723568565001855589837019797285035419942653350582318568456980522885098518942339459005603350729834107625110124139985569079377242641875948244489076800611969422946587414005531142389811972350980711575799796616449494728158525429142862209048575952874811163039007097735577975278705439072178040369029786767120103839682985528636858540495602235600927849315507970350322101102767819378383609547434485737201937977945924347261899208653520248282522308967820309952425006537620569753847324106980452607764833987070382156004884805733668486198394665598232408257561327339782648294376081567211426493503898677620091496024246112257083028639889387936349077337402164364813052523578309015141823837516140322956710380991578091076621898709506865041638050229751952493278793111728515726172239971086139554288518456507393644568669571271595354035370194995040414038228728498412053134417080251309712320362926668493813386529922153221888138939737747579414177077513054791256078188936632959018353250092050880092992560426056616851976460019315036603166763319371780800864300645076574165087750940527530998594412555318933980279514816878064863200786283973281639048411214888187241462808015445424627088992043845284842595473723844377484375625725)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [89527011781601929031505162936938401420745426218195,66992063656002415037780077352224909415894007926252326033880308871776406931741398100338660160449948910,120903798879048162997316850,151279871043618473493724145106590477321612292140281,85080409327713050205361769213288131836,34125671748094480069173312958983709089942604421585405243477183333130186041,28162535898442218900838169756587265044210797892375408777475465467335421280,2535609513880561791650951245156,2535609513438380735317409574260,11374757679780597096631714550482507400729308628,25925563700139556418803990946297550397101727728398240943127402697576897391215818452479]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 1992103757686770103523271344738462918622856070993836881717419749041287301781629483602792265633913910371557808712359572358643151679892582207334719303628362526162189498801844382591333597828398206976450164783046264834789215721946959146182588272761967834176176423543224825899584646753495133242971772582326775110495230812171777397121871009358579635027259378924829931626710557060635279071110510105225639236544788916169741706530435161576771117357585466135898687397878932771221729922783792122046033985945895741253543655699377408447492341256441813376403654157537721702847906770007527861007461198954014379520950804936826695190652289252951360614658206635022066366550054687454288851945717810279769501650146026332721749707665977002060803637936151766814435503152771545255211712846257954527382269676169939949196100258148464808521718614422312815428572775904756913069007017424407920803114412798134007034614044533261036803972599427529388276913024020273231165256716869809781208193244299818898581145113120770987407299109201074949901182119162270768537493110062331390018348729768347605522238860930478518652279334233307166972581478753541673065528604996371629536524076817847432115637795644708506411877091343306570939471870327783348649107275456287908465781800835146631225840961477239676626215249196264361764619278139711482933587501534873070799030660853178960272383674697637317835133962169095010811663296477231295165335917676980050242436477888860596924289628538364388211503774137211693989841033198742159610372673038430739063412462603397868126363210030289103481675215586348448011975690917316593242333136709956841623239708211965982302085385219658010261684747996356253036858464723848840762399548718229388618442687260728827039286112599386030224044178351935968050604359482792785773393024769091240062053412299669735399727372811391067706604094784691066081097436414855951470149773014481224085588747911071656401176059777710751559614025170240897537354781606372334457956938713624550348318716534333737963180561081346825761034075922843762784419975168432387545184302931054077306422801729822459400214115703007505947851320999611015149933022374694871132744171870164929748965035534745931059997672046003063149962209963360878711671982828817878313838813539427545014746496122447676942289601562116478401265091383424049467286387972188813910293637726190351426644290588069255118491071811253152950577616809392248016023081604185108440556035273019939136555298413630801287672293720529809823714237081709724863741848657177711408790343271784434160199480939993467222624009888887246212519276972403559479766674681063881981327309140406287975228636885699785293590307040277359702371852451136209969892894250819968029461969493148663634784671693023344366245573468154958783595525906642517604585246077572527300566932965207852)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [169497097707537227839052557058704059923,4053699314449919508,3837508939080609438,265995560126508718927523488,20771713134087215073818610707607271,1225144804480041928744989503765014066933491,9817547926978122354813326592880372,295012731618618159744036597,309513495017317664118583203,6253339157256301259089284993979189308210591901660674666491,3377255186353266526451082473469,278086736225526344729145342,170161873994446093842952685103675617279]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 706135401418663761322975557638643804419046162444104284633323306152090225919193698451904707533028972011695727866182669485799305603293971578855588580786564134654019086890372565007335493343523028808803831076091003691942783841223902853664732664199680551713806517022571746263804009697314981860700423175220578622820907424319604044783143104678529722720216257486559666482465583515392463042681497399549535502402542267182732321125855700438735629792889980370772887057832965167135501863366892071106186196323730305197144765715520277148726709289257938401985724266440135670706645232987535467907294369108002025653755472157785170648183306071203432637656094436798067800993958854609207188037075302706189487037587012896043247371625669729801368057249432128999196049582170984790078336763629563380544051743142155357002456127592065143556520657901824747560632870312963574248691769172696744512474968114165928709254218378363887771224068137673240553010095258151179517536352330720040047333604098296864771842008488960937847397494690669202857858263633563988176489981674122248622741478660262245426863496682983429237454019064802076777572962995600967036222633007219934050906446860934480406529559515391228492346995511887587497332760152381660400536572501016490479438933984383436454082508561887478691211747101331865141649587639713586527414689373421118810380110258830840956032747652602651389953389345677412085313819052937137165987483362483460205161327429778277406872125679959865556472281179996939542980904997042481483070285226699483322003779341968004611747235761803957145719595503946007640631932123696628745053931516419658805708500029546418882154989127713535516311457617264186857320578765402331107190852917093777293258197128021630627528933747301104382284189624727412364171683686196675442418702200090487791222964839213450531798200800297794220150576271610488850651753472163841421371951535055585843412650009737481912034322433625151192167235532086567288947354269378935262352205434507526224725212694568469623575118267760116278083577680977872259696542580134500136723290257097601493483871672732277498750325599485449699986938086905333875135107863855089979643087920574165078019328384800513469895709028048880234127654433565614865954630850702585903967075309468370619599816919228487838075221700885755963392456670281224376484402476523653057742278599919578069698075204452132397602056521165544443619250999082502057987216167829539708675880494892461024808550563265199829793579105876587445509920833765210618471217485068279483278367173892091287577759947853029448569189145945604750488741600220155650747507737325099226870012947341051126155067198971266454998235794281486433871250784257586683408042478965691250602112150729865124469556903600291637203993795271174747570091007097498034618103734795660791732918626961477542435166510442458082556534103065569566968541479229)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [2535609513881156660471224086530,560817236553739,631625224633337783838457141342288332075021,2416730996873926539914798477387,3603145814046978124,3723878398533872664346716024909,309520579431803472500273231,37635916076618324095060,37635916048028336599127,3260969004756775004,37635663806857926160484,37635807867068273143909,6253339157256301259089284993979189306439524315604346613946,295005055845188785661620418,2228553225847157128276899803331,295005647204103766478237893,261158970827684766871892168,5517630535910651772382718169798828264805483869811661254907,1043089252123059276489750567275256347770397657126880643249095747435567863644276253300361408827,261154690570570116933529917,2265089596099513120972955662457034670649668,252570844993723508733944868938359681351,11374605215990840502853081248421217295131259213,3405119383647629646,5069032781183353484035836360945258661306461251789031625713718275223900,2535592584787088904004961874269,93180765929396965399372434329674339281044310208864,20771713103860527412232160318304612,10142403239017879329867730445283687,20771713135295107641551540827730283,16771837385879624552580341709830894660703007084,1529994602086104729265390968916284338385266,85080409327709419738482046385229803891,49017127980445708872144510029554205002440519075727903828357494,28272990831202523395442433822645727823519134746265747843278480719118217607,1043089252123059280110904017462718218607708298826272815792974588777203207772225796650626593181,1043089252123059280110903626492475880640859763830792362406162676562684234332399626580945678766,10142403241435730969096997116260790,16816155845763527565027315323481456398024192443,127330230972053134558307208268716944335358731962326542611713147225300163388152612837798351,38483200959902344246354010231745915397469366421549208021288783662746130481122145341161179954555673220931794383353,10884026934584792473705622001689702448289329663]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 4885319135733161452521602562917078119040522290317958924370841046497483466826185930400528055563417804262149590928110178570534019687348649220931508295612340250862964002505045855481589437585596630534401723243041302832381174969886933657969920725561015746849177314000146873386015289855922359174580842009483949126334221665851370982265097717962155105918470571545579015251384226580322898632835652006803133766478326501523766402944132382387195710290648897932646024611823087354037895764596254313553628771879888185567220091959457704628102469025968792372678647934188701578885278642403578653350649920141602962660677866371132291790214594701613858557411252091899971371558088793719173134935824568574945069616751874317144861522124583333484517542944648298825259166398369952306993037686406599495187431412104279911732840025732619574200715367956829915676195278674707481196524605424061539967841499612859236241742740770539049276031653505123899711647801972981463682944925181209288804181880218210299295760628783506252301146299510576337160225265200921875177995262935020399526545904188049226555385898870445718837123324073462602673857943367203558063708637130929672893912323435495403210149364113507138185475652423695795654956336604682772158526907225519649714173570175539419082773734356460086158551547790289138933705162841645172126947564055517478396289197927801857294513269647944724366511109072635853484848970711400103223923486573346590074270876361911012082247363005654382019162567869598433979354487052028607198789768285971051570306631548830911907428034101396471579261277882711783028833483351590547507628170500569758555399143490985540332930896136712646209806708284004104361677941108275272266519863296365636638866378470274881690682488275314808985535329240957202142118492166795744439154327965516547485018600134511971602389480005740625429269395188217719966914093094698334686801184007413545245769318696939685237961691633135599460578718798265542739279136887381802184787696926385813517218280041635146349322036946678513722722780271509467957463800440119414324930690066046254878286184143156261646134396119828171947661647141111431413634022195428604764123027140396214085442820588263287068953196989094881022035556319780415607519330038799139109454677967994892703852755301804041753744040770677152721839952522302241503800045065008324978209564425930294560645867816402921383942386371796926479521637585094844221684239314122748616469905597910352501484942720765650015432005969901096089643728310743685363142323804139482724423694857980290067635830474584373596660764131664161214136352767904801264214144289915093795056926434888547915845804548157079989768278271499790955213517019801616720996785673606251111247964311671966981994969325684473633682293416228613818397403904832559121030712241424531951866557388533415146277433301005880087850906398828561527632618462851751129116345871493309357429250908694902791758730747103842877348649)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [275160580959274943604685319674408874547,187009080131148044824801669531959848120080491481725450290563985310724371834362008850018880,1889930461542349734803867163315980363426216970389840021967669028819230951982903879,766340951198340258738021697158883715898539689007264337,1388501613280131897320932769589265196331606,231612340889211071657205602199365831284980850053613757974665760180375711265518,93547479394328644865481164203965297350895958143731,93547479394352573565949930472755317290392559989494,146889511369394916912506330647872025335,308313129117545159704916728,20771713103860527412232169717478140,20771713129248412454085742837117694,127330230972053134889590995049576702935598292350696889271443831228844536279807727098803059,419654286182953200457534930847376524065280968787254276399359472533,15482480807717672524053730647633880435937674262485347931337986447787641367146541495205,2525686645587860659281306334120,2525686645587860679074663117737,127330230831241812081891594595667897757221433971240208155522218465133663159121024034943930,3693384937730356155,127330230972053134889591031264939201209944368906419429098048972530191455941562148476564477,20690543851363778136571670231299071]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 167304528946653289415007095481292424418274773962124703964740711707470665989368239174119027242498927572385893778396933541964584720035374037415125937097575339572769943504087558021579780999184282822968081635333037559462932003431172529748006149420582519339116139792388159339313778388096120509232351882096629780944441268680693358626909976187435402929973187194415167604919771111134986126751207695169981644853873187974184614365482561619527183098331744991796879221328153431819373282043746214718296399645164236531984113521534377327783745657225889645295501280934815512092011763748762549448920258441390069098069148109174621530126395981587112379639561296950613218036067105598824481203359814539425093203195783864727219643486405138931349898886485438943018214645725321408170952720212428212885150226653329972526003385518477050586721642828222378192892641295425496279317784815649470214033538768620487416145227232508753391704230130842780474351986914552274650339259463947077719332409705042391278877898586216234416238331231581947586324563126320570894267290562534453128829508132100330238836513341087666482496199565240991492843006515231833317185562533517313006423335051913242506650264945008099787046739534388713623577716431173500149328659362656227569043863723823448942214895988577288972217082624312841011764036515780014795994117464183213119821704441897884422763909259093435977845114302451655990447969517801753534183272685894338457411347263797964847895014115138380517970364296548110494650442832251768388495992346640494247039064023364547876186926288191890488804468908259342141943126423261819226188085606239810329893484325980148396482759977628084397353414295349636296978622151810764204333479097919611595071385161162034987624599713405979224734012916795918570920132642697808237623656304128800838588326464175863843756123280083152210983327692864103019851411173360116863195561103798010027938598443155349393367968799509264643569588605416689604702325386865499197292615714343510938537822116539962537677272328644891967043768294883918899143841541050277180586521324239375932948118360335372788095740397291110570577347799930519332173970450854317035305681304666361081467364321778378893988865844367350627196717748833231125578639494585916420974420217895105371350777509884993843126234839578761421599663992339785639002021442816794467370116640243507508356377094323775093993146371300387786701742296539557426360857540634070301054995080049486910925163391112032126688528683872013227635702258532587824959450451401298554343375381986828477808649369568500341044538471716224937798068934415983733038767049841619450593681150114916784814012997722500172787652443699904786488651693596871904851578117247764979655240889755795733979226196611320819630104037522435220484923819823670041949238147042616553637509470548)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1393966071437825365387176421834016080835638,308311358410295443220345912,27585225991437814761618774327342138,170161873994446093104884662605880505407,27666078287756978340774833254184107,11374605215989866659952535873511536107002148016,1897368296564417107248172090115443860529504389173087516101456634382184116660614404,35569538438201992590597,37635880019229707384071,308310620360366526753682697,170161873835960750757325718839895241997,2810521070353429774,560818309379343,5709671415985387214280922161650049456648631568,3333000207026238738,1043089250969562568263935066465198978278782577904885507946447611984348909780674672121287423292,295011697790203145453450560,3437763483385896692163495819064284276774528365335546228319865199342929,20771713126829232270789476226217302,15543241085455704929097054238687213047399906486741200104510986126867985274908438574480,11374605215990597064382754876439810989754201533,20771713134085296324112199046673890,8544987153392101622668524386027181506663171351900584284097911506227772646084172886327475944175103]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 62511345351110577711934473760974990160445609197711430668466717690420389283818736747524544347517899296240006344416491822954531952637408560956169944402137320416893195708055576013663977219769691123484131716953203827707279701926569165897897562447131426790855523722317817659638827690665377187800533151379391276167664346606938697151759604153648746215965987203107371467856768740316449702211722775993907201991754934093456600887549569913950615852058793454546695968283658724711120316391698258192750949355215438415254683262080415933457946538499533263699691259789532826812708056503046820907696670441220519844711566131977072752837161825121481783635964789288529938814176384179676717384443881477245749362217311311237498311241687883515236716989746788093829616711816268497922723227777802146337130717539842758874202415301771914886018668588784695669490202668333519787765320279457199897903265403447000316786940677584467650733048454912860325061063188912738714098046974628974775142760575571226364760661325620634378052349187982603699084763000715346867540717306093853829170567060045612419065392477703187790595570999085115977734804870465054988553855156974780100207595140574476702150420454461580230746046941406656409696955920816264083124907509957499479332251624808184826164836932860316300314108687275363989524519858029999594221985782075415246177699491795038640744609781332256625101955599674493799836028574277088073783399293325236117719692530064497895118752642204068907786012149050285452731434664117921342277201110681029150040989060231439655534533188457376116071867208132597548001797967910126530001922776049215676383384742808969665126469449809593516562777020166883802591834251943422109181669628997351628124021953970479718861619353862719745239847484982312306567338822790321170159401097591506124772637265815910861383276507583758475604117157981840737854957888457187118740944798379453511750000840768459119803176843493887904184870546096720059540265335199316247979515394224486937322104410853897556641707821182512160601089518797786295728506493807375267718908343298355757546765454949770024178219243189189195132931490402003358669585611395767334941601142383060600567642517632294244807712056984358281302763655093351451552011071966413333501070021924565683576815388556762744136501955623398381422197079602571365939122870328537734857877888922714946472489112745684155048650090699600451743825554174480490092031454335859394450384446865932511659309769791894576040497788432190874149210501290683510768229089148805088443868588753708818349125710132124189905946865845605782748075978783911814597447638047271443324767038071636471701750428764402932758511502825751585030542747510676967150133529288392267589122418034617663914211133813975226936001495665707028624392730434776612817924887233897718567308025731368092559681352536018693606139582011501289835329704845295406073)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [1897368296564417099017636294676428042988017297463195311308048175600942063351379459,4594197233455871499,20771713134087657903736380098131508,1897368296564417108893676647436649902684473571730438021084192500015763980009223795,421300393807925635087514995668994468956075216082516379187092109001,15543241085456588420029308289353852358152552555013103955296441770557608338878787368742,8544987153392526618548501798537226877471542387597283901093829207632918707563300516579083626362718,309522645683371894986717024,231612340970130407182531327413037069749694591645302481513282801404456183936888,347240370191310103189750564331380771676998660984027014,162181069709958823165982806009686144904,19797810766472360037661335135008657,1524614555018073516660421154983380152694677,1388501613280102143231133458088045967095702,696981371668616879535610481117577068820382,315254382373661697796114117527051920710974212012372123255416734747901623039752913781323717386827943573422809423165439]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 2415240913111557365080833718089633039494027286759230354392601920128021301092845286247421405092880935918316967583085318763231819096010500686566321273389992541935478360736876324475575390745178363611903625734155755038367113631366235954184027432717609472329410030938652361495661312230678445477414350258671203710647968586683338867333079384480920148573027966051856253215062548599913149528033668419430101775632280124451013031419263896159851591222818684041536871410904520169420275674452137665167866635867433116991339904504008931907377451308472351284690528322004263804398145083896428044898767266470618435631028240075102933021152828032963872383551142580132003159012298721749004561957113649178855163386632060042477620040282290703710213769780536680826976261582541031607524901588195327753489801159570356737736336379987797536823488882768742618458903418485559047182171687353444543935978193996038424129617229589964515185109591680550596834922705734259201312856069964767925625453831164731047999256879481536637591416452763589132325509574518618418354354315895728463846309799502404497038136407437593672267901794809129013549573629763325436696594882290289328904250606901494293601144306974603052905359040433145352071822695388718937213616876309196936732314324606325227298020394296041869661290566902893154267686188807791982147767914941390084612428621551451156816782103779665946679342765189703638614346995171227384126209684603807413091176658930951586460918572390596599692064296295211595187674245596733654188558748354374350172049037242054797790183529431542318342261169737189863484693419552465480131684751386847721536752182339483254028934755911649752181606553045718716939933424723268919484454707657548371969373417149174343110503964923497572793812940923417243547283518005287346069274469268003406484258238211382467824217954211258398892147235963016073094965656145368942596241723076961178565016293230346523401689608899660474386713508055856223892196508412659053357096967121178362183903205269929493666453294966919801532771044508141367999845493998849803899347078201723049641445529459544000607657431349762712402793511742488770422309071424270397776156715007178669820145022117774228208830737958147241705433268088172295544305948310879590953269465889291649649746984181681945704438523256396908596300822246951881329144461745865467688613694528128207835179740177646357031588037801028384652622908822491372840234484247876778636382606529705204053417855369992343565689974533039228913866976096408475272926725404412633832032716408394734091227911194694210922063943049892772966769230683168178047122018297462384509685263438295966540179322261273360503482260692823039131405988587345039909353899206738146418656343675506048866516323397921227481278292816274559334149617362514517198241650652110905071113198960170560)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [231612340889211071657205332812095659768960435184467100835767940404663541708995,11419370059213399892184681947863272733923817678,295011108016880720856889555,2476175089826243235139169106171,295010370147117771401083252,2535609512847940792173610350967,2535609511667114938090986912121,151542377351283815596458987877606111612,1897368296564417099015828195137490274469676188704994167708674155852386001135745482,250569863037253999955964889059222501835,1897368296895957057968872710781000375735077065480913990998666580981146502182353372,15543241085455704942577025764334633510099770655662152413307604632854960164779122113013,127330231001713098064355830799290055173611944216796888296342444569006063870344099946183158,1043089252426742102224815247133352547597023823192725751249301262088536394661668248604427565567]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 765695681870539443627581697672075272226624590394530597601628570426724672278764392326332388519116804073237724215782657650097444961138195636897720879848934902351067913554832145607063089724864602482268671494263554059910037782022244323189968541783111174055081558020256387274095952608236962281748713044312984815346254652914574450457253442696016641463716078565125229885798992159203051344620992497205823360433312440191920828883228934220839907926392010977178756903931350513855115473313623441362379019574499253949024029821031029593739750151845495671362718668203338694346092940487260249841998566826568854749609637996526574565336152913263088322345098818328430099136179488563720146708136884984849933762688708785443605155104268853942339509984121068732569632785269635592255465703072739233365555514011815498299665878348510876025258980441804663822055754141461239970400850481807335579255379591632067836446257456442822305848159235092668633138458709862431265940762343620511736737546098817804066355656231813047064780869641588572875562627639219146728207082918444244256329038323819579229574110751649773603699811277348720856564855332832310674118803782702568636139235011784007106723761869584073054406382111092217265080343752116434624758343666216156520452206863052888912650779775364726286079146393529684151559051999081960359654012064389002590128680709106048578258703184079748716770841386110083313819718776073869253054727967254357597602471719489068217584758617887530452450013630389790674495100701016523556414532116327232732568680876159681518771344897163814253282569249696951733768611124168069612493582217703025156678412235402701005265680376750717148868330828825630019763495599382961437580819476302131475539566777667790736462963810630506492592897297161929338210643406337259489260989677701507178960248705144068238969581455091626237158612389066031243987146868323105519349843247164282108870639598462080789834571358233455422555458472733427488787090905618966716971038756697449631253469010059601201645816600958755110387550757063782756792339303727087879987015350465766563605291299254126015055452141799329763713825345561914859805620424369782653203793729608959398029446403270132392997955703209939842856896737086924754785965417878481795971087724514778189057267786218418669964082122933982786125480970392898718175733979519451408717551878530724020299109659490696300609005287792730768696495923313418006957925281705995637456582003219791423363909333342478564410838057005093493232494209835890029297276106854457427984475797955223047875678936720801571332944395004566970107512219292125211214762269665776768607839723808655364373864310672468068612675168404959217323848158799045664671213383368472439686305862814922654707416362299303836300646224561710571582310152928090223184254102860060246946819445158110405433699648709788418114845679613)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3773381483992360453135567305240,1361274370817997264504687130654354963315287,170161873717110042143558576968635267808,308311358410288846150580961,170161873717110042143486514976281901802,3405132584229157611,1125515574459775812213600940895481980455807484165897024,3333061792829815617,28272990831202523395654947852726739755049296081096714924619299769739787074,37635699906023689304900,231612340633076763957272852038635927296561401165547786933722466495008663026578,11419370059876471941621568612197234027672714151,68333409204993591865947891653189388019452130245566,344690553048507643490771229190345007106644050410018921339419422253564957965290,842237536572326011317084711191848612279182006059882077198889837989670703768190771464046352466746547354623]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 14352007636929816010299774093029944820669432567234700617109948466745766447064159229555787786572487213889493935754152850227873543952926692025654576046113976166146442787574547670002199954923681494287387131935586648489934931774023435457515472125037699245207600008067017161704702679296448221306763595713508187668468903325110321803277636377127955837685868271275145969888016931498942363288032833005152258866451146254618748240139781528843342557741569830554229937897685286139172200488587583820692410084083277659375820322619279655846371940059889983109732517761920670346377397048023582407532702055263529660873107609544269259569832461552012154869902606177826182394414631667314248434186031414711605267637630255481131124901038812396949254941871409971704030292857487499640816633488271410344385536934386561913316975393786251478488846675357278414919332718094280747650602656324877378488805127403551905593615252737597059291564310351472194796897724862153956962292387088303431056919782682364704554110183231521710301622042585577056012801378250644455767860714502873129001130735766905753567074654974229231305300919992928115614329869332975881519175789649743001845156653890454618673707474141418790303862058737206169691306529424951578841158493998172382721728538257114788046698096945815208198801817901326912968829401074515270215829936964080217621152594398149313861490783142190553357458314023082274441418044821088953074828393726677418678606673647960417587171836976550982177101174536128223028239270772954503422520038406999849704432273519497595881192368658681078485536375278641114774259097477524257020466766963290782647811791580809802745558100395010856454414846550545728790289706610596387200354137281212833705820155874552961341320293665912990799025332702851685731937151018920838961491327328470597427663810577853409480248422056013553691937681742755752768262367146951006345948527837253178994921186295517175430246523276326041441473075426304092846354469307093859896812002293934351606837862327288661060201811701185664972958071739037972984573103933242942747556982369347854208063994914469844506938363961991755697299983972932249209792477454478254624376605483864232626262497544405222627671401377909128652759842754407878237208337488141975791579413916524510575395986025089980504288536777940541210275868304561973749576369329467964240769830266905613320255609766509753150103056171429068315965830339712443451284267418893690760903963779441011250983660605848676487409094704037738612517095358571944745886271606195444449923412081591476724162680623741953457178585496151364921143468305900621935417760096867927099456263829883302190759097628749682589185573391270097896194787263029983181603567657591048296939065059533577888716200742662479902661165666748700645505647857066475333468528004371135297769555171761178027901848)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [225978171401102459143261777304692014089,28272990799936128412741029286335228388559201640866737065750644957345103058,309522645683396053099855084,16414742432190301104717816592989951581058776301,212686864563108600930345722481618959600,231612340902691044990486515346019155707701989448146797654493552478325921955143,22717160465124173262914251029003594,28883300214535773545686455465164132,166173703189609294426126588039360658789,9318321263176219998173639959469907978578020518729482943848,275160580959274942571667651546674281834,573444380959084261745302104220891656197877640852133177998269529586403064697930306025978471540488266726886,3367337157157936372267916508647,212694735564308584833526041604590124524,46773628212519732522140668197458223781702587792891,1361294976529507146309145164148534198386172,6253255348175347300941949719846690483767373507257320291839]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 22761569118572036312911734540982962910234611422257967131007560396337636556536360844137557565240849673541875802315053214240322136743054994824252236762381404573208187368666177703509983534375813950201152514420642419333090068464360779409046897686000132966053455875138173604727696920052755494330444759631544872335717950427337178548733026582076007658438999679614598825742708490735145576314160874165060789613779607991328503742362157611302010854767891601231419445239678895111361268304680293789873027235962906010451250741563150145847311328634539808224293350930090243306228159213959115711994977868679296088794961273331015267854981929819925202925712628718068831127863615886702000649751598984830726399511632362853104906072177287160292425786022884099667412751165858917865244414416069205341264489595026272991125215590503746357512740878309423509748739001319457112589198585587339583477809326844022555533385475882126721897653254311729587831530805859244807161870450864376368623770683463897807365552782639098894357179253327484348381567202153874318985934117339240385688599405616040584106881031823912227663111530946018063966462440963975185882733742050206809348012658316830050587799830568787796231734032125094481822308076251967712944526276673101089060818605016226477163890121626848225745735984883949957413083808970376093950004848214306461004915698915469403624382471255840477833882954116906513319378609930172307216038237848552205296156502631413723642787306599838552647322360551716561252744743692256796628911094348634272920594411564932245113235696729566032906159746989234188030410725723448188421351545317777761331610181400029328136659868459176090192840769235207408188751568718004245092792594798190341087442445851258575336414618432893456567763537871569926717884630601945188681959148099154006751875037095813101501670934325108172975429950073700636167412537706421734506559814128864504337731238060220611357175323421029230627923008118544790147421293248250617596135062809824225231613891877833478402801851338413949036167002433564933260097865119328839284437253859868293623883329850687057340148894901889745051172656565201205277526659368965968063342349233720031402639802277681407041016481750740780560261692761528371208623906161554638841137596956179535026389533485183341951863399854105576498722787470179256383675082082332758785258064249634250487352251306720047801445656246091751287694106507113035028593719910091982291297225173649768277035515058876526401663712354463292316999366854028555787516635562178444074043168344362122856718927526441872515247749757233806841344833070628489292415945441561196169051284547671262169152504736203711751572493561933182397930575939315155137578069348691356116626928652000445198681822643479723237017907657999487775885497378770491172328855586995718593345429974359694229584121012023982669088171461649694845959708142580164944163725393794428)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [3525801946881099906468215406104,309521760077484973330579233,3451292822257828175351638052248019755746104469117386929219597697695651,5662270083184458336853755082703736430029040314751762183184103053705141,3033356054449632739554532889991453698483915312528918382211491256483773,64038188223402669685187709937242161681363646964384098976013701073607008348602508739285394791135119097630237540351]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 23403020115156150255417966141264874999093418161242554624566775942186189174014897381752670820896820818366828357349893638317962355915362744016860487447993418096330604310009825951712353832649172115710400178143055708549612938681023313820949140424615520343827037403054700906082406978067553838648237870788740335119772369994580317213183994596925752440226095640684936698006103802680298864127358439245090774571657005554232524273448760640215848445503694123765913515723397958689312220565046157216675754848099982416098644054343889120664760616039828147936496222965918445120771732822354002082350891324122837548542499856838156999292053620918355224859565964464088996611204445955611209527913533474960627044198885968748630297042445555495945388560681305959182937325215468595302735002839088573700341167133112657283706418058148801531581662991396883369205643660155259010784886933574923182092660052839140680015443149700364930147307244725434783309857110024095754764116428305987339218103830425396375279384521213273011866725201699356137563018900569878231504480109172470506972092566912574691572799705770437107510382881811032206956120538813749918731031991247718968902697718915270609246684281347446324542813937308413371873920978901890968909652794382678219529281964690825618047078994097144588913959623907054582099099131654869479618980414844883979393093962087162024240708050740740714564963799429498756696643183863368576312753476687942186012013743502242915082167685266668591404696125568849418363059947067112514552298550305671794484591291985698636833673450617124607288607330078500177300607575531492425902287606843225768567889538612566080730690683536675387424254998841831527100495279290848405283340156056933468263943840824359887306746681688805149881880559988292493423900178621392911658396888400732953094057257691832088904960010423304630067120784098549366491199906698253781147228044274232127838560638762704694335073339698874799868735985157885390238404644017560637396832577373855362751194248765870880040594304909125131534598053301575049561162173129833061752655334970450299503344085778817262912625504862746802488091601416187374560478021713105444648261351678519591606554704826691697706494439243721010346480297219440888333370129016160723688801620531238930953243884894097752088634328677174251106787321307151490291562633484419024618686585476654898511472920400562102345285906783721981000820347425102793679523790337994926786355613131519517588034348260675054123482138508795322272953944170627512962413043759512232377673380945961811705880458429702802666046905419402725232513011372269380814580389464064745343149223501912570544620478029206345698072174023188094389019453220549198819956626877153570270671248582591550681626203158078727892437884247916748165869946415390978802154106322492256952742199664)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [28162158455896463017642330741039924587794339535271456549844890613346091029,374539887879742620762053688683005110318458331120944403638385924525080696733725,2525669720331399946787579740193,205911248637798870677720006417435941146807097683185251867366430943385538389762887804665917,673538885071468239825636383103442538615162415257632831,217135016518841074703301620571057874463956589863217862168154808000720419307613,3464723428646804975576930627878246303115691837208404643661742130479211,230705175093254616471436172998162725293143903826043468829768892994872672403624,696981374021653712680776631060793294471337,82219102023700651114921542552096072805009541972142,1867715568738823991780910386837317150129274362976259331751498660404301766259261662,295012141214655439283831007,295012731618552189046374635,16949894967450083475840103564243658275897098478,295004613826075077432393967,3405119383647633649,26713858069393739006196,272041074794409155326165238,41967579004537288991093751526395426985440304273482931533748756523844911362,696981374021653712680776631060791145677060,10151935958488848824291386932072658566431872558221779190150,89522684957933788478152869608737755516313903448467,327693661159828,2179001774795802811204803117463,28883389355891336869634971273413016,4716004358291384618929381382999566448060048725647303956726472650827985391119023248441494864886276583910949375]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 124238839247524891741136343461946819374958643880810235269245931967907474751846138881452545334904003947942709235440798673292896546567046689699050753239998295863765356593929948770598982703942209895674609768644547837920113221824165281728369932759405658808105109061804970394897605095884055066586110848777843305814198057182958505187315047798993888994638977032954727870003069534812587745047424811578993860058958709959387498417104387884711653875791502876090249008546294318904857862331112706586644293437347553394679834855351447925551007941163472841074735914044597432765149100148391077419067475587952530144761086023729007044981914846295329190230350786173717255491648458655887094631372135748193268517673369768680551896110904498575358861848298652049956891575344967584119598600157882926518760410177301388252382657109787424810852768511730649351560915808448642185541171391801959820781823394693781197688841223723739960659285256646349201529005473466584895292747295760770631512304436759846716696157454435738695888350768916945065072848920518268404448742046158617640694628012149161085646910300481253069637975278909046298191794563316072132514154838446259597409146100251357854123634199994916166958744027904227657784703213014830102200381105408899491595806054297734592829058248645025829663752539619322300464993947874561328369871798201677433363431717383530230109054299308530615486017864865760155440758250840223127463919043221025088254448164064235291034129399850540337787293684265826791121725677965410056356976688857265984490640665804877026064341557915748359803754975478372726651651915724412108423247469035991693444353270110441668338783691647762542418392479820376159954940952757073475774556685235088566284975771103975312709976679414255700254584974151464753162159866245920007706270364585773425454160173296773247945675315792617268717964080411172770850312208541391888954489253297530101325789958956133452203443770512986401578439179113446289106675038149620089795072928016259188401176386581943647414973854904955279558606641460527629622013254018066125984255634992176782354957614101286249995353747017043420064939922845318146021170781579895710404634024206651875648808813051817092246378264248004084855945115189917317575279059060911145094608848004976476570909598165028287815351107696385144653454512080008574960876274874488615458769045726864114185915090473091485441649736010218257075681364528043040770799606999456547004157232333788156462067855501730262723938061422913330611589254243645429138287257949471889623876244565188953100529656273065211395638282565731272687716302770415751883373665858845528325827904068914115756596607476133779629036899735799446483585370609555382502925208409756384395922205112579555462831257735030853445220442245273944862802019958681209920080174852340105328583068210208040551711014803284154483812889219688546388864933356)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [230705837755278531844204663467560804743034847272715623234387017168378243727886,2047282292328552606456527005912323101606424,1245234846055727155521386624663803529732908594357355039,1694929325205031355774613277988947465726139189949511690763070236056405412609244663939658138155,308309292032646025866494510,189004443931923924205429270251868212883607736910199721498477359410768751772304538297582148,21842746550680366236233,138857820750152151669062098935572475941899816747602,2069068997870655035339776343743965547020893,3621195402294608478,33797804233620110852703,10151935942045171105114812780525994519420824251598658224751,80757600544274061323891967377606375058472657896071,1889942222891241741100070606865970800134809789944142048407262893449381372313617271,203565078921635350452963444200694701081306638022802270828601813599180961235851,327668424524685,2684411477176927119,308312391481982545280451481,261151591571659518334747546,126831875603866028242198541536649291261490992726208660831934524884533189537850093476135865,3437763481979139147858912129081585833237936551982635345143020711461820,265991279761195515935081405,265991279527001735822721982,17850105204286952136353837123191744,8511490121860953143180211778432909220408294801898557680512120104472860091062348825593954426831830,169495880515330683609313323183099528156,172634603255407702229006199499691221546750200552784433669972962266979416541457924290982831838835153841680910942385079524318659583]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1654506441423752025361773807919338436443141209975624871065617315874836161210133940703196797187994204746055236663897599259038757449388949479189652606303609639660166148963852621133314788905655463439060140773666042226177098595731011452303555493765846423752681503804458363888196446619558169087999196835447130539944147464248460943440009250709625748894451658147686224191750342609911452590040652248113912440320172818441091570616670685821475541198348076156507142646294172362154012018190801628928483489285412729968492836137979176805737359737652482982659617408820211787395791440502343988717530406512374917237020939755523853374043097293971483829444556005685669290316417792066087950782011267064247702132446959077948486409300367433770528656233612745802032562563145683048013154636834375799501600586233486828004747282349161497160922427453877961085478411056105447300996752920824399690898163093825591506309031454039682383368458713926001199310935311590205826514693811616486315078938745088503127164066706921432207476998768629759021636885498009554385356756362099044279053174520720554942030337303987856208750373407616495494618013863776646914378505854188218447270140923213829223565664743273092393954710043707627209456829365276758105753993939210989557578993198012138483403252189176657724947796885207267914008688634943707297029038501744137346609432228623924550674129265343157600964646971697819543039059419611390012315115414221832637786904127076600539186283658090153123748774216757859970257817232796694679777499012070748650039148575441541660841648162021380386837606209729364931001141950896182139525087202892029285500017950435885286921701671916477857801840484342860787528657531220398394343504274612097791875315302434407359847832961155302468124900390295893758871504224297354808325436919544219346000946318589762681105030857237864049552004853532028643294395569624471404091748155204483152066533531699949788054371709014988841931581037918773026795085354118419137160073049304270768054203492518708102866895665952135495937093029047921665794050399134429806702995175988589734026531903800742694679072040739807478106531449230354757253351832277452727199270499278209482779327106538001890938465415939185465399817344285364753135785854087695427630198379989850182797777097375685549436687047815207362128041461512164615879431393308190309247059916985064714027853314309831896279833915563915785477920614041639672012473672279954926227388928485209624769563666615822301881631346944585087093109233569153502393434152657679864470454343039178144980988555568808458458291821969025163571434698834639896317935914093536897275072152625009444093960254470537324850049909208036290736547650112082918776472911136228812537944279576343259613213029253591640256201818718338527423076078152648098044412879212920509290922072835228178798905760838757574056472094491368)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [3437763481979139147858912129081585833237936551982635345143020711461960,2416724943979461872136325252305,538787542877395,28162333710361148906763264583442437490261146362021566757267651641288574421,15603897609864161347180447448453730606636124977148580198304537295556734298319273215451,4679270297392220920740266408660976059579859500418501846577177401908127845892586279882840943762537172781123065,169495880515330683609313323178800858618,169495880515330679033403645078777185791]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 572809411646133835853424812144392625535077607850427595841182069777868784107256940077794619942865109456695322762538798943386569380534990163972088455931629558799021499455674436800843949747708331085530224086069942941204858420133434236013712784009643033061135023709559698406085360434820719207150710858332690585534295317756183700183700062579158541008570629679170626244535314248080788347634765968369268416447432366538091123086938442505746136937950795440382893379680641303090308972169985137786497523916765124157194667621357478705272072665898613988397145863238156165858730782462304848949563445323645959588835955896538523057008261016593806403467757569964703268188451971840117269862402313248394216656695906763346092541198106539215145795919284729137819206803772710835777105406321066456528592041430710396298226561053850928259413446115661853024455791605392204276161393020888367720981431691803509770730738198342489404571442722450883419723334408799508298556631669946930368096212809227084525789506219617603141114987638071858923435287444462546867998825886694164563651788119685878797127290911761980418183819783124032424556080336507064083333245969633141120971166724122151509809935011516566798157118474615618203228096499931279771632052252623103109023253468792086183274960842009146746038345077282663462588398389843700223476647231928325754776236930048478586756652054988942185334460464738710854519624262428489450572396695356747076682953433505902142971071840295099386111479329655617403395735633299595584972253518258456163349044116317939616048407097506219879882168232151218792989680566249219241862424158262173139197273694049278241988997908647980724349703202913526256398066532328583837384032221411082754239897634452969470014498407674411560017826530831342222271656338667848783739925643420169513846706123188532209232766190316826665047851473683915625686981402015143147723465103852686281350861229674940232674641611865278486428768323539336915639131030397167158089074974535586297762860925898047402951206976593499203487660983571328141517306400522132771560604393033683856089359502035389259441355546621683634578022997394995167132280890373167861465775389225895242330941768228981985243313195410381572966325298737122014784171037225300677657629659213489496533402500656813881125241690804107421813552360584845969970457880920282253440036810709015124779418603445673247798218490104562447564970499002105088807056394994293049305058251269591937439264715727044795164010157073139919046176084048362457320519804412508407601864456462440900030731699649301196564579009107366615966658643997396972107849884824724883321635198800843409971618651454901117960409742838545921953835612397212792966938260749716080079228961295446769370348964263853740641572319354877886781860241184709976636128769144304130658136)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1808426400546502473652092638776607189245148495495242732032728774080095650844919339,28162333698840808611643955415845482530929635050836360333516848192116901494,15482406683592341111696599847055816355854455505846876352580486347592296277202463508108,76335810420511957555970106660444129889218402785873544995489430,20690415101969076453852086120826525,20690543876752105810274801710057119,36602664210315654481750,15482406683592341179101403028604379460648458130943625088188295611540628219551534958429,15482406683592341111662042041812260172857572282815295022877270426384874648731994179525,299847991454552811915331526,265987294813891301225678791,38332765798686425138314237449068678765312852013332097294350574883605512619646832986199720794346824610867020023807]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 783078487783583828267724453200961812148524112510844013392555377200860732729177966497537620846416734892980755275361926263088007305388752603099178074504129616252125429863956367611569047991368515972847323018726174479358659595098913260283747336853459149843752940460857402670437532842336439460431109140277001802681398355397059683928554569075623175934744231789186518065693085072917403692849869707967589841192914990534241695647656380864027576940288613170133470865045135009886868680971427082999097691318201038374448071130316123441637621764155582381320487422448193962356746722000945035508832030220165799520735503798824571474495259097290068163610252557377841388677506641661386786619031801965328461031943290892158053317334640654323418760293080468215326441090713755551913405919299422521980119911097741470858495553100677418299989920832913141994576143572631273418899554985052654094626288509410882256228480397081513040737073741753718547672542879828038518600909653857614538571263822055630421981484014232234749421903256327176380712385925782925998959286732050233931239660457215982427374175158814797631741846775823224313439957438320438115506513782180417460611191850702447032971710665144758980091323990898549344974957431077794412525209388457465833117399636152485700492258644478734849215868111365807358428188638487301261002942731779988100843636126599411012422823814093693226519899068056879569479555223127834372830569728076944920603182565485086676375615982411253269339000247428398379654363173391952182733976468632628603892846899834098112005175621811758155770731506161200123694017459836562249905349389545141221522100683508538163194010041890663736814615627438057829788190016125512591606550780619318682670488964732668204061731719630743973028411456349281568288012171621423599141390295127203377024544406422559280978388092706514454426283829359311815472105551806919965028164143242273041535294317876312713176577037005293469522682045806531188252679520477271384648848698393177981051454450949808081722070380640001879249408013776619036026681911447730739074035533356939051173026596082884046926980646139467717649116103902116286682216500879414992469546153863983903461822153994602853045312360330380719906488633418276885286148577352038533422562219610776429967284566828382287171147261123887642605337606250088392470255496481062956526050721332523083812996228763407464269127268808705601337534455883400757671038572635204823103275317827915190621778110805769199935680376457864152086262455860240299872870065507946958342719135494167422832541340392387641379222962650686931437909498342249884530536305270020635151434880871120689683660022182109612565473675909394767500992038814802690044893434930119284636164532342406744195212394984055081268028483870660298638933423644632545506655275423430503394426985133764643352)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2069037098021378679838237494041271326296173,85080734133488141592878647091749603550,297428516934256610372700455,3437784875346778394951587910228406465450701190396400872121368966220260,564483488012452999894230642854701711058495881349782607149255791159905274530959607316901093233243241630207]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 334981554631345239084481854864327411713461030738101637414705406948332524886642241401878134375383434139911096347431872729314984299961537372003280080023915950521348246403699087226543251406536953322684468198462079534680671823120002470753962813068844353616370936041509006618761242848899207274889644152470588088962518059312859729608826252168765404168156300692679630509697716781981771514276048337273081693351907493802314853819232290284046027310577754238753821770056393956820556451075341465292971028760447402063175050969042585339827491302536683350230256448235396814165434608256112679093418287983386535618799889491131545083770733860182685430201999211758941240143812387488839080118087369354469844080455025667634566184128777850488336130195851006087370941852008543496164787590406959161636692485923393553849316830670306129880178131546691856674874188997861806837453022921077466551618483558785466049714110496350854992026437369145833856241049591303237287819322596730097427524459361609438590865287848437292053336000628489024276112192838339059928089411849103343776325087185791457238905537151184475869645712471324148693839188974832058428625993697663058172907747053827732894653905836396534420436674060099762740223640687482203016723540586550707330133950397666076776333307995315091967492248938108964756886790643080968739464008520765221903447792784736454170775826471875694851169880958197703913112062570539982338555308090306476859550622426447833605381059002341542796123227500255125249288986812698772059469683057753317384700905157038883287808618407025915078649903279893454064210894849423551579619791501691701962105564879730021955831081166045163239934270121424489073020374230049693704904453388267445877279497974280375120829467701898878555708903246021717885772021494311382571763887416368358542135248702807034212903657050713739223772007662774631375168981844140412624169164316099106304539436929505202247151556624661864677667424596303201547806195457508432082211925316217485717243084029448438576794592214872282341303308938573813261287035378888563437283617660625445789690690761183492264289165636349328683678546533649880137044991407729114017371712332279437467662596097698952391973794679035922296709214462690450070668924026670124162418433306517196430563324648060820241585601222086640364543772979527598519364289734323120765230623394019950505135777835358578415958959916701745255088917718286924536949439482386368187273422154256514694925525723712404846809417087525386830247931485566425875953456009339323173165182986016869719213868459917161948117168831441012986043895119142033713640614043403350395051009328738167030648002379289406021889619147153814456933782227787777498228470984065775716666425375686079624044253111225828268628344755451067507486745596322749615534)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [125340634514061352133636561240756930075297311159279159813097131049002914508461932269423129,2047343430893508856515712272018072604035730,34831632655246777535124,3405101791461591702,25962752079892577376412467714378397,85080734133499020891787108883482069674,3723965442225992714942181821101,332092512815790,51226667803275540627497799480786602914290105120404358952012468,3437763482783196941611170973415306912180909788253770764468899912240031,120307223202460396707532518976180767656,3083079288256282691475145223133939877254168492664472323811958117030609521127607264,151275054371217032600449812828287194938719176838116,159158918065226010879441115019782398136246189478340936553929700138197183855307355803601908,25256504024431171844185535196939729941374301260681273270776294026654177673544003996671]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 6064764582902197303816775770838779103279362934147747138781397282281966291858992439599006541078834845784574890034076463392578083939015236298318235588441769932844370721632016148252412455625146702580876267468176794151603447451071567763930972175529426644828231995706957796117141009120484521709873739954459364567989638221004318236970440658295811989134957119039200433627641988834341035895736006355645198924878045921959400504569899604170205517621499399496559098871818023588024111264400977626172757435874647658993266100818221110615904922761564197015780205583851429402540104593757003867620570442486897944124672361899834077664410803718858228386803489525348033306308927711545385709795847165665813860796500963579926972886282457504414581820329905706951607880349259693043217612663609107358713315232996395647858226201130515856086710576823035133742160556451552011260810746998810113523634773029513167521313635542544665874945789606799533130036756239287562893700592756978140362724867038703399766863054655836636227094997128963846377362997333996500037118192180149419743739670211552229725394034727642929295323496470243154023447399490454260225385982345019010367515245959607821948798032543428841503729263204991040228201366870176223490474217291934366179901272393768777452688424406776586439917377874979421214802360266536671750082829063546461460927853102049532694675593940301168984973244621127492031575411563759827761176342972796361226890858975835269769624466065845657500061213840347985318072850710789345904428236710891406840086895435952790993562849421209553896790710120754948969509991699000877707087299948174249075846107295100060566496186186545803432861640891635262845981566160302750868616662813290231196336799822006064229615185691989573858510572303895035898704289849917974683909951755656993062305178165828931252276271352268668347700079500934149597369885051569571593848549300754374243127373661537491299206949647585983848368514215723366375473331335776458991114010358566831483810836168034212693344119977766438300289444116378490077643292698457899435060155997394716959723697089168005007694486559333004140391514305906861153068251631229959683697441913791893139634808709138700457203800667272468771682228813157596747272475759712085075689744637985039233169324563151883780127099453435179285039060061455358564748587217073513569997723714203132454202152787021452368224999769994694009326511084813294338096107117447648210689081423086842092822183787213661090848617102980652068603355782841694231765991132417004705504870290072954634562131662144429649837766164153635287625232509068411173164998449028887583809370729134420664899049218552996095984631005912061102758463761465421574709738938833088326804656422969296180234811529005681577228733695314526855005718917516287125336962857885707605421119006449550390832732014920292)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [37192617700917553024082,10385792154261403776670171677904055,25962752021863400093072133259316413,19797969280835569518417393873243328,419648862546281634260121109507029520549983032193651638335585799651,295011698258590702987824612,10151980874821166886933178992676387482317708287741199011311,3723878398533872701730648804849,308309292032646041974296051,187009019200416208919775992105790277905014413390072829935651893638271705704135041596149247]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 5490210716093299104704747119559912250018606501106166227586906545596207658877504856518761371052841444215911998158051622077629114294923584067125133155815239124412440037123097267730728877546719642062685127778548377631080835083414910949124082256997553792957527475361136207542428606417622434683560566847896061277591268150128228292384652931600256990717664974318262705596325351927251836867517152407705023838725227749422259370745173228409038403750363187236729571058376567796388889876263282977954196052431824222714581467279315918744124408177701539358551207937786025286310814809059749358353295098408293296682272305720893396445756731420593471376959859370823753255847032983166457139462055449032608649033305702201133655935527022256896639788065662768866987631743900516534478691082996051673664659675502501394990544141122886559473692817868473067625932659009845397558330435664034036449907600062119655340236847062174087324543087233308329873438299336929117220197064550389654321882406410968997123902211479589730195677354965648057641449298408085380176314800407554274414556914911091020644988191303083904016454275829908825639302897613310824020585282345034457338861711523081773717848356969739347485025532190818328761289257682705416934143190462852192621466991972195065500679024944465995676628953799890337191250026164117034393423755749912553666222221379734289560475740918842931306985693813868191177414448223281477469421554947251410842757400694367188760881448961528500026478371754561551553380240030503751389510529982148096690944928183160962117939936653872911578132295300110841969210706330291043666696852874900416020888042041160513156724495309251948757858984795320193287474133532814238835628211456188962496001889356506568603418355728797286268231486697986428864541354727733865599456423775313964075086863335514734593221032520946630056183546934766849027441893641913606587276386883131885947809577353502553615246361202205565648030814958144532245565724949576906047714862467870792169204932435226290163591626087444109623903538460026184532326085475427874355514726698203118965286975253913710956196092814703748464727988664711126465582008205639128569040557197940107278635428780335842480668603761429185347859443435063167790437030300981460116586513464753181070005197690406544795199787159956299872819701047803699177498765109610067348902807994778631687176012342865474330706920462346076537355206284129095112172713233365746733386676614371438373163897257724338732813711236020376914617191829199943018418985878634317977468366865923632696619829837087847285272773256965093481162665327388376692175701675104776625070995251225051136775428638133757483264649788578111283913956619917074894406885445362991018399902146946294875589611737891304159954784576995884416084424998985098443602506988067628367752759779934820)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [33208084960996975365836,1889944935995297201709731318728335879461897382179856764276399521862227540685508331,35569466310229545766636,20771713130459698934467073844203247,4594096082679320365,28162158444377326945432678518699027498522872265164323272411758591270342552,230704402030263909258674465884414605982833534687825023692496378138403604156394,309522645467170516439486443,127330231031361303203498437003072687242037545246555881692418292349519007263771157372751871]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 5527684971551728427158452636813065611093985052474518388960857692865449626545876253145018358548558985080810283978387270411118749085046341659122999375521224024474280900659735595227753109653236969915555785753061126410374032770910710609309853834855411176138571820584563822035860432481246658830776980683922457736171373661885455653975386638291714289871055551088616373851449830813849015070489046352068662727253929473495061796107887310162419342407324696220524261062668626216770539395798696045852038370189523197065571135576098361082790855774998096044035123870570420058094703557107583736609676472012685661022892604253972737531150319448471363500871251673735135462686971889573426188725489432949407413603366140657305437208847841552358485081639305217425272713472627981913693809483787121792029778425693589203133418176481220070257405511430368645859819358609530776528920230949598314663717796678047795650847700350820656883873600692819587297742284631514459696610444396251522436424095816370107854056430936233102327173116632701792765930736305816023865386984327295624926776789595638187317674027198778551770791835422363647456750497533672679504188406230283530360093515533785168409242874531976767145143104586776445559987278560318323241348112216435209714092048185767092356611025199129937425524078424465843941198726882167080818026096793773872868632702907201865976993937715138173261175054218781434359961907438109961584820213765133894241436052575169665302466813155904944999867767352453336595580173913239288436184383034260650529408830770153893265402346944981432284111487645402215243345395084508014710011709222857558758551812473946264458357922982909283866261302654207806821128932566763799110403608749451426189018760314874684495493391947001373527464213079761538541368381779862987142878209727349965796089199788347480651861240601152567298900877427507935554200561653675934827020354195972747413562508286325279292365364809532303358732932432025843736255193544398077207919991337232034564873106125485616220825829730513718971765730287971200659311706414778121754210769225154624257973550210385209091636064163805450885706055804822930487671735695976404316590964602226685439502224320907112960262953042907865436899419809089211393872205340060924088280326470164683575311269995385625750721768529661405085140925917188544794995046470314623457926461924249242015536308440694869661248524663762364068821343710483763134722872510534560295304967027809046980668157395685130636137817826363637063538518852456209054700477370579246862338958597097956056585291540036112252556510167204031458722076275004754220149587775728869648306259094474923238836675365580363957150456980433773195025043642144748345806169643395218107889709378317193352936219160122010761827572406370812124804451325204894818120616774448758671613232770195453)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [3437763481979654147181684191967193135191621116542574245969799472631943,4594096082679320712,236971303337042981392011401,212690840539371939283139993321193492619,30506893262560675186602127021330572,30506893262560675186564740404760718,1181545458683631847794867498575861078478991,1181545458683631829659652038791913268498576,464029343240337,464016995143826,3801475731665146003,36011575443127452586134,295006827147071980487463064,3909313615108526235,3909335605877952670,3909313611885727905,295010368921859365391847588,3909388382436479143,3909388382434513066,3909388385120899245,481642735685806,3909335605878345905,4017487970317324467,2720464469087768758,543190959214776,3909313615106953402,3909335605876379837,4017688096197529790,3549128999011897536,3693384937729839297,3549129003306864835,30108635455094245347525,3549129003307258055,45941003082534824581178127624853186454664806443303669917546163602960044234,3693384928871469260,327677014593742,48599122438741192095050524869653159256604926955729,538792912638163,538787543929045,464029343174870,538793987559639,4197618765568037082,2416732202847744535641564795101,4197618765567119584,3332927621004284129,3333035391398334691,3909388381899215076,3909388382436085990,3909388378676416744,295010370038993982719676649,295010370147111172987048170,261158675986180504375546091,309521317409705596817264876,538793986904302,3549056431244464369,4269685152475926772,538792913162486,4269863279803912440,4269929250501579002,4269685155698987261,4197601170159849728,4197618762345894147,253900693057180352771150084,3404994012745978119,3404994012746502410,551988125061388,309521021829217316309455119,309521021829358071515533584,393660598145297,2792522055609635091,3404848873453015317,3404848875600498968,3404994012746764570,26861179837974454259997,26861179837989486842144,340889142710561,393665700843810,3296967015183110436,280499716879306876570194216,166173459523378544448469696753676833065,297428516934245598341321002,4629977527156756781,4629977527157018927,4629977526083014962,4629977526082490677,4629977527156232504,4629977523935007034,543192569827643,543192570941756,551988661932350,543220756861247,222465965343991384744153408,261155133346521670568661313,295005647204031185825714498,295005647204097173703250243,27747218096864454398276,295005056800169633320161605,130083280787847178787715108692435880935307416850760,37783111678449780805961,309521317409705588227330378,309517479982482315373728075,309521907705524752689811788,309521907705524744099877197,309517775202445088764481870,309521907741557939702288719,309521907741557948292223312,3404994008987881811,4269898481625092436,3981597727599251797,4630186451814732118,3404994011135365464,3404994011135889754,3404835679313482077,3404848875601023327,3441165776610742624,3405075402644672865,228504837526489524119425379,3441165772315775332,212794558642941571084341605,265991427100947728428847462,251482546378114711788474727,262354761052225871796818284,17525487604537522976166258582245742,34831632582670418071919,30108635455098540708209,267204780931709796950397300,267204780931648221076181367,30108635455098540315001,552017923559802,552013628592507,552013628658044,4630252431102333309,552017923625342,552017921397119,285334240503034159461454208,4269929250501972353,4269929247278518659,4269929250499744133,4269929247280353671,516831403200904,4305958048057807242,4233759698275684747,295012584026615990945010060,4269658764196860303,4269863279804305809,4269685155697152403,4269863276582687125,4269863279802077591,4269863276580852121,4269911669321388442,4269788524017242523,4269924866682540444,4630226047117840797,286549955228785302863794592,4269775323435258273,286549955228758911361667492,4269828109657067941,4305962459794526630,3188794838594638249,2540322671741653419,2468265085219918253,3765255598414254512,2900529273775870386,3765255604856705461,2139341748600321390945778553273,3693261764239577531,24794892297952102764989,24794892297952102502847,24795396701117885108673,223678138114639618760298948,214005550966207424289493447,223678138114762767283835338,223678138114762767284752845,281713661005989281802801616,280502669871779273676968401,309520136601859309996364242,251482546053851139497546195,251482546378114710714733012,2540322671742046677,3693261792425693654,3693261768534938072,20810305314711457550812,30107626648762680136158,30107626648766975496672,3981522957050466785,2540126954376942052,26861179736819384504807,280502669871783687829606888,280502669691635288582148585,280501489100014571170845162,297427631382417280946885099,297428516826132819005362668,481642737193453,3981663689977647599,3981663682459226609,3981663689977254387,3981663679238001141,3981663689975419383,481642735620600,3945494137751359994,3945494157616566780,4017692479480091134,4594162060894425599]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1191555804803799207166657921749131178642175184543019340807587233226396102857726958849954998245132810920357519927885999359781002861426523022797764699832277856339921247828079982675540008045335115336351248673542675295782402090624030587810656657825880984402520831850092672604904427596242305626520269999322079272696375680739499004927296697939869762701904044406413637683298599652583385623116534243779729798598111767055526489857489829153188954937658780216632098500573010931065003549554013170308641989778562299753720863934336214020834688472249603657623861675191624720077157677227400076686150919954000211401678515120498771002875357180718310223617934296595872930095521571029628660740160720993144859836162860100285631189157030503658102358139824266102806661535558165515068462081241209889679208202857541942077210198528929412025547480689321183344068793508672397413100185056432164980032170886202178689891607713090378296367210121752217439891599610019120224388911485850143703017024169724202072903233386863741560801807346123862738298179061924462886401334069303656824899213000364864022442806851283190578001338751258919929936882054625983527501437822597339773285900858370989376614096724279612482612285183021115154581355737171202214807075704367801397095299249510444779051097749908205382395932210274989798740695929700958280014488068643593924926990542502658531155058952424113879234085018601438156786939838076809792134315217911437734742082982658852161841311434857639571962792131202272271188066107348045135305279717697383436125506024804988822702703315553988203497510964743072202506134277900925001529571500098668191762170364029910899865474863579991183411593383621491655657315332263971638448167467057571890508079782413732908690433879356717275629695521137863539382632760382322863742567081554344593856534441112999135185919410585800656293237748701052104850918240825310143749063547803452136690196022508986722269547015063176757668770900786122736494014011446412240413050031708900065584082302275080597571835938372088338934992963472702396995484514765356955741866753731712880186765667216205329690237542524743950112898514226709518390698361569999111572504283505678627862197317134643476510123801971353923360011622762709562984369474227989096570587698160896781773586284542659190029924657300697244220203371047988057612582221632952216382254866148803776811532661823306112702682615849006209191179830133602684664754810262851453198401232907365351842832714994711936236074056137015579764057043852049709664115233837114754907900798257574686110751307125794964164218267941277674754741751438756369001281660566867008301046267407078303140328330806570830350163719568521755711624991395205513013280097703089473766964242961604982436371920836243839718998838563712253178569072668014899382636894595446377157214055695222635490024495606043620963742216543183847539809331727851116772309651975875796267164388480222099825421932944201433293176556520305954067068140212859596816499986696418581201663854421601951163526707983506739223442745959896107794286407812521057072898265539558967579832063948499213421981449822621911253512276696694238984575308718591648929876784113320636835191037791340058539748411344199645244606161169781984677254932339881067711662357966602364974552496132473851791304252138770608963893747413347996371352174730998600810429575031943300256993924353609497968562864781630738847710945251904255642949907706942908412510192359728627459871650788674566946474070367496733803423976318460330555365839711476355741513350782975691568325830892688633737838695127487349844661135145278455325170837958417530295465910357082620)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [4017692487533482496,4017692487533154818,2535564777426914143719394923011,302259497161586142177219076,281713661005971689616757255,4143764709392568840,4215875087505740297,4143764709393027594,214005550966207424288576013,214005550966101865803600400,230931693140550127528694291,3711348761387061780,288967807336567059718853141,3711403721937441303,269622632606906276981494298,309520136673969689182360091,309520136673916904034292252,302267762383909433500455453,2416686261009979831313793176095,2416695927988831702742238646816,32173914188796843184675,267204780931709796948562470,228505427822291087000523307,262351219097215336421577264,538793986380337,3981454772028723763,3981632903649841717,4629973128036504120,4630239236962800185,3981454775249949242,3981454775251784253,538793985331774,262354760872077488655487555,538792911589957,538783247913542,4630239227298992711,4414040056906142280,4414004872534053449,4414013671847121482,4413934498418938443,249912469606897051128860797345250071116,327677015380558,327677014463056,327661982077522,340888605839955,464033908150868,3981632903651676758,3981393199377568344,267204779508510738827104860,3981632892912423518,3981646117386998367,3981659301863248480,3981641709677204065,4630186459330007650,3981632903652069988,3981632896133648998,4017696910007620199,4017696894975234664,3981632896135484010,3981659311526531691,4630186444297622124,3981659315284628077,3909309213839217264,30506893262559937262784987995099762,3909335605341082229,3909388385120834168,3909388385120440955,3909388381897642622,3981659314748150399,4629964329795474050,4629973125888496261,4629973128035979910,3909335605339509384,3909335602118283914,3909388385118868109,4630177648204599950,3765255604858540689,3765464512067818131,4017688098882212500,3765460118317060758,4197792511221322391,4197726519855436441,4197862859297280667,4197862857149403805,4197726517707559583,4197854075283460768,4197832090420269729,4197792495115195042,4197862859295969956,4197726519854125734,4630212839019926183,4269924875272475304,4305962474826912425,4197788097068683946,4305953663701504683,4450068853925106348,543207871763117,543207871959726,4450033669553017519,543220756665008,310712384565024142766690997,194651372802360576362468026,194651372802360576362205887,3981536154948096704,310712679712929322119516869,310712679785004508343489226,310712679784986916157444815,3909531332636332752,4630177654647837393,3909531339078783698,3332995813542220499,30506576349909879917184437866746581,3333017807532872406,3333035391397417688,3333066177723912922,3405128181887947483,3909531336394429148,265991427100934532141830877,265991426992848141084938974,285334240503047353600987871,285334240394947768404562656,3333017803774776033,2900529273776132834,2900379739120751333,2900529272702128872,194651372802360575288464109,3909478559836295918,3044734649991189231,3296967015181079281,3296967002833048307,2468265085220180724,2468130931916428023,3333066177722995449,3909456565845644026,3693384924576109308,3693384937729446653,393660597949182,3224940212033049343,402469310059264,3333057393710486273,402469307437826,402469307634435,309520136673969680592425732,287759176700890805498827525,309519841453954130643538694,4089701713528902407,508035310179080,3765460118316274442,3765460118314439436,302267467199971058545218317,37783183744840985629454,3188911412866339599,2972668238117622544,3080825021809447697,3044796200899728146,2972668251002786580,3044796213784892182,2972595670350189336,4215751927169209113,3333066159469384475,3333035373143806748,3044734620731462430,3188920201173816096,3188920201174733602,3188920182920205092,3765464516362785574,3765464505623532328,3765464516363572010,3765446946993754923,3765464516360950573,4630226039601648430,4017688111767114543,4017666091201024817,4017648513778930482,4017666099254088500,4017666099254416182,4522139652303311671,4450082058265383736,4630226043360203577,3585298547746296634,3188933377059738427,3188924613448323900,3441152570391614270,3729418120178455360,4161763684406022978,35274102256442300453699,4305931677227504452,3441126189897175877,3441134978205569863,4233768524702372680,4305949251964785482,4305826106662474571,3729365358919308108,4305896475406652238,2436561007091750084027724616530,33945288105411482243924,34979170574622059418454,309521021829217316309979993,2139411874859382312565744096091,2535586537648440792181857604446,227302258882196275537269601,279293744088092273029698403,34388009956585591952229,253896560878381844193497959,253896560878381844193497962,295012731402221048802202477,261147016238585115716932463,309521022027578026697708401,295011993460532464421458803,297429992673582371053261686,170155463524823686767427400600671015802,223668986674087209810547580,24352170440183073264510,2792522055609635712,17931472532025100451799034669978502,2060181287704068120257170527112,261158971134057100184605577,261158970233207414619788172,1328608592659095868902732495505557891371919,2416724939404651450613618496401,227305210361248067991786388,261149820359863701973783448,261156904197888751336838043,33945288105393228632989,2535596211121753634608466645920,89521257541436435373288887707994286558088806945698,164177588377520222639748260990042166181,32470161141624292922279,170159033932141251440337205470414132138,28041321078955369517998,287757109908769475543454641,2535603468218824695829374129074,20771663611648611601989458031825844,4610297361858627791935551050041283072994443761939181097915,20771623995127216659456479262954433,170161468177813165923924059079623660485,288967954964510066754933702,15165900695090572202071140444275536405828621257,35273904049691459277770,93541725257612976406976576250338732173952587584460,295010370146974803480040398,20771544684763355480449786313724886,3723985993964836054261940638680,137396855158333875298977178384598654006226886218736,93547256490386307483084763831596517290683688342514,34536322565486465274868,297429992673586770173776887,34977260795473318564857,34977260769088261116923,1214212565989171578701220453029909023642621,4522067079435604990,2535573240498019248112911995903]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 1096337936100515546213424473463462806365860364088427805327504163522984390291452455906302229648512817959914156432038244547375660371690854392752481327834544494213387180750981692004864165326358015047609074867713467438275445501231523916030143606520832103960074960367852361202301008050376002390891319576489459842621992390364911135371748512600016833901981187991968713672354094489893790365195047799817008311072652462011110246956709296088792069575303806934981085035873630252112886465775164029530092290921693506521196503847723489416016319697394413603573458798737513768768478426659134241708579846488969221208626074624802048792233569159367345276768493719698800864424654914722783797520428853534382242539114269634067319046544604543260399961649147176675940467964946337409584658552173128748448636299213960609238700321827874785312867387652029128213001269409823229119973410790551634384836236153849416919914100472214892903366766257593037843126182976546117185697899378904855013141205750219168216827747981450033883023678938014198764884371437112295908032661977125143030790461953910772179282943470319030372203466824338451343690822382204364483002946080389037164529111388827172299961751104966112606115635107980471795517251196235999416782315965318449491709375304258561989757396345570608935600044382608069292854824195552245260756202258786922320866036583458327488782004450816884607143850521394497301625022340169029184346664985764851530975041344643038391940154419350661072386412059782782381025239444069651804704338880663378880379531958776033584515074498567239355186811619659563530886036969762759050032787004012405840125736356782182033553777784050896643056385828992801074785030371264218418769004842695375034519749168309588463848579902902259409711203703299004870838418720383900981805806673703815363922454569169771121069340260808441917761012650738135541798630567423026296963971163090376290967960947929216169023480490845811587366771542327625260837356915384658184194082694420939121511954813155526621879129526349758634756282673629399985894233236414256937952771103641787508949910369389075991286956999048563924110536441909563636935494611709470590845405581504120698617683966320176944921652106384171072628888193900752985994234736930341693431820980010877192026914568455109034471200649826564316097194770517859998118352552341114382379695568618069814373281514243515873516514238067591638395131607771994217226354362946481643151140009764154153311017531962400563571596408529921132266867622820925644447089469142260570518294607793054819311325236049474100120731921741585987071240961843903750288535963746310393553208827467331328284561630299152214192118991099363176459918310263953631388844258375803191409073496973703775186359087493840300857072851558301267696006888250413099058166349462697422518607205987288135883454495871625286966827603623271827986472285311128405298885551455841441604104362645440199551847260383994034441704702606968950099944482040102163075332147748073384242347171756621674888722454037614471804512709690712351133136000804537718949502404811731653435054711391485461890332569580775815211415123690753579352233643732537162969627318575115261483308050699107896092246879958772345702239470693904169890345224016839066816946622428277800331905913401121367792535361085483489370566556045279385062370365930343165574053696164462110188694363802317115194426392152679044020300484444880421465282240531235373278580585479466225376273617120409246053370475614183121658647234860777138934916593453376533336755426932379071882827194323315232101682449218996376516768861131252862615226376637344830886859079603773385695122100835292996560295850471827735272147466416224683601660758071370107670125024478392638251646576709095194485254564479343463593349880793395654534851083599948873355848145162340798289814531376648225046525)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [2535552680641041085551484883970,2179035627816958242905461052422,1465838286044301806773513770001,2535567196014765604528758215701,4449939106989626390,265990098719082874792465435,2047284944861694322636779961655707525075997,309521021757291681923486750,2535603467923100116571523142689,35124870803259837338661,2265089585632799408617872792207075098547242,284125609867331494414275629,309521907543375366842176558,309517479982480116350473263,4269801719767422000,35273453658931121902642,309516888839801699788674101,421292557091222127177423783785271078083002023198004363027198137400,646556636535090292460029318519203714380480354722141243,295002104780459360952931388,24351954225629182448701,297430878225388682912551998,281707020430324315832636481,2069015164136825735363048723402710308246594,32617572777710674957381,19797969277208054009418049148834888,43390416993380385751673050589348807421641595807918009954227275,355454296009772122270537916691821388969978917966030273586200204408,77098404366693799000022379107620678139895611544697,287123064924724094276169424281807770764,35274372424055123104967,696981374021534866810227271243581487502544,85080734133488141592428278340436251864,3723878399419406515654096606676,25732689792307539703647275188791388224446350624923406407971226839609923029,2297877871589615669211180848598,20643228633497298544110423173484121958327862542584912477801316686952626404088005547491,1385343622946910344688776797242512021966514639184151180727568247357983896032676923100281722362,9318279357904345271905833513780336973310264072927910450687]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 652393315409535170486162377911515905962976687827483156078801407875777448861156135394995258685926691969024666276730646115027656928764297584521865707510892578911010450662410891643971508705305457472379976587713240340846706513952097732714478464187703048977600673799057418924970662143175930102363525375368862398295251654254633587979582368724170442871716169968441410024421278811176813643385465904557869160532908402687840489215046174142098128045634763784276857982154452009025157037737130243163166018594903131709658934192687334582971375863120880606063802531783335489587109267231605255953834928322163096453296294680063850312504427389530302808820734336410262292549023977342265873209101565966184586626636209309292217053336187407789700845874662783649574948315821165349425391224470081723556021418619080137914140149522724737630288209972436872793576581587496475519767535333268041823862880268021324697371784260156631640352404426738470347818778805317052382474805215083213151222257058404831051415013452048384044500501326575827325602238159579450912333830606041195903198163380916907441722528341851969477809532102627059968525596665316685740949105853017904440718736974223409502398725584723078963513533772863980836036551440445275198472610240097243979116543578139439798490486139942995938668247426660788162701237254544421554993655198381722071742935196833004020999013384118279824246149554349855670156247424251200310552625786877486765876325880880879219540103641317351136734070164625601521145377682828044662321567860517092793578010241499352513473239218350335521809771397658482438162789143359073044664295894852391368718099418966831689156570756767708561626538820481178937679350035851684854076631530474659741940322502102540194416002714548115750576134217350790866305527564468646401950187910542564190899342657683012170046165554562939946499787118853272304270607845677978423697806032412331703225808226400887103232120158352019248707481805507452228074064565425031636790055406528337249354604038348136006692039179588761591821463556033003867954279473032086319230651394943334492915064247025820448479570911139421504060592777055923972034492883905097189422253367129964055252114822216347666370664428543131362414972974319100864220912884270928877963114173421421912233707614029654068461570425970115893280659776042029427622242720105563892947736136476112870912506648889642979065333446618318377205833825431779129536315693428277399194481684113885298548045248064953809760358435909859631666432958488499406887840097600562847233944781142631777376242705049095036846759526830829406852834399879609828570927738939745577557054990656089711874581785329766496275054923671463314111340603875555244488993886018650830985861873299931433390344677595455191301930958030606885114259342049054679347655805968036311998220847742509322578618047719119200162911832764981196264150866452272024112541424710886893110764976020798900182060234137541272888200316136221865519962121531052086580362010484065046269)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [48701656424907702425095,28558900509164714133691718383457800,1637948778871414236089163567543719242276360828664476577824859754559744360432424584,3367337155829680722555200919178,2069153403604909313644324564816467725276811,696981374021505145368362236227499430139568,766323777662349509022188151624091960906973532580763443,127328105911149186389818590449029995235258694016072478096864037349609437433340225011210205,28558900489821163078004112544552927,85080409416855611595542364773040052192,3723878398829110705291095988193,309521022117588448206280674,20771663611646397596335467165931491,253228318989209752806616308317693302761,229723652836768020453742570,691536856150730518290133063330026981480431,140244263905665686299256031647567468531,51406533720390457178546793084577224290054991940866692619318133712953796230568338899301490819856488447]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 1355602864707376213390948828511341844351782845064360067728844696712869733709426388777047107082768703107034790961481867512247232161911190900902502161646999329571272762711728990211659628397160938474219216342107433111582940059863772069235006881954433388875163648601692740575652753690633449240850426725071179063042089121872430225600484410620229348387213288218222630764655657658437481082025294275856753827561817891334681156448974965832910738899521567122262879437021265941695812368795477216771672359604760562270416824554518201867772866410222947665551396471501825975675565440113007709902043212011389625561772186758863991636403389599313362240877979069327344592572584280588414791365537000727041831974616974270691497851486477448843895128191179542430418913594475062418355566388396144807345343007734728562100305438817404746251286014516652030258840607106674589427306596354752527752428711868999563530351219646868216165544698685931931584708940678582403114732509837413601280814088786433558484011214752781303374173480012621248208133001592118736002056023781730976602107868712642739125301982995721352151661228574880470205346450261586469247186671307369374507959831923202582637542677466880910810925918491752227559513016809931774417567158218196197453104120166480449994765938710125582209188911729799722817767695416015715591998551470987799579076637633815415281853426247001620310803038545668976573704147016436064056889136457287437628042615354301361022245987516977028428022882691457292318228037046394525016930066260925226403707202422018450072916342247323239800606769764027032233987214065220567078829330460580950107434913962812300149778123688197573012109231780667263494832982923016113160934381479881539026460325994472697230348184694456954009256653034136407054015526685357876135521023406915453003851833577177213604976008137463457067508390582479844745502844821956378655066861304002397787239965571741575931324455349095081081805451032528858518279985904659819782391778093818499793032348366243847890645975165027218340147258988107720723149371503369740188085891484809268145041757376874420004279844981254459989486763519826689575545067802079924571858467452395656718154906213399177183392997600261955993741174094550106805258737535967892378428722056609017498902830727401393485721172111937928456275689346103274805437961943101834466899415650394883999668086853212905585171440069794577653359419980256951495222998947813298952955999849125077775442488185356025846911977238357121278426995822264928463805638010789291450213559771660689464169096023245300702616777148603251895764614993158091895898909013911318819592100037899452382756608548947707287581050828606557785429282412577919849378206079377917150312217070200920902804716166745490656305518885166746576493045917399073645843677237032704952171142762336437106460707165939014994263440029240116036245217070609780578096)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [9087321781888836123760673639520352,85080734153315734698410127704976283767,11419184925000570179506708031067646754269452496,285334240286808576361912545,122302606976210525231227183333777135976,215211524946524076824615292,227304324917462142935259547,335712661284277749999379424430401433332795637885003414964537547188,295000774993570393043655098,20771663611646398244932978344483259,205706953099919811524937508452197792418419653459229652938796456406,49017397615842321802759203726192851828189039650815526505601502,309388606251780330694683859742908865879661062495868409852570262011,309521022117588447667247612,1399366054653262173557726996090554940283390,15010577718558249881721996248144383]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 1838744857026624101699515453215166861665551125771884611407712628984571882588671879045500653662294872413504796431305790231219078601318361293135290954490366218823108631832831389141434116574332363786015264343860956195987541525042952595161210673531500816624355501626399238932357911740009396485737443801415485910159367555693022182754289392108045134086295628799191589652449829659239648233782657052068971951574218781879078731606742968020767969808253302794718511135253408600457132347943024388235390638129158851899710951394697478725668583503177100427994675721451195043960448312960850528210174580994560757649168999062847001703119947438198708406995818214090693388850002911606334999981377794248475584885294215502658739122183302207425470147224854703234999648318970670103921030131074891962752056367702573938459187518913107032363596266357857137736963521305869508330537091450128858286599970921114348920932393986903502629000893197745276908180350363211810215951091512892616514406574210704060966833460278837238738214400046064139818319359203761795417781694136850424733592287299707005322871413642659165196106378720291422601672584152472047890648428699712584482507383408503745425138816921035267064213714235250401728740681193328181696455033227640225644158737829583225903991316713187500303917957522866972086408276725826281152072061676374724716218263544529608566064972741499287726311585528051343994822660098992206853373161228127359973827856042317485425105967285623479343759763568886152243674330736798307929211802022420358544260630642574967783312991180493963127705873353680777180838921191045794006290767847115747900003327695112171709691746028124961793919082034908868220281793350111226735224834502664325769589527705595680453173820771126977444858464923967599188757609702976294796737571561202854609811743146696657730200985737038095586942575493712013789277903487198258281010267183642327404514886783144311080924373882753567529575464730784915684567606699793287402322916849475024221935348351871849619756205476078149366877920510910093894630313034943470833471522723790886875775716677590865090056791189963740636911249832085593387377852578566731336350266423451240534896350567840181172052539111287668938189691488500293777599669146508353646475218449671465268614778503974790588678291518043773730732999369415641123310662567883919048639367236671013837229774747070676162945282352440770547300720297646488131098202606486550765299155502735778335162528073214513939197817098217029764977217407965607297260684734137287998321749685501926611381785293666861023641901999443717544153878129264525445008474165084499726981686123644757054332556921143887069609424924283992796895387608380083356225680500106921825182786112446297253740136229151706871869294810661240622220979849522721963685303491437035453085509572021121597903374592428589503810766850281399028089663620063288716276122201669760440500824383928178000914)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [696978714916476474264982386881187235289628,11463280014083619186708474530286310331066669598,93547078084425386124579238983620977641053162789470,114633661023,297427631382437072156187233,30505962323187913631267886192155236,18883434769056255566360632528979295577670255032170020220328551,85080409446566175342656931329540643432,696978713942881193163225410263440180173418,143571390723706983691033610798794300013,2535598632218290407782499506801,99064273568,261155131941134673973369508,696982703249649489134464017534816590256850,5709682305021128614989529231645237304041134804,250273620558495683493518125,309521906696472113339325304,302263924560206647998700450,204061448542598605482782506601203746019605435201211665342577925080,19482031767178800028638,9813471342456739109941762838562727475481959397,1465890275757773586184419433448,2297853678904484611162687855595,5709671416650406949497135959607394583182629873,9367031741499138129255449019603270866247113722,16771336503528364846031643914741271408909507583]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 95386637052305091276454426792567262156607103029523234911981072061082142457537054949779825509829394825068138899357344570833461173457959913553546226054465695711617496035119385474245594750910337769138275528361482471843434729028196311898572376536398328950886506855383010819540088178278908174935393542337447028349614715136231192805167066796683962371004332460846403933257787656354005361237567434233964920863845113695507893859722532598595440362001054943292442941788047549303761508399353362605899900410934383249012362589012503247413302840110498337832368313353788635965325870170968673358456040458726673506964589913658032129497757701399509052509544827393673126849439428517629058071322571856645901064948375543641445000537484740305891630711175620649218224019086874156501607945751119225721812579470341269481629931411940297030658078068456770798505972828848081089211508204525265398772211850470850838659880930875816888635096717946479636240610393026494807242333313136176001266562096625026141829248499694347167211524136532679401459351373724649741969583008999312674450403114307703131931019150529150269794114816418567865411187199628971230700917168235602411087645260888585459419529386532190930227340804150766600424076240569087143627013285466803237925047495852239866318888130686539295680576706041713113065773009199464861753890114665393148492873683775994467977045408771272879175033827076591433448873006253512572312927234452919644387610568193724031924616250018610303721176097844274513433988316704390242577172258418449247909891693550729989127378352757684651890251892953362663883623845284085275895532321335456142266494046907824182303185259559658124998044991302608166003352715856814192810467332522596378103647531480342340774103722856255563063153392586533948471362803921133411765152456460448991768637608906668577357006952984776633748296056202715621636146407714330898895042710680288306013246395914844842012912224673058741854248286388071965739808104732658672133898957314871926769543815685810917378616331853573387316756868895015703663450940809833569574518649829179258210245412966960152275945398895843520104592379165135646823940260932026762724922489440961126896397545955541791702467048639484147386359329513715862257772141629947518113656982908872590883249665138245157544853221409503882081889071242870815082408232301015606466479896817154906812853322212258233918699755353869103107472509729937561426565510064011008208609361227316311150776268423006013918738826239417002644157203079854564580577276370013918862221509653489936013186436508596670790668463377794891330200723169384529142765936278763481912174311249128397725788155873016742796661264015652946898166445601611895178143280977156839855043422140234624908159872122774849667669686227041370469695775263850273692788637110222439328647535005235640342901741866829426367061988178030586098307221102654798610695347408219895790622586623653509068934326037152935350724957445881176048143305740478444)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [449007652023480561642833390868048790242461706765884418,287377262947781346112851477848289618532672814973082696,207357680647330382041051747526214629077689833299304907938686196851,28558900489821163023960917016108156,1862077030608663110708699847823,295009779274655323624332432,261155132914114527249063061,297427630913871382464191639,2069039090078490595482028491952406785711259,212295199244049949728940190409799652244983343782672584692757323126,233954512812617386377197049921122852216,28558900489821458297999880411405689,27155877354625513446781,18883434769056255566327964092283401746187862647762287350406528,115805894037721885818212014333560803911809344508148884649768759029487968083339,33913100087572523981766689873878413,85080733846266708632088552369308720534,28558900489821458297999871284403607,80427056746302973590760540080161873310,227316080436576925349198844478668725663,27747218061667197410720,30506011840789780536712614140763554,236621487644028318372981568469512674726,227305210901653616742784424,11419310128965631002182651070636398657365925290,11419342833296431888251991396031907685049621931,20771663597138697861373962836729265,20771663597139435731136911218793906,20771663611641675229852597520719283,2535598632220308038011507203508,696978715322273232442685178436080498793910,29074789135630457396663,866419994680760,9679155044045136116434819746128889754409295298,284130922385447976535481797,34388009956583444471239,10142403245063541571758180453604809,1197937505223938101509312914254782700903901,5709671412660775662653551809643870231494188510,1257898213499503969488221265376,2535569614457565370476894117345,359213722622736131517839250928520742451966769312718306,3451278010907339414056824547292446022933528107206036728649776235699687,277816521605200270749173371189756321256,2535598632220019807639113588201,45941003082534824581178122509151408216786611576071448566831975482259561962,30830520495764186554687263879355883,4129840511328094432420354743788,2416681425307079708164027473389,19960169128078940508553665413701102,23041728506159402168703226862951919,1072658424582349537143467203701044407623156,696981374021416008849682349984063517515254,1267796893830737765706001866231,5709671416650406979207696902906889940396301822,696981374183962498649375766159164726631935]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 204595265148796016200537547123565788744317016741059879486882212287656746907665464648671158755881067802721692834771833559735437642594788324015593974385057024789870270947125433129901500598916309189992470424417101714718111019411091250397960895491033301527478432663979524584536276335989247377508953992300938851159335078026385510444584808662540189553668473294533486524978823860019871529439450199507435984590986601825379499481094896605064307379840699194351510312044896698301281858219158731680453404367971068359252054742091468914833806264077453345701286898966489595263841536077499120495556050700317837807195721349964679605017126819607042112608873125475543966103787279406199387991040021030039918865645961724062560320655881990236182129049860790338949668079966583570588215468354489481927122504794355067962125568688653289156743553937489681983621196545197355054203938450021747378769666917751966252749616902953736825049186444701551581048219279330754740941480769638136255376472447350081888885875273035082937490917161593367686461207018892609979545434737924636781238050176291703445290726041069253665858456497010470250805613634695828178690966454168271789121718234574926811415690710285964499626234532425392480205516263344640720011300697695575195661891248792999886334295976372815467163584436859648634250331808126001594979259445374388085816801239462467248352908238006518463197117891279263256263358595993422865153908498038624160862102532998800252184354650101206140291930599700070226913366297424476429124922782503056325227619222686564445930411655037229310901512441556358273543261909602130966660620835653769312394377293464444886412580068968292353585295447331473126771847764049578135579041686760141441847941590167133442838684885560693391727241084367256901318118250771873313067648992797262731566231969605972385527323603411270415441648134202100442373440937056555983057210505667777711347555842084884257176305900810792871140129230113083318178724066014053479196324085255849789116583538847767114385633554580085622867320040639911640544763942292305714683951547456914190240568079486099623595676773042375896628711255005095829444476544162299526453032566180960432638122257268265972259889224156020284844311923358562070079279359782182434212125478467548782824595098676398594698536661076372289178792346794073028174016091867072071143658357371257993770658139265002656082979666186048725540071892432062888284518361728545470950782675243564004408519556545810485962694871929850301148628155519303114929514265015684873081253456596844246750885883451777836592478568931745303355666097869484273623508808162285046734705688615746209577979539745763400867571910004402696241339115915321588678772262807788535574922325434079073340096313199720698789913380914536640761850235108435491723574838196888402250598773704605244050299211538052661998957186678998510594539450856240601564808686294285470636395426108201413495379547490838969213766448590143277564119190330441092564263446008167220331164890144619829200653656977644145445630589453107949996281933958549425578)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [5709671415983845652111005345344592256787340804,2139382853850444941256790138381,85080734133473633892297085828121550354,11151712112845340789462122867077162191831752213,78926798087284741428571858972036197441888242818599,19797771156017880778713777266515496,1053669613641259913170790741251963410240296709375417900,261155132445660990427258415,295005647204031174551428656,261158970233154638063099442,309521021180690184077532724,83085918346450797260202215567088705080,3763491271455481050865130692153,3763488851832612105955277463099,84416119897899106855437551504955596356,34977260815278487690822,295010370038888412423052871,2535603466890064579184571407947,2476107382896074436482007129676,85080409585220295445897991634620669520,295012730663685696769384020,3733749273570877078898041577045,500954136062493837708127184733071045353047,20771366446794585816978292242800223,85080409535697858466352200908467625571,15254035992299359008612283017780836,287123064924724095604334960205500669543,28884498559839123862979032716598892,2476162995254988474420257283695,1198462580962195445604309556849,2416720115655601801582084775538,19797969265108021131307258585833082,658865095573719212306296994030896693796476,20771534832029731627527569276624510,170161468306633891232992272972762734207,2139382853850444941243904974466,2030448966096610019133438320260,766339125169064921934856523704126838155473483633548937,170158709324407545182366215014141845133,143572607945603528713495913032230297233,646566867046551608780456744313032728361617946249944725,20771604159091850724716283287854744,303476393019532904718556825,2060182498991701489093278457498,262354613243984933541961371,20771663611645807696890254180507292,284130480582260752565329566,144231379945907225497163188143976668849,5709649618637826517262840260381927740719914704,20771524945436446331783037396213464,454574999820965605759803097,144231055348125401604530853029755150051,213351479155282400882130539420792577826,3733781915305984538622387314468,1268657744615392071470867879789900086566715,309521022117447692461957059,20771376264471721525814174469316553,85078462028196404099857231562077167570,280501931785632422989291484,5321186726225843639915968794916921138278421939094662471671,10142403232970003028302093670473722,309521022117658816411426811,730374121614340858942611410030378999309623426565332991]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 233740884608124480941732807115643072643407456713678088577078284369014410815854076221956377417928302756409980756250128544634166251636827238262785299453255776812347186710183320556172329212977371337810633629915379762686407847663336053259249172678396673681840380300298140242011991013283786448966128720434908951833871205576399588979700501017302350161163334533988091746679584093999452331569998296615279490935512423813371551351620712845674481856419272815869950364724027702603961225163967062898010826596264780388892913586707586719931388758290876985015446245058933178274617710205866570472493984161304531445544597947824378012059675549819606378438128200347264666829139927606718484546784869353846866705317487911073097001969679817766286579870300519191577225158665518616640275993197870202179591376957494235081662976334873156095677612581768346447258959225998468169333613649422550104120890465605008584448663908004292710752068106131278128405993326459693175648518537436489754755676855616227113303695970954653243108914593018027576323332834605704681673425056261919641786810964717166905224124591591226198505789576800022767908446766592320137828212685132356926095169925794847803054937797859832793772221665305798819634943527787940230887041838364588111982045497556338775379518704660795518585858674186849120747043760813236701793196583187210740996349476464655285232096615632935875006940686234559809271650614776752487795535085757404850306340077755462011596987747717631006660958392806024613735856723803394209730705301660791394159819778660859245531358064680350855550802126721336045896207939807476573702525734978769829679377170803286449978413716200571351943778126596319874791261643642298550473232918428573806200618019323085323966887946951456453362725680297948798358144366495553378085154284092594285856929309330083375521959387780256170136312492135078877080576219741220062076369984394458720888951452452904273589955366514847946091831047049311517844358092517691841326724232469249001541322416390559556465072707708577105269391650903174775750469733245772841367848912562792838269013477339734442159920251199705552815099659782891929695501530011572825662059398609850359764622957710030398120628573229475645704655981312438690073910969958510331876583990592136199778555866603929530028291275030314110210112586446419737135891368691465408827371904826322828609564314827442447952855270543652721814843512981097359077895916296108156217501629271304560742610317007627444441880413864670505364596114249052467104028041331390794000722616148909007560400945795173469091323603618561919776854412775370920050444855542486131049016972823847804624086789201007354896048456231282777976194778773076506412603200856615907189635196870967678127261259929411204698766319343243021928891673482650103566556501435591059604473892170649755126234150437485409677493648315385405339569886722077675527931051629770205882975775913459672786927700451404396059944577294259464068049085666868072965115434482389749657140180615239299344804063326435073291381112176343766301541206323529035778222232282691577)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [2812770241374834219821772202011,696978713618273499355357021874203723980828,144231379936024258692700992731521802453,5983239774426843619267855810236646056799546014670645027047,1056672997900147023849678062582036646399203374281973997,28559781922472685360485037524312309,28041825482103433355512,3496053900972332122110742388987,43590646724775602033463749292230654402069528448971510919618913,137752238989854250041523192881001567216660839555435,1348155320678469594569653197720471796227735203624854385016907153695085,265995560090341356329394543,2535562346734827658153605882232,309521021829217316310245753,2535562346144171509243148296573,170158708690548393374468855187337175430,261149819783372163344785799,2297877862733449157974850953638,1685161236036081876827159506184947409050219439850074075350155676246518,2139339323665582940298316538360,748377999548245097291256590776880253847513925711356415]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 451794477437251281395295062243250198984256359440040675066768840175655121870079587003337787596786739949623415003645264776890267275662461775455823706806731148819003438225940087119621891884076704428197713942743361308401186041815589975583625329098273861391260270368482071576733022389773565988879498196711213196224835338680796270411261389812624262072835554334500451182638961031806708564267766081296948704736302197791148165304846900118120535808972176238991572632283755419338714439553279082010360658857773402299585346542065858869837696797910748771070856071071387487720917363831850746699647486503581053567340116435025255281247604187804853749506886443990807729785891268521408748402189132492085077998869548313840710264831298958334706009306277133850210153181525478610960132775184645101855317666844568420373497083657689095433344605878302516830680526438138741075549355593326360855323864499623662692845773340841659485696831250807603315755374416553673410176670634457487103728235383728286989249181642008756491282597698665992437190127910862109819461436627083970305464625962137324086137013784725653960053490305817721475771231781430424574873586936727888433417085168395856546755287818294330404669884158726205590825409019104690167611269891016127297937165203646565079687048074649795779227218859489258403539069513508746000208643016608715868993764076035700844327845506320358687432109122028934727847220624914045226614606962028738231165243853032388002533680201883021435518428743643214388577061060935712077000113919041346342172124507976728448503075073361154936730816611638714809136113517535537637201728451082695684843048230511443349363297013397362745015207813639068953036761368033749453748340559390166177799662087192836415966423477884079672162612574118298619848580309635166577853410571429401130693994130374617282207158011720307943657255758276614118277990389453534450239780917448890676071540528544650762988109561215890566224614742283563641617611051177412235076377188651989830062757968072469887372997632750054984223845566183422210219357744355112624982645676856255776707629760408478780990857730410972378228571773169703387809916613119424367888156507150725571614225979342644380244610828128396520794077348759094441952456644384880640734172057901385218074252932222369250263506244045445568356008518198790335803963296889640300095036483283238427401994588555793428164984076228421828706162782718260843593446486980209579541481297564435532185932184245361868507950296401238080525025953639948717277399442039854956000917770524147565364554839085127913497599650638013428471158873102323702058088677057448688875086039466544928251877613116664320753205189032756517909531113267231910628952126023483033305585053603084869702795631642938415972112427163073020042074730010163930629589716806927040204623154685582852124615876486543939210452214365243951371561610459319898737987257335540194978018260940375165302061878894956462789)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [2139339323665582931502223385116,164569339166889660471063246220491947897913441288295281180035670672,85080409565402373894641550811883791112,199124934870634987356317599054196308502550894466600458310356460447,2075108232572898854458489913474592894776415564546525987215764808484346512334283683,157987320937604836302443369490262545877982497825760961726641234915,27586226269960476249261733025833958,1685151361602667160864290085270635234148672266227952654311031853704173,38483109224442389215166219932961839906723714467666101171957383959820856535752168627385406649477303140164414104575]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 54599000213496202218146213660505387677631150730579783036166708108405768441934125487441798017117267997059962119723071791138549953019869996721942627107034309641673081080098708977765558597038227632888313949046656655829997153387916165847046743512000477818697344679974128018344108063312683272438252445483441900971014654843431446534721052891949009611837268100429430559874887623462377571278409963869248523244733599502938567004416398584271496617659025822127140904702738113405879774543109187301783228174753137638189338513752457770043758459942446145611130176436486575234610191720192696741984956422947224704498223854674226991514174766667490673516317600069426717285300341730719290931688827584021365128836665079968451300505189413532611960296611241473154310186201631531729320900217049714396833120762522918034823388558305816857708279438758842897056315383126087770704789975861743566130217587885277044534959432757443255667627386596189279030528139093313013602403283780331266302773526349757281961759132734586008865999607421783546474848218456365539715646900997886994951284104092210036580640206871635420735184269845922887751837962533525498229415898709489565048094988840412009734110366826904411940976779650434719148449950251619376804553375395502557914255901741854167753039361195859902852975949695524388882334356081137775598994923707501243705896658299187112635722363655126590217747100367117675130903061720732420850077901560721264948819176122044184332656273853424029210731541726800596779542868382814167349545401125698277178789565230345736898618508208646474066748806472570020668450316843165953033539230742591457368467447297275650941622517435706075827011169001266208094201129291604080478129737882899341923291900944015606843827565111265774459485765080762695631286162059272374040753272569035657350627478406681361459633039768607048897555349496318661961190108219126805414742219475295342407313374425572039971804499998448772411962394804690657535073495632422503316411423325760738608090347076423837217320849273328450728971272223951251198888729207718886895116395726507473435354238591075992020767066724601653753311141594871484940465621866641515832939022415701381325510877359978510685323113261304117169415519363019171192487166013372859394665894401387755238866966036640675582123452937493072680387554070840310485285856265026240897529363744978439960597167786293768311975219977099083640465026409955516299360341927885514149118096315351762872652303349686121498176244681243765485457418824562704702321900088403989034128778800845021152094413738409166345882916563673315852649005952419217647551422084525760806605508743513101792152989353756751764528025209075182976441051737738600574711051744732454962757414259166266731773728028537069990691194598062547047242039022627462134860110794891233893355081021910568254570132956844878690905067675807927957287775494963238886524169)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [5122595573711721480798257804009514253701579922120637906187449698247755,16714448743360997212434284463809721,4305953665045816506,25914941236143055358045509615369855536412906936803491892585659,2972677039846909116,31879288692395890238654,37783165745836175877311,28927161102461859161280,32469494366986883982529,31879504871771583702210,34241048387993196061891,14758908595999746712777,36012007788691680158922,34682941583427567248587,37783183533699854132428,37782895303323702420685,454573966497074688226550990,295006827147074182463677647,3763492480381030438514298643664,454573966370951908428539089,454574557099107831360840914,3763492480381300687477289706708,413470488450011326329349333,273246162682239038474314966,265981981647278481251656924,302267466641313578116736221,411049685295701477432812766,261150114426746624975332575,3763488851832612105956619642080,222465965307826231103481057,3723985993964926137249604330722,3723985993964836027870440350947,28558900489821458207910286550951140,3723985993964836091648558130405,3763488853161210035821708502246,2535598632217677814875058529511,3723878398533908750318340203752,3525783811222792113375952397545,421298585315753519543786206010598057922744329538201717556501439722,3367459261469784698387616654571,5608032602848489292837403916764462764416696366030301928081144735229164,30506893262560675132521545144657133,80427705743798627776626941007800296686,23123214749892437849155330336515311,28558890586301144014957681218348272,148219307371725043276661224443210327281,1862173330936408461899694138998003751249138,10385831803404314159293547470021875,30911660032861337989466492813599988,20771386279225018552927245278471415,28884458940920835214720812751185144,83085918346450797260202226562204984569,26043852017422370636793523790079226,10385831803402543199727897004532987,80427462463834197409725178481660716284,85080734133484514815455886989712057597,236627572248052661368698637317915698430,80427462394501091991190860925938230527,249922448552422044208484159472370607360,1197937505223938101509312914265777817183489,696981373615817341632513630564387830686978,2047282288028295518681825068084712668161283,1181524187789909565274829165110598243509508,15879306736797751089067906475286580788673012997,11419310151569972006240404144317350303599650054,128621779008942860494481291656733814726587444913415,32025709624509879084296,3065272466837164931372871184207438783040715265049018656011,287377262947781350765311771910479173201626684285150476,207352859784133802519690648659058651548773149233529864851520906509,401540878193847363050993764157872363920750279604229026503104554290,5122595577528763381084500378882451004028264155538444346187755620033844,34536322565486464951606,855424878404920,81484336727838340336649520395043401317149887849808,4248757717651027156438692488530,873017064449363,32468593693245193643349,32765308862096431932759,5002367789157172149718809394085327040069155609929477940569,37780733498543997511003,21842746636452204701021,193450859274640665521841505,285339111073832814094214499,286547592640418585009415525,1743171918268436964593495237991,1238086335987229891461845378409,24407338781228270946985738187676446145022449656914349525887055815684285803,2535582907033158461037272196461,1267796893830773849479407363439,1198462580962231474401328522609,144231379945913269978687299910523872627,85080734143388031144683692537586279797,9168718846787098684572162750735735,83086567452893637236165295312737854841,41964613030250766945122726765751482484579491420388588200362678237037487483,30507794482909274384905731513836925,1630538078644937001708136964963731066096244327196108606236947075749248178629797247,10385792185696870026214208710010241,10385792160306032874743317551572355,2816230075295414344008071905789571191057506237688005266762060202098892279449281924,1203382021391119100291639982768276772775306,11419097784793466888600653375239019559299605900,2535598632218290407786259178893,1698660955424345051196998873358647912593097804891731964549067664680352,1698631334936242480761623592814145049485490838439222940551583658829274,1698682346983590226875546887958021158149662580457985201087291196597755,10393279849187856136086261874371457478069609983]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 141648907041605880472335109714649494121162893957572711602709320677289079647451811421133516395996702902199585925008320501572884505096085113364761603655231253354673133819842305526992129852256369117930579638398385158930848964686432566870027158064567342728950641636262054611506625201191490717054569907875167245100187582819857732163838676682017527282605044151105073393747797844903787300440450019142296658585035721106657139087330433834170966065371474935394085467231673427842771418230899503862346964346134190664354298054758756899880156238859560013939185190146387608548006879546721987754035574153395202747850872243155559640343617091362643946000403381107375540126969331573114657961346192319191235550506770745172788576399643912450245287662347856213830528577979982236550106012525050686946646788561488254172791594059969524898859460986238644473183113179800746019405450660755282793692294819714012422595208800112450049960423150232496841763479319594521108625086943213623314488656320214251844807686348640325285857079712779237923366064557421439936499015427260020437992385518402345408189925655075969088396333037707830174578609313110774285102951448054329280085456372944069454009372611541065061448238073620398818464645874634738971654764833366194021866151658042520747243879122370113369971331573637051088146570762864629817701598315843338469663109048875441718409750661469280273391350109884619256705618319528628561627261717257477963833976438558382028196033434689390253543193619598414416979527183546848795297934506032206362792385101074598649192595294038752352852521927867917252019179390362566845965276406875256568886145426544159087906604897165762367355614880245713992410131067130966380116175289032587816660331165061972948284891612839761448707564841196012396206141833419609125081644414823970354418497272175700887752732069748907573160907254956655946271801580997177506590258041222942173492292903273686653439504421365283338127448416638687057505152382287588277274204142963813228159287205477005406091439815517212569615092816218036459644908886729696155594851216340849053131350573783227284966904213095306505789858502203534732987428933895800712436588882816540516595979859315332797564492181665940938543012014100935592710690759726407408338472533923534235455914367575420575967903333273187427081829703127548532368810014940457676624573300476923028015160595921072887428685329696154840256068628826679655398994184283118478266769986530704412002770189092464092972661998444580634432586969255923715720529467292919834094811586068219817482156995585210975520644956006224980075977176326529850744833313159355639296882174739422615702186212469980112019842468123871678729193579246917607645659953925568430141654261499370980816680058997785860479477486518969222437556127986342717245943973688256801206224053531248962825296628314743552244254812584647996942014451898418822186657698212908415230006368746542017294202600524105141553433706699342030825891184606520991225366053752919620243242220406398038148387603774531542094990065020614688422199428394659316934787982572431828027494837245111467334561087227051012082746400452888121204523553560851656386554501406205994673596242990793190289496724471345352926487678543278156761004253188801776)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [295005056259649692946294435,28558900509164714133658722028545884,295005055827169988300138387,18883434769056255566327964756897399639854724937294845174769566,265991426019929860462765984,295005647204031172940556195,20771604154241683505321800661100512,11419310147574498602906571063192827898444441574,1509915000681520591821328979762403591667220821296489578702679128041449,941271190245829445533465181839617537138646064137905895527604190750972203927496692,196317581395587626536474204633217890760608065849093513327495986757984581740536,107926913902938788584665932083628525542649517786687754656105304345516696162708854539446271]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 1699589115386298943084023739467300113056339373696690578528168741297725038491575885900099022207870495498377487479261317260139372478453198966620684645145741718196601104247320996909190800834203739232419530658924342235712827542124890942582834387593880626073574823862643372425262508427002535697985469557575465386567473743296199514592800778958735344344951265436394661268409898725785088604581012665375058130381208172013844877489948418531397065937007776073416558843890764326292455560103136726641093403588249088755704811996760416371483534743766338968943066502355917337986871304032552843400428338424357522189169250202733731554531050654710533037529064617340695762292682941249527297243029758205283790064888953052453302778789818478328381311473483033649399509444983133696489209201910200587519016130075936339883158158937910635278315771002979508230543478025290007740769955109753135861188832421481592031113351980662363198455323979726483738397286666711407393133705535007523235563239554383402341844447616516378505861165542294923260409979400287537251599435732769459916856590133800029782941427053092401927912583484513480125959347717465546372641385326642822609003164245197853363429150709237020343991982298233242304072345881475528884873667064512262635665705202800073331618987435637343662750757080360674984343396414118223682781945870478018173993446265882951486193008284625943871623992573020138920818038963567097467822998646695248071124612436039240385586461299473498097996147695340737964815842524745420310316575891301722368419381470666699004571075673879745382323185817495278869675457215738838643601058418297996325107896567642984387179542897117197913262713811133197047760804185366805845317979487302348925112489547546138317404855423860734241673134700946892471786173377310671075776115208811802013836749635881361895000146536066441385812404051383327607079089723133825340413208066698581042795530826106275479907301996592037402414623913222380829819822805520011846702799813464488624667986424389729126769078536275706107220995996075168649121650080026223049179863397539074380699937642952601971541113436627099763530677750125783409343775158717851415559712618496206038388589104420413296281463787849372403062431688339497710148258597864462064903406485100375790587274778676468917834459726423726904421455262180072111981380815919978228828523533084497330998845933551810611800792816321063115702041757040848741995383630075218227096517352907442250029692330429394658642533872475937355557758892893764935897434569326515156309123923227056289684592932417632725697225827028728422498178611381819139420754464006073414495821869780559259199471727044695235217001585880778096702025803393917367321894226812670688884701043747914844715223699043844910306478612909667237892226047157960539648607272192237850177546035782444660575174851740393905065408191565998248712168911691459635194715083086460689032883161400)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [11419310086427900960708397233456391291155572853,295010370146974807775406236,1119215073272769220422869870755,1624356272192570948028753012971,1197938168783646907933009994968733811632526,525619979151824,18599235318813125455797792127129466559501855222,18883581927539929257847778768295062390991116696093995487619575,114901268664074710234641022623717145172490611034729581322854018604238819715578,3763491271455138766296455211515,5709606068477116854269821020122026542386276862,279830078457582651348819818328678361599]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 21791601946570261736509071950399614856293060636562515520516711363659105830896402884719131130532429300663950310246571707773322763229717960704154850473150833777102586875970913397175586141888491439049992295944054792132076903422491046305896517899000750486174561548714684901772161129525716803662537156138204512121538296569337342222160089842563537715985735209041407373764739439548715513859466745467848405212589554499793077647728251180570773614943143267314779387736605494552078379083419810561475955393790380404236809181849810053335884052523111973266136330654157698169038666456803212023033139995071367596455330295705818454031274510934186363209181397304282502101639992820607966415440555238350609880164265715239292992910468853340480731405633788941490083679883693949839944807660964974426214272132060659248112582836245593372279329333404457088413213852096006573518690177843146560019192733153021153232892517367377536331227077068045383919102425876622212567032679798223943077479022199978041786453303124781421329542077240592859926498929127802240059841260422926980864612493430369355350555925335217455724481277425080104903479640214135039091396174400954839132518264730491714608617302759296509468985109121025594273665202214540801300164374511213848497632634068031066646600664934498167056531970642082713899254708796756816921426680748654733387920110584443707574598921998126713848041880318531424500123652950312960701362103034786764006406834569981340271519563794528621952489340827287146262960228951524693160701132866082158172478535182650574200164845210259901722768814734201874695970433702997485517867705866709398523757199376161117877658921527755641617541632455595795048064293136928990870430644250062769994334671006831734931600986435322638313115215553567053187555539741244071468703450810580602891561912776337726150671718870303625839228199812258446597782554873852265180306869247820881876523850903061589481430425428118607947071619190774256497922830838702991021898984184172662774736740227325614044333882910683458791966006748757918363466215843655623293508419679954648178538585152615569239107153034841247382132350447326339663596933801901495532412648868101867845396284936743701160867979782268168682862825806220187500351146830565741253871612457400022837139274213533863929494899710809345919507643273123869191242337700910937922036247723307611264295157469120334013966798425460523972667626032587741055123956613065179354801912676666226181713592858961156218854926586720760966337237555192982583740190608370093767026473595355860495343817083650300267028612760193192774908263802981808178235697179016087742985831948355491939319479136823843066820924336173099822383171109879580328820840905423419365906405497745241499465797548045138780547831171930347730224416673825244584417809210622138178306089273854066308087962690129167128803308177754493615744708427122712222139804857891628853647485512626189053446923856218650809220932)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [28640030157249989430477396732701186,23123214749892438353622262155471371,295010369642523277441133088,20642761640368985864649620117175781479157799956388943199523920670033120532198395636429,18883434769056255566382410600218747686466801326387458228775849,1023752678069262953091712638919869113761934693846805423,3451070652825595207498692093828274726375635116271284627271230465141759]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 326056386214910754692000038760581538444020091511634026140565688927965109790324706327817308410094414786426206951120188286499844375300130235365209391949883185015601009574978192199050194002877985855438818847508443043566239289537777099071968351108678463628152255494759238003870866157364921728850648231769574483032621018362163742872085267696813593868388864699647172648119711894536687368800627995920119477632985397330711166336469689698635487433146506091955578951172429424812308152131129552108912873434214738242196384173070811994963601645344011211522747023306781195675874413204182734105521953434720607498047063872537735040848439135036725066178405776404682436831703460488319426191336115907366933311340110616832621340078617984238478011079237847192440549825743649984829012712953686948971383794802608751526185482418045003382473079519007992487666209595683067456897425410488132908707486319248958837099666235732117541305199777116779035810037236514792641262491962216695161338502479044472071742002260850854114528645449322213402040335677941203360579130749658948007910912768738036854647058225332255324064028182195773520367603618831103092821904454584546544815305325665038575832045887971808884427966321453880210163176905097100909140036733756013552235329841799752548341946402219907348422611188245260568178174862683179768650570542209286772542019947957617613459612276273216475124689610893065960988163800548209623770427403621815877513569622080225387719981198105976764398723963980986410018621676040590897463238562795927084763894045588293692820801059296088361015426642040415275387587690321856910140335277405762525057165225365221907289819092984668324354173862505664569149362955829634728812367129962828187114677821523786896905127870603262015697711827869355540211973847087220838263562823170071182766595350560571963202480602215687510120068682588353217947651552091705422821314950782326459298116367233077626882256548355625321833171697834974320691892005932030509635092845791984879121516812695876813346526530109118034571252096280450202528530058606804577659276368582054214703732082810273850361192840172354867564493039833298566479271176110514764232504700898124264588712030155597587777722876246884410921711512442374257891964440526526729025606382129732006083646772128127808552896040608738439819745613912002165602132109397744064862688763611589580272277110488628679122896043702124067801397098295046912379492148124238287197663563636684254874354906559539639663151909066915916116763592631243464410953134015433739920683491981514141517962758447232222478941078237610624621432705406072978948488949308441909930030297988698343254264108029636939321834934136316218164231612811264335109505559177119865047877040977335597969386556619027679871289257360522778685638995722997740842364143731195641068805698090641334329033448599799091088056122080469905172817725053062611174107461634185789612410704544)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [2305106783332062447061518810745860824610517405729049177146,207352859784127816208984141280705689255698343338281354151824878651,227305209928726561501768765,233954513050305500992686888150098701374,766339124901466868588392775318193963512992051969944640,36012007784290412424261,10142403245063541481637808589171804,101557443125555262396722295,2297877871588480788506247720057,2297877869817215028660267412603,29856974723799454220604462452894927,295012731402225464567688401,2416724952244666249195367853270,2270526135761755632660531070170253995207905,295010368489570968790265075,80753585925523058083158306996005424134010661006613,17525943133832163980566098675789122,302797145790146075998583422500570584677829905872142444019702721899,2198847497065253061516075756908,1267796895159029499184875367881,1608234531528765464694085431780499260490521033871495772062481383723312288886844916,2480514218714856394867985010315930646835934221149976036624332665023997,2354194539895101834020107954337324287187378718685660343807]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 17610725725054783227576749128588914457834084474518965068132254058798853905036904169636285166216113498925192678969436359390353794246637829235191239139289525461285794054248832937982852398288209643988816741321150834783804499734579290941233129693810760383243134004569069133611596536000002399928393664723663931792837585057290316009463485448737055303752018002355711955656779060031018024386272909542026174861163082503641360042774296246746044567074791637377771945442106162060327941630777275997005809378012275541588404826768577023712478563869067076666577835817391422807560010287848484987165455118443344890592347656726640476594087131097571501801485339857900596429819162926192474919310976554987876752518001953760057411980663586745217280218300080660810320242430301933459323871762500699083418455635234997166703584908456588047739657090664942228590416317117738965095264123203329645661572945895901110189042847682506905129046410407832635137946252312948531429950658098976868665410191811989770631520245782232444089686547451290404895437436793266221084473544727966000245263861385655181105899528650415112125320499380431101290706793807443348700872925642659502612581353300571925995302881822805040748391823371574755605332852073645470411970719265719399700184490492958160172675341917211717647773072740587615419974305115156660196854004849899114708940504617207916486094324708225934434945150131600672035647348988987548135855715339566807853583493100108560980479131456633348981163186667368317280873141698517249147544940449931195552324176124992045437542178944353495144425448130496667053481046422662725846116059663000481488656439136246274299897825279927417779321839952373329270506024636584689409346312046160076221897439448050967766968468328934003985398446824761569562827700271128734329461310561173958511081332922472944546040274665544102617719105070236720219270336213429062559173772947033817189581238032512729617117100938240447161735311827966246856455775214557576991527540455735077781674426430178807075842395434086758028274528923689554197699623225842381102824949790996574233969190860920468208737921420699850315497738681260494031218164198714116171487047132453683505253866133572116073825143154163075567375333120319296876577978720519732184760132853835544315969810397683523846724878574925451548254945065054629189729148506679570860042815185466872559282996383071590338168926933015424621412225586298782805605283713927678146612922748007299856769040721890433933349500114390919952959624729528110203779404864335857978501885752013766693916058196755933464930455634016851212355740598363004612752377972517654100342177283792356297500829812499863092165562186653170238211147115250613133984933381504105439595360717433351850256385183526216172008665906593699596243378658067290708320256890306437635341788440950606007954790220540158559901969750886208740035732829989335067876315475903113978033568877984970087537973640561876561377141104337179212378435901382713722670248)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [10225780077765292870773821928246253177446303264330259525126,85080734133484514815473901388221541910,302791721981870968012214527365367726607974353304857833843676311127,36962542210708998085509564066005610808965743677642938932948650,3289273126218240842783271614051535581032910837782034108358367763394222,2416686261009979848927722761903,3289273126218240818835836535566025814806433011309378689786085080460978,1802643815333760995982571466483,319346676223716057507495598423984794448507464577678752530252359479140108365594,199124934870634987356406867373857583547778922333397005729701982047,766016050130901928647090836564622602686255518889870878385412817350828698854077001648134320127]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 415468993625583777418451045696831669331844608674777555450849357205040649141213293577929888424780118851954294145032468777319554218116380167032452936983717681735972546703325820273728546151739657641754390656894030387808005113852116609706931213662488806599515470299813073609038202912380830212604973895894638945702364933832804947604322422308015785098201357706002762162893003498567099704902368507845133382024627669062340536718035805632060471817931374010994525225500983585905591986663786750097255907134785752758088289242896797652691789475900612446863132877857236046447339981680415696692624367222476209480968625602809361685220108144785422693648136745247273208051931117981953369752596923570328389305509247672420779438574359235911879595637565796290958031162154250570921205445872252283445135408211107740843183460216887076099553465458729103457370704223033826020986315080464104399067489687326432642245134631536903409788996547972380654411315061746309709761692917042497691987218954513229594720297073126125927221164275516840867627686898486382426897759060686506443487062415672048615468785630297066185186219646312460028918961516178619059833635162083607562545138490497155629627662963219388952716924638957859201925712920387514437468054514147501029071322303844198548727133965670618180335677116705570611875678499589987905781582519004422158506600774163636343531581482320117918347293199111607233821656237413098638356205091374448113764242156531151721818892782876591938941589428868936726878233127298062405123244441692425366383185537469472971112914715607502207749269219525003028055465969817035141315870061084173373134155053821813233857886434795764008887830766019335934070606752847669158396428270876982098781880775033941986516425516117225811287163210260810927349697515227608499892595423199071830549491139553521191403872622219722468074098561713585438996569578154872615025263224055955880796478505504348988495647873588535794487389970490571176881805292651645330851292048295899150132896600991485826448634899633025157924431168069095759233017803722662229352914470229213392241680408693833286162359397555759375286389749814032438227195187436995707065994524546707869791631810847747346328137357361733329147338937910283711248705555210561419232763731800797219655714955993967724671465152896973820331088166326857107030661520096965560502914805079506700669088069809374273909204612722170620640035911829786948634133919566176196084727417711539068444119821134265951147582641114145575157195489828358715658804956079127836717371066467129861529280243279593286616723797879349894711220685356022294350548453966769611367812204898261785226003464584133814292051666109745348443338118367508605482500491671201828770988699448846206605829629085353260468012893867342219044234274166857500207898534560280063229920427701944906060935443759737370453035260166586314142951388525706983413)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [1808323262172573096553543992560242830248233017675945748012169488871346661950124066,20771544752475597644929734483833141,2967192752221748044435942158870950955074820638703721017654,20771604043019327310904456864002362,766336932425644076751192572701981812299770163114963275,2354194535875392501092603348010827281627324989830280147278,2305106783332062463403048196672846260560539407178449187154,37546767388855499855569444207622816057622548311005678231055535139325112661,2979432863877149266183882237236710953604984449178212030741766717206873,13738620298053406123488049383899975463304065373,1904769032765925304130715748359876131853857852037723408807650864663520459425476972,421286128554371450582161096596177007692081750546336233674380570993,287377263037017002654342661923862148965954760898408818,1637941535571403775884083528565342926687873573751414014285394253748593220596691318,43390417065222691700856882050330190959265263794251121738019192,5709606065818417434152527358129750628193300860,162180744597126237475716571027415822721,115805893997278674004902390099980833571938390086346425317598497053420567032196,294996496465969952686633350,113090691810923703699553203486966578195509557082005807368597334335346547257738,250566617455508897958688523288610402705,249912469606897050685832703600873992596,14136461674526597218258001366530367074102063464605542581486743476378956181,128620351630573748646313157450943194881916740071830,279811905220483191107787495941193789851,696962762638974782829834663941941425140126,1922069673816751654424236044040560577016228,25962752060549764262578405214056870,16414524613588091734369472552072554695304442283,25962752021863400093065536189559212,5709649619966973383409341969397971971543658930,948681883957017680395270034814499894870750688584642256180576120845933820009148866,1185826799684115111581839839274237243308440214544207869877405316307566779426828798,113091464806514542635759351920632877680398138940430494231677777299856727110143]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 4560524936100478084929669676809960773147336154383172643020215015893289621538063267974229374890050375472759898163196048359126169388161775519169070886527291058030394806262467763615979360044266586502059600840211189244433956731801128467376331392216878631364675342620170057481031798865618599985608408601463661831085311349609930993881474511191413672627792591875520648182470165452599074345014396997372944255422100869349779293701191459068784526508320582876081270961515664966054742447189629906974703698360855004281310584236646662016077275979303775932784873614168097453158106144550034034798262769972907607191330421852557793004478929749490059257957942063149719763929362466516334668009560530240478890836996077441914503432024388279941482957091896684678862924291059297234673555739077284562416995276415209307381944742638185894069425784399619435652440807513882549217600160103741167966155549010061527318510371326216483778449871212524272883287507472214126864311656054838946115451452948744717619712263044648349405286026355335253723423573526266397099624940012526741693570005363725089273253857886812392200522623410959892459004904415647772396090853014004452335164098349092112348529714613004501217717199647248976418178110843146964580801510524949581751664873582395288703440055112005303208501500679854703372343493981065848172564960640746393461760659248762748163261815105118163964934131322636336587467803131301438438021840832885560382725535391742275191867076627642986201495406248410880752597005271584379942192964747155447595223791294204757175160508687200993808480991159186797770444415569930691373977997418242925282209078445773397047285475633137168022397834624371516560411114986360793728336831478372241992115759258441252533131561238453412005703133081241844483630892439962576848852196462040280576398279414741712807206596967782825948487772138899094574793554071521221159039114985436841266656004577174919465693651076560796908390389876804818281048241363155354961814334758017303085849868692735687715944690996930148269885479638882335250577681595108328732850533631363573060717054045208360790292098995220289163506256071997313478143460043579208923350310086620330873382300800603890385952142397647984437606931574156944686183772214007156270447076847113806433480819459465438041971563593772301967261368692539478857187052092013288145672984392952209350363070590181539308454438950778952283751979287950367387343448104909804024093424346391973928198144326277508953442511184658233719815517909984560698822314461679210824069394855969369987769944418018155944022904350109054933319844844576979761622161571649681338381029946577596395881371660513200318506877103401625805182384752747512669350939915393242021686696633605691969124602166102501050158185945599332706540832558252883747114719984750980875857528085611718806596709965190851822123181344881837382200580439296531490718468475699645307836042268695509054100524)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [295005056259504555800031754,27156273680174317990568,426765720950691656703996686,18883655487325890820512979968952365604623004557942832616338253,1248264169649083602389382559600371226459350505971938206,213351479155282403686107757792408138659,210649694049162703450953845586552506049314215907555855348038530010,19285561637891215368950606626904697089882120605170215388607452,19959119231592906590105282896884707,210648689712885041582031631860244792822687639530684741102516466662,19427874749053551436783620633918754976745758813541823905267491942715397248359170470907,2371537790050845430138932570054874498107907663404852125131890986595426754598433788,137394891827010934628140465257046969269961127949311]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 28945021470370614647841278013386431036273861906472039461472437483222334199749703839118314377224818789705077691923871305854745993338726461160176692101726667364185273454055845995425438085560009677552826574123339909028046526903556512046266591557880473780440289938915407237969432202456019696581757162065885650379082628262842986197805321916355097012205320960706233173026846176962831975467613868777109346421978041905760653147156032991825060521663302857373026224836184207611242537786060677806659164346330656266128312034436718555025911160448270993302883995542195222681613368535772976164228135702384365786285999014946470345814647702744976589035475203774221055298235475281940111927381908316854252544622567436205455483280577768583013614737163839727001378346422109161685358133627936907108185909640856767276799267051969839089435175035029393015634429498178886192059319030547850772558810431584121424387838587876953243719557000139249736627157707021096599516036604572694872260152106943934529441250381524951867975093754866907501696111491233440800725010854467625800923794803877226792166006168808510231855361430654065045241774658774297906123579316795495680030054129478012022374299039439453963932281686707000540141243816833979339091207960694822421747146733154777691552627212191546085615008758942959201653858135682445321479105545299336234721162138915098849906751117959035243831773199559820070467225794870258448816012629952757959204815530658493713479944183727856487113453749736585461967861492398869553786902736023182219946531795606101032309824683954784733589205822516835207337676956072594103824715459957382044518605116949524352903985515882295604728449460971525741028569171510209913639343217438683812333184507255333008741360392232841235018020027199451925376687517195126487542247691238510299309180491980755795513718835407703810657488281075586122308492251431178556024341970603097854332209305521945041659454669375104559171236385977642879491821233617902958850353903360024055019505267247536503579148434727619813481565956582103320490485113205315162405501691229815354711130280944793353323183726081622650656162678938243433275650745811846137294656563059761319607136514974827002713082810267098077264721627976144969087343181584528886432699838542957396458865793536235416085197150738657395687411333445661080560680799031891230703352947376232801915192859574520378728800445895804571030203210089727365752556239655248887469818671745244433436158519995874848991341699701627487824834664545752583171981716253844780811876598073839248492489172781259559612978616094068830453436788917362810961072822163590240133498120359714941642416229880216742065966728183959160744938644166204304965281342368409372099856471543767081673227492335420494885579559644220371409568811313698366303971190862906969764787177572302287422178776028751006699464997789676865814085701198963339100350008370241283940410508110889359302861959286330180)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [2159119771468162565584593777748,2305106783332062447061518810745859615684679776701364991171,17606716251562299090001936396481768,36011359208764097852649,166171350073457306536847184107223807360,25713313835884013913445816025371424821116323233611867461154299,994178003316667573723574984415011684636099159981826284303565455777271518425364020383411500543]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 283301196535722640169657808131199182519497901443218235863872095301977997693124173771128837376891467578992294125889458260339769073813347925552280796437271673495024096934272301529815215339330576540836391683534962416763612603303425080863134952437459267453684566922249092702784742471609136216324142015579748621910822843330494919090384445561383764096664851658788788030019754429313485271219180737603381095151207068130542932029971248047641147588721666956158503189151579534527152534609585150143003962059412584468392520052624813689738178245517930686666533184728269386891695937271176598029060208873320910813340362304704451235880356026004619312581266394901388409605927359439082619438843824695144279023681821476396591087339200976385784999845391692819669823719344010200884537649882276261814267337952662121055144870318719208054789638870326539283620956682347154017585617990991527036952791173274855641479714263454816351702493138245404480391443694117170364828646596816440069577000767305545312594055547981067509665910080967214554104101596700009578863984451582045306686464764606599796409366017298975125978934126969385621403704790654359234574777250716157627748545748253471878039302530895033217752825263706071311038086428227957613974510397754669159708181105863631724684188695566026074894887623619527936304444755200579779132867365854925825385397194760568577761028234102566759422530345764792397233920592091187629458969909863195108865356524320554827901740121723059663794675262972997623582456906566794118210942882181210795317410543506482151759834551197528285528869383050761330547747389379662154676931271984903791877028000893107892438194525855881521414336555575616787001256264397858411795135415586781457401741926420700344374676051445971400575542848380955594932974100363168236215576864391145564461670352162422576188992950110165194986930625376576362739055377830131443107494430709371814721593981806072055604371149163818982763455102466749855493742733232652343715219519286986325256867476215576616303921836304779885545114059693279815160847489614342366792614124631438836117810383682778734259065210676643333200776758295156669643092311478323385983456509684501873728818859399549100409873348837938460298836210995062179704210975706817481708346808140477359837623877739425266080537618279640043316507946975961226173021050577454955658228458095986911360595078536212967080779099920365783089278931566041144982390448649684084906117364027178129680878693266163725054515727485195362018555496682873391808106139307318477487277196436932677071658226051796333612598662465266382460673111773188504772548114218871009990293920016773729950046325850082284552492488321784718531282276154102609642177467002325042315192616514737498539483397390553199003230429559223823965047275834205389255116285033297251087595367636440664478893454588480935635785129552094598921606193457242887698671233036)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [3138832252798727596572077025911785583492545467798608050015,3065272466837164931370876368608570742678845989933795145665,24106375791625023637903853933030262218594120239829074625853432,1808408304939390390575929248347172888775474413255619749282538479326284335842228223]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 1613939461400112967409065079282725525986057582014853723107844479599380195939641335549488344931550751589231288200474836112911061612417789839091761900479576362980192791672350477114742424455924434493709243489747429114456044510095243524138534525755471816968861256968729388118358380326227303959516084177890722627793556790610946632004573642237927582836364306612995515488537342872663603774483404361751037833597524662627125046921266735808563184114976253879090887552402596982260737657296112702031124183789786797288804875981532450291030823553756412581100176235298792160461956015555462319771670040407630384103053153680016221065092644905626295458837646358877567627745328547607106750360584470904668545873441812388535088934678138576973803886531368615155512709720277253477003742093784306411234504401896425571003381634029085764078148151663901728444530956760395733991263194758062598155607523018119959542823460742361651386907620255722951814247287824844150042320492270574489910635205607228856676639193305510535681957233917049454052074145589529351381636168951762163893697245917099856818383413246865582014205377949238754010738260176582606998942678498208461404775474746772182137160585612661586139943696496252055489830774584815165883469096843880349189656711143106004368923791564249416040530864169556751380402245669728570001884929400574139579841387152444231450009884971859430666757168873973990421161719558840208612795089423505995975014285126248102605989382623181171474212475833531168317293933513483947117691171858373708771000474503998234404081180202057645032389650795416954437548434540971805707582955472460260110315314629598529505008879378765935965849163298318193657742461800028697315356190590174087801199213829033941309943971973755531328770602093718997848657205018758897098711170098937877196132124564054434177439890481585631051004243701831691567508128255419862778445876310783728262211139182485491539257329619689769762949092112837019369079882949952388939867608067015512821872666490164783635844754867610111520920263465474140812397330521893790623062356195656510530037026761531079126394475886752043349991592672930993536989528719891847568237358512884662320764814796226522810042295179096685763998553628621487338273026664016195044110168654650979694696881546285773724470669309101565969428066414907951528512418387738799241561724193620441292668182588915836346374664212814645241268176517011508864955113412678950133713669804916732719755442761056411167715712988887379959556804687957169350891283772845698725743951271957374834232475729607231757807348766951367474742917501015465070184389297316324877026790844183190455662448843643036057922760679695452375537689296729573561725551583976459291638591726227770436713589639529928177269446911351514433721063455703260633880120549465664312280414318605949445532463939929704925204341969677)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [281385105387214654182314307952375441367745566590793786,281385105387214654182314307952375146201825988728485947,362206146511443853080559345565301630204096027459483708,287377262680101623668530682130227939597712281259112509,281385105387214656177129906820415803237020681814308926,281385105387214654182314307954793735728832593969444928,374178767924458609786483931714913420701117426851543493,733357410314901310964221516203267135611759408613325255,185960898755410195071751974016999953928073055315658503925901982201,4799377373584518864045390261567377937096205942743983120845348241308158,1393950782232442430640762787379601896307199]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 1056636836492923810423108745027809610890824407689079633554075233993413191155428036606944420799200528964365083452848701118576856570074655370260111557182015319913934462425873253000535272708571426788295400323481199495383994640068953709593527886254192944868187629283940041597057958344381807978427943934411799142257183242025549466551571448403180614645387592925508377326527569732337828539235137228587323611168220125168783628065140092655188725718070445741431183379735766193005567120255526357819654206687976921776265756016132915692271291070589074266108457608258388208833999285223312899992013037773896068112184495500227776073858751678737534921706743835734482273960980931468909702478654332561813208183184389716879569943039081205619557273036868110447237179255673315570329674304060586377633397440153646860707412785456433985012588030524832370530587167749654556437490623015716439784239158208466482420193414681259562321518486469202854023104880821767706946868641124290609015427883190970482777524377861484028970063334166339412433171775406214043245890629409100597800386566109196338316164555046076986912728588945967642612914930309993041846853378609195459850903478866968983981279224157925986148847075029418648608157509738272987462319279475982695493782162035406341693950181354766083048672721214802295271200694405019411061049447167768016255528032982821614530176768938202357698921111636487359211719194390563829780535768006476996290246397842806542633545217198404104642039872542307048692366378489577927213670897820782282321164488171698602145570390730882574695994648227668206849543419435246988984379883962798171331365162198590363143835773480419136384485581301410711441970037618936929655241386976440559271733054488124804425596947080867622550669369637519686421274529538342394666876239305077721558992963736774704550590988880418997920612785789272472015814506287119256918609610661499390273842594430393282905926016011262266247287901948339478942963889132040125247778581499044651027065211052755447356985476636275235286968705173916340487733091472921867784294892947171662263422932855183550398080219710861907342180795027234292860464175522142408489729455582076564425478513018196122594109700221314509960287883036752103609848393297806160329548385360445439830577494083375145984276170402261175050076550693046138936808066149868893366703992513341586620963623780346010874783540472039305183813299296664623322365399160397609599627891421178968194382097756144933135990013535834596777169518374952697153925027829038832589974281433564329460653792679014745416844794335542954445615300165599919353354679453927555361308965215390123766255476701886214297196848477658335889688603477590188081729501639544100150782824776676652667273781197205105641050381761167941450197793411504454113648194562810986610364599188366597720246526945708150047556)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [34348767747462726340614539544967669198695849687735]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 184 s53 31232 (Replay.Compact.unpack 184 31232 17478217588719407035369492979071720671376239535669549667812881284257402038223896423592336337093629888290676353286080870823142923512931382852774962600117255221770970418206856656363296345464715813188721570373059158270495580910859956130123379418622078365959876923355035067403406597655515686045575708683187608180391222986163188800088768375006913967701715237707999607345310551271757513106299595337828009488455209421164517142548993540070959322566655092303080760830082466736331099838243310103566536799942439916264233091285665382862416853028181730874673126283737037458405237266624946108894958075381750150854493012046252085046018564814448762435117241810477913528435514344837653758241588380247848322539199375859327416665449672364940697791034921221912779341925940642158489763719889574325054899095544805212384985627511817233368840389106589770057072543783693151098256800217641156636648642475292365565912712799173036400663739098789498687512346250918994280085424865873250396906636196559951121388457)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807342906426151186087559184 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31415
  rw [show get s54 31415 = 19807342906426151186087559184 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have bit8 : assign z 31 = true := by
    have eq : assign z 31 = true ↔ Seen z 30 0 := cell (x:=30) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h8.mpr trivial)
  have bit9 : assign z 15 = true := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h9.mpr trivial)
  have bit10 : assign z 32 = true := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h10.mpr trivial)
  have bit11 : assign z 29 = false := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h11.mp (eq.mp u))
  have choices : ∀ i : Nat, (19807342906426151186087559184 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=41 ∨ i=46 ∨ i=58 ∨ i=63 ∨ i=65 ∨ i=78 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807342906426151186087559184 : Nat) < 2^k := lt_of_lt_of_le (show (19807342906426151186087559184 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807342906426151186087559184 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=41 ∨ i.val=46 ∨ i.val=58 ∨ i.val=63 ∨ i.val=65 ∨ i.val=78 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
