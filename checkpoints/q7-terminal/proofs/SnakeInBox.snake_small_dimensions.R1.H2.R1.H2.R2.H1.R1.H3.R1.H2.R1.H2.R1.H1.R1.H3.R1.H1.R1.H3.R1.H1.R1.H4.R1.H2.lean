import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,393666775060500,464035519238165,46981746710,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,125355332636700,90169885888541,230912744001566,230908447985695,389272487235616,406864673280033,371679226531874,512417789546531,406866820894756,389272486318117,512419937161254,406864672362535,512422084644904,512417788629033,389274098044970,420060960624683,389274097127468,525614076891181,420060423622702,384874976874543,525613539889200,420060422705201,525617834987570,525613538971699,420063108370484,406868430917685,420062571368502,402469310664759,420062570451000,28725579833,55572860986,58794086459,63089053756,58794151997,63089119294,63089512511,282920816622902522117689408,204529834561601,239718501879874,239714204815427,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,178142092431438,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,490441517404248,486042933760089,552014168559706,486042931925083,490440980271196,490440978436189,226525972762718,512434434576479,525629111111776,543221297156193,512434433658978,525628573192291,239722258862180,235322064867429,525630184984678,521231601340519,521231599505512,525629647851625,525629646016618,31947657323,33021399148,31409672301,31408623726,33021464687,31947067504,31946543217,31945494642,33020809331,33020285044,33019236469,26577834102,26576785527,22281818232,3664450022650534889795930886265,66311590010,67385331835,65774129276,65773604989,65772556414,67385397375,66311000192,66310475905,66309427330,67384742019,67384217732,67383169157,60941766790,60940718215,56645750920,302267762492004626020765833,274910391472266,266113224183947,266113223659660,266113222611085,274909317206158,274909316681871,274909315633296,257312835670161,257312834621586,257308539654291,556419732115604,547622564827285,547622564302998,547622563254423,556418657849496,556418657325209,556418656276634,538822176313499,538822175264924,538817880297629,279308438048926,266113760596127,279307900129440,560817778692257,547623101763746,547623101239459,547623100190884,560817241297061,560817240772774,560817239724199,543220759761064,279309511921833,274910926442666,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,3723878398533908750322635641010,295011697808224143180173499,398064284766401,398065358508231,19797929666750622442888318721102027,468440545136849,30506893365331175986269552153202901,2416735833167861125340178550999,454574999821002989960433881,468433028944095,130083280804198016664320581103066182614669075943663,3763492480381300689685440237808,16950504684325989337030410764894259761806741747,36011917996005155180791,28883389355891336869634975299932408,345287726633214,111413072127,102286266624,3773396000105323967916475683073,36750057930947762262277,113023029510,102285611271,468434102685965,111950074126,102285480207,109798592784,295011403236843491831714065,3773395998924552176819246731539,696981374102783361978077160749058582122772,101212262678,3733781917667420008022474756375,696978715322273238487904338121409338806553,236619865813851644096680911161841193245,32470161148251430588703,17282603826867026243898903331508525,295005647095979992025796910,3525793483219698919142050631983,1938453072505124126963317885607733932200240,250568889313218673551303019961871634740,297431763849446150641553717,3723878398533872666546276143414,3723878398533872686337485443383,2416739461273719718727813075256,33207976841616005435719,16771336546733791791863159814881778714424381776,137390788881926944998404127661442994149247440425316,2828570663971066213,646599390007927746828810745013173209815909835342516617,112486027658,101211738507,3733781915305948501027127824780,28558900489821458297997672261128590,3763492480381300689685441286543,2069153403848387370242970064074012760347024,110875087249,94768959890,696976719776339251570046730901849629299093,2047282957916512282808120486437171660100007,27747505066844585657975377033466280,3763492480381300689674971222441,1548324410458263834660364421605965882166187424814213982146031688648092553716232891581202207165,3763566225299181187015313822143,43392550541491856582025534767771480944249991125391955853971927,1800993994493190789367107727115295168239785888303176783693021942124911417256546809,646599390007682734883996540757084268117322415731413503]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 2521780398313694064077986600266014435017643460130283313912284030903148618143969189138209548874026105480796489116966575454333922202291832267603872949622272174415165843170983921420432889024180443147618280514774539440122890907177790983135129688376581755364064279817635930905928836359547237620741608198136782125800687397415773126949115933611839611788349959428181839724952027820928437215001265901997415605971181005777687104052041832421311395163645473860248287039056263362396498304913969061448351748727695897120345427667850930534120143342313686577284619082330610611763856575592080072521595479801912574983429832186023718089633624280378198583818218887863717577167360726319101576461660431889118524288163477442521248114844631348757457597149557731663327172727762924272401328285999845036254322393754635225546411658416269493613558830335253637973824078058011056211305136958014284846760368498936771167620158581630273571579297457797759572245308710761542142324576991796466394195239391903788954495243325369736790495561531019545775111759016114137093222019875179271373939494519693426144106286054745944112748625492317189467629917500612571814753106606701259521984976917850354081745056641902731179404243055639428128326346792943628557858028662544088226189329287666104240763648935561355522677804118314725006228982894528369898707118999026066351010405440470572208695286169031919260160408100915949290204262413130029525055229489207364612024587517990869746573917651781659663834687446627429563983418210037938689874152119874851322575969309009212440850549085090769479365274847172070458124228071463966765275399111577829413390774799345993007727261375295696028342034302759598401201631478719895475804808183233751422043256523451241931859391565951875273233135753922073977540484571326557339382191397808944802624473448562541721599486646014369276231268984367744278609371522016536031389534408822651992547597422517882006994400586687411874562975856458458014181278568464353318746283742593363937671315175462152267896858998404951205562829911757663021615195517441404927870303294200949982794119410766194981492697166077819217518825266325815945392896690381320939388400045574591260436145286374138301119080851917504878263901234405875829642890486558650952382475280704198619558178718040773745088573848904508003047622955829683370220923166900811846662293857635307364165159767428818526713603032314601117811239485921139413147672122704344382458728476499838296868293394248384576694939659155241730709923393173833494975294165224343693736841448479260700970629759708926420080803434244033688888823307815095532701116696366947218132501661404584370122254057838668302325424647967452332855009292677536497517686746957697771715914573728860470941284998824342310750405617551911464595481655802287129555291963484313424715398672328803174144576252801011522031002993552877769281597449898747469080348451432753932495670173023017699313185445530481926433727450530381743513808854177132019593132397459375181741125205702936186342835569740218880716404817024535651858695718326219390208170089655239964654084911726889741766875062332711131889488231553004395658946380889762822028286261544573380948220535655281921333697208037555616185994295654689624886761558550101222872910220440533130624189265466991580080648300989722341516207396152331086969966914109328184610371983989221630750349989315993179939878014302254595342138117801784298077365898936780971657160893281017839448595405574735218116194425802632248264187950967103182044782411207366288091922869240280402172393671024163975185019770200948563501549466085009429757439623756057585872060804876172128222629479674493482669935143230190198692209000213639028216528838864756763757725413483372221021331092925787646216634370)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [9501211932943145582610661280811159925065486924,32470107067667943395918,30506011840789485334709264214954576,30506972598331164416485742591906389,3909597323735077462,249912470448704741061580556596462391901,3050483746679072898637832458846,111412286055,3773395996563080669823899800168,696982703574168056091517517974264265314923,3405119383647818351,3763492480381300689683561157232,4485992096752210587,162183665868291610893845926274540933799,10705577402895226992347561985749063910454366889,2228558062140731386156382589669,309521907741522755330183932,3763492480381354750475570647805,85080571636514735578580199012127511352,2466237714718169757560147809081,257530126738967899341624157,77833883553200455477940185570100529727832230695849,2468265072335000491,9501184684432953355726401712497329329333572570,28558900489821458225924685060412379,301055737060873274921718749,114097165278,2828570663970149343,305895130336702263264809957,2416686261009979831326678324200,416356246420062151798778421102935700867257541417966425045801407477,2416686261009979831332317598710,295012731510465797989471223,295011255230437562432754680,2179001770368223919152820294650,2505892906980521278515057791999]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 206226349499282046020709534133427089910187015738720765114789159837645904441935550597229716485848492804345502172779566000520335873076223522717549950634143891077532266892468104938808170507141472008985399034632349776122766363224814071447506467469839624656595146014251709505846329406349116025621816422072336496281963806906969380586844923918298486569887895504124649595522301034403188957723494075371249678067994680033743055843307758078381743284110811740622738632533600632803392783426091619789212860278830904515318552733863185408512324070502365221962150386935340359384297705385003278282252500291970182391135814709645303353201290853215817663959036534210055009385172002734198380060191501256199944929641757477954639817461948315111245597549715824026524312487587894814819668913815783558903407232387832954828223969397524450522253294724753058266267526557513235608497659602229573204949642075605728434218630132076900636651691373426807473071271103095980709791610953694572083410546476033970169570744467988788330458863888378344564709646536698924340645362042224594841842502735819592304756308763015695751850250947183205274166470531178940241444250693565981322823691696447398171852698483311723145129882798565233000964832962075995152611698154190669778364760497407430866246183830534534046769201932370263489464330330926252330227223730850244353342889952152625467997656052400292951708585707060112600470896749580596851160058488337318974575872545016849443970385749558865614441654966077442385871450886706629173349704857640662022271573373869185670621382674379799875027035418852750666834876511380611793393781006298979613750584219951211982343627205812664044903721494887635918901663090040823617082153068103170512979989955041594585513688050798067250967666368669941329499565761706444584062423867902830580763547626602448226013346866482538255111079750022538211191880485104831701574124946809337179960052297366565389571184172789957410261883320815420099802296889221381692012446959531883383894507411707766246038390104101242525385493261501588123909935357604511808872650269189247062547299436197215534325281513784582502788123760542928152038895882666966882773709867377798873174868721005106226092218437529245004603018500247217389421234011587239765755802487075550608182224969655441657745123653122071918856445504134700532735069313122852161869198904615498642975289607742182653815807100553540829265115444707678452408678609944801730979504138236658063121904106446849905572640126701879775200943989462597752398558007229617012235584074445624426045303090246555072214012908150760720853994893440346470323826621641923164899897878593541019268052939089287450002082658962435989690172680628629654482024529539348264616923746228464537030049202228200598902912528989819996650266271351612934611864964071063638560899081137593681497637992851018618056784777700833537769763724533260742751480699177947516024102824195019323584374257041161122478185270216451165949)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [141578684515252012563519324544325096543,3603145811899356256,295005647204097169408267361,305893801522573226440397930,33207976830610420044909,30506893365324092436534248543589492,567352831906936,39195907196,24795162540335207421053,29517817253581004346494,29517817271173190390911,29517817271175069602944,324003336069786156507731073,30107896891158669956226,30108185121534821667971,30108185147923100734596,3134852824983639174,3711348765417247880,26861305980577678693513,31583672463447323907210,31584104822205959607435,31584104822205691008140,32173968282603196322957,32174472690159777059982,32174472690159508329615,26566410312165588341904,33649960036470056162449,33650104151658132018322,4143711926126646420,43978947499132458472598,3351060798986622104,4215751927441757338,4215778316257694876,129756600833181,402469848454302,411265941476511,398071264023712,27452034198080779261089,391704363136410020340700322,391706724319651455163307171,33650680691584670012580,31289353326164871091365,33650536567599693698214,33650680691583862576295,3855534333513405609,4143764709665117355,4143782301851161773,4143782303461774511,4215848693592888497,191337842971826,200134472864947,472847183615156,481643276637365,468448598135990,481643813508279,472846644647096,481642737669305,32174977212080062010554,52243088967314674128060,508035851195581,516831944217790,516832481088703,4215875087778288833,2047375332365407694500056957029581749097670,249914660988658786462498758542601786576,4486062474086585553,49017520290318494168457322011097858258269903538476978482779529,19960307800332928413392562725623182,49017520299304172279199401833862357777089338793527410919544285,93547479530522019664624067250888598668719336363489,3763488852275532137509664200162,2069153403604909313644324564816465576990179,50021930127766323582840564371040575269749028090340926252979691,295012731618618168333964782,2416739460830457272853517997552,2535609513438380711120368276978,124966597564477058100972034400593419361764636169716,684598596959159618445483360790274929213868745951969718972637812222,562811576001600023651666306538147219318345180894029131394943882751]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 81935453726113477111376684682287676392456976480727553971421785519110070400197183269636050492045469600443015580852424283203506176210422280340222265951188895813072405602136159241007357890666813932411175606993394068267374227244427160394107889090831133567357168283596213090093019369335097569547377959288086755519110441433324642638710347721379418072572517138729298165893447914227426613348116214279833040423839444098362647114022547863202372772652250794091245673409933938821739123420937853993902279334657198363139615970866187201189646864901507432338486270640917842878140246098724982973148932003769189754975944109842338808877608685921590465152273278296602873466957971483816220781529363153912655074653422445534535118166034492005785004072356292576301898688462262514110175215452699402602507451375628281013386634604431618179322408142417909763804379966353470339408153387011977495390171979995403076614535406986588697884036152890078493264197523641138599630601896025078670271050322909956579825030586649566774848257906399692053870283546459729537475151760589750139843870639438754235614949638224365386824677351981649514226695793541496033682751425097673446154145361611176152431448535880876280520238031013222390545895292556920170790503871053935548733372936848895025857734659336289733177405686967965568629673198567603029382129257315470908821374552620358813174166766558797561246874369377963331948114846395461734738079705760506132095838003007210919138794399732744523487105146369797342857579990659141732669427722664830616806399352572893068244705333007753576052575979507310097880235162189149979470431902281510021372884157632616588840821968280559379506058455174114089364798451279421946392238269371820991636592079410725621325660355751201614087295264102718791313979810268175482956582504559708458313500731240799149813660266542623945871507897704852319828504399002626818267723782972778562885804063917908927177297494978585639408186537451226443787572188307076257189877621606257729913082562690126065974010461278125241236263905107547736438774688629877659531740823422473302409570463257918864478498269536905215008692027930937993597305856169418632942885492960801783208645264622840726488952180371369096268269325684403683491085176004889486180871340376963412556181609819101059309498536554982630011364380629523867135258443336173933093049885508983776908628048236485868637600701802843772137089434008291722418353323267915369879753893702467739734553769802287015404087067249155750659778409753015407610089478034427013651721338538006526597900538891459158572266377919697745561694634339428035242337564926669234553987095920693749927379966751803367622820384771331532901476488118712302569410904579841639694627968399504223516770028484983777473400951032606364652175420141618496951528397233514018947686497963350729577504912097989895081312076075704914551257302470696286078636635582580176886094559933951412008535771399901692147916413892526544993090902712602932673181236817986483080458160175525539110356755287069078551407165128975172164879546835776212349671760664506144691894463479658305480364817539860500277509037553094546)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [5983500205251256596994246921889266245459908851499254224518,2416732202847744546635873949320,899405343495817,27747505066844585657975389919942283,19797870205724148533510801257305744,101211412130,609134273763003,101557443197612856434628284,19798018802064361204413032713819852,2149321438326321377866848048848,89161413364885015682697623372111779242048186455808,37635699906033354151682,92082575108,15178938795116101638304543493901367196768079086903996485856473066639685881633709004562,49016833681418294042576890059220931703578629764131500803823524,20203696715578226576073574854596518,20203696715578226576055978371225513,138856394134090651218749632961140965422449468807086,2416692306082340262381890443183,2466271571725911845520245135280,5983584022372655480006611150213091891292330515142139680737,1845483489372160268582835140651010671599071111238367581097784888284660308238571519]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 295359191936582458402555054730855131956707520973805187138133075146676518559987126263980132765583549653305299700919209107633622410692228753183912279867194449150959202439920686443559203613862612642434941555146559293015389958061913249226488462641963072068648097599821008380950979144589304767047540947427751722392011870067235778098393499968034358729082096231659203459052384767521461831366006573363570184567595019260171576461010695168467897883158834015638282127818070167571003886986482428090084419539134947986446495334721351328696029151838595291724427831538737213769824282685334664365254844513293445373572637652183092858269609657167857571293028375991969969312093710504255966703969601544550525309330895106210753112114432972833174114600741665102352180796333162540909820008900818996731316618231500734911725645197386472404244447898180645569730968341500011489895607962862208163574192473338642887654652387026412152206376955507586942475383026580386709600144213233521174065370250398962819866712344451631501939023828574405860638259589746453221903525658238160172027738591629427674983718969384726321364838857866009026792633941889769544560643644762029297177591157764236937737947143891051928205050822066373541557976395044580358931575894705030025595507413151085349586117142079525555524540235708805718576028866759297003546222454504907178401888402908375033184445182454170118450607589444105059228021444972925416390272784443531100136076133436308332611660301564194189002674832447418742128804083605105578985988237549722467719347091027500904892796328637184843782469637825072684321671536545166315852740311969223758245537617485885877358159315822179168667379468078229769599910579720352184438355421923654174125957043955492338007206913186070304645712673860905510199079030936411750152381383856477209283402814033744172883232480175447924622414116916844311657946256344137736566249586230865414714097834629727600689936135925064882199263240030487382688120441077999284667630057000389405434689490496484028628985230482726009947926134226276157397937752659578759825965149221868766267733144834160928107294962679614761654485152849020193724819117189439630692392095660757480791886768293721423170357420503021738062366627600815091415032587060913662708068802780043772094010854592788375623261510282999399082521298137706165895675135513956278792466210395344796062518023211505895467943447534889741420672914666003206808425773686719928342537551413911346874194734441231484027634205007923807275612818195591457440159111098296531224198278107482721034928118406550562924394175087772906340265245033451005522172486042524953603890307592854668742623996422446104935283323202573018121429944730948910543818791451786776110827382645914964531442603661718868398069562200010359631893296820456121783244061809327298548505983207800814852283143884569977011743606523963130320)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [1393966071681323238699775541481266995042336,2466271564641497293737410828322,20771713129250330392972684065052710,4139811735620833014505708591143,3050424501049752422387882793003,2466271564641623431916009691180,3437802979713632036532665046259248772885489789307339561356909513676855,301058098604371898172446776,2535609513438380746304740890681,301058541002038669656856692,1938453072505124126963317885607733932497018,3763492480381030438512956446848,459410703171527897864083586,3763492480381300654490598873219,10385851615283155049269660640614656,5983500205251256596994248138843750820872843694229576030571,2416744296976998177242364418412,2416750341606096250388237949293,30506893365320402961618717065877874,36011990053599193241973,547623098325366,218002235469401622465695805461166823799,4060598090105047969224826231160,2466271571725911779543372437885,2416750342048872151352795634115,3981650504696469965,275160580959274943604685319674409392591,16994496445219478692866010967479810858715716057,401551526218289101304999107275707128549081527023473252132816132594,2387033727768890689740754295285,251482546378110312668207606,1916587273921850910387040532856100833171963,272039746142385536235870718,113023687167]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 250470274692665460152819274138386005665323453062538413574401205262258394466047042513155944799346069833289135679964609357304136457188542361724503288125006632946322466032742269705377261659567634451409645696998873657781052073744862607752469997062170718347527018219772152027829586798965926335515933272928269151700591811728307933086847987221221801035979733847340812305992706486027688973727033854178701906149706598875530024883261848368122532335322668945044498021800249854335506149347840146946236217970240015349201391190049155745395733182647037603581776972408387594849763927442418872581844388946491244630224954974483665180018055518961683622343593120414569964198089709049301624375935787348680539218112030851108491849511715190954411170449650585107715301590424950312654119366172386607662396455663628066948233018347029937901133289755480182500818241762725894052910823078681667289990012452736689474940819053099912345839948413270767214141624905838497398430863033226807821090154236158900251008845007424517420402768591164937090702415274352203422931873579002699756840177315450828701794481265993981198584008487902278508024727815047007588597118569672753981897254858667809507172349576288406362347408089016450397166436867623752387492936218773876869071825860055705382008536152799192722959629827304133189845864801781779210905800449740001569608189402447577606323005340122596811992864175036333473432575075735198353351458370640960779174941741063174708508544981966631888969244546938725289128636406871599031850937257287413683532283250888854629688904038035190869891786571303780346000123351999496828285733604551936872946983652277572949035228363825835225723323105669841616730582182580413205142263385996361229888671613902555534974178444322787874923607058937246364877924309329274165902435132976415667227839877085693157670653688283416170271716393944891432950081199356362083223908448447115741923249613050802244138988167874647711237684345402554082552910853634591547829342313454626738608596990437808559351752295660848347751881692356370902958088347472343635966264807751198297887527597852636152683997845271506347448354720166545267517043402663152413806425766689297002072609145626128299928354452900222678360570403682859659790241719266318731625549403932421142500265492983479129668436730477433017933958050540814456307936193571596692882283653936227173893696869574652142029318101497890690792795919292036672781006855442625504055810609048255451568104485748296330330126400324065654669250425425181419379715258890060856926260911755644444064844366453388673851577145192465465346221532326029483444350287753543542579553167521375403573563533740053840481925021821513978287247520111800659429727512472307267705155744768134206751134769686450955675418771708122411576567616425148245757573082050722880028608048268331759849877606420467757520249398673335536371375062813336788221042252302785120639231455819486086959777457574839554150473830712651208349674197719239515209)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [468448596138496,2416716486811801317281138252291,2416686261453242209024809802263,70524635696044376831612986040410411586435039402568,36750256177291491482185,194660228248394848762763874,3405101791461775978,4467905097188940442,17282326481147610524495171723205278,1388496958548881500465190639003944322734754,20771653702083816029053481523878563,730407739898835033812774431011200051376070753740725016,9501184684431898710045929967033930235560762161,2069121502376488532262019579972065099389758,1181601951116881242091386101238852461435718,162848036724874963654993481326965201764,101553901350693110162791269,13737890662200313272906749523541115590641064806,3723878398533872666537954483047,2047343430893508856516154993875841633622888,10928677417665536993303906022194065766782999447,4248716608564269051576838265774,257530126901150262483524530,3405101791461776307,3343436583757454944846057024905007418690451054465986079358989758143487]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2904186221135043683841183205193816922010312467421977305249227109345491895419066467609771698557124366747656956622928967873768242873178473582989610483792525114648340718411475414878745149563991701932980439165093731682043246468878104932321495975746948112726012986992452626787155011195785263863615395463559959369915333797071619611527916962242308193011437662820009602626594501696686453818256914494728430026959646406300692932470159646955067835772968620908104446271796258461393981516728217957669804749467189466478464405347496687465655045310768854708183661523179577093214751669724530249544116842687134507564891347007965935024267184566929757673189581934718655616240861747127970696382914001398569409572531560432795711403198902617406148138154693306665384151913957705599187678627904944016971861634780658521379799268123389624170990442548917560788897749643945368706508772655018364175691542131498159388662763716680824231672487926805272750528421959607244589407231485272714789527557251390334869438061357868275515775982603920386253330403873524667897809521791230952241659825441899661468684884855283357638726626212605177043616069792688764767779081017007881201348514113257650449067356235723571222207700985866697988095741601679407053982397232989885373882947074800095648252768718561603200788952987617412239002202701702083203553758124667853968777929447851376292334027580579309652506366058720647899610032315828440666721854472241066320524133077028665683309294724215409100402144267146092462126175311309217472828529639823666990761990070878298679009384204559064593587700677933581881679202587531111627535432831030074726457221038651765995950617355293481662304580875622840701648444586564218109477962632871392873841300503569554295007453136604967878564021571697789720151052144936681833888129601765472769071045379751511056390086613181346111703367720846244181774738145184727313287085596267716919286432742120860898611436453672314606527301225711425881765029847282931571939854552081478195911417010743297154853461533932732823888519282861297980911048370887808024649299732870684884389325677909978554523919297330693413862871098831742474476227632778270508956861696443708083883807553549927194378702280895695388854976395383111391923472272562786059682337898991598814669756143858986568593809857338608338386947077588814606799870878588026876092736497242869866101188330583603990365487892260569147738996629741474366473261073784510735816951061081856428779393991368061450829033571889119868883636607121485437069149737172900111428300852301203887492662611768196262862344232276377976576727558674301468943362254455877109827452613931811131545739438890020256169116339933249331349076388068327629636366204840336048615285372251538722837615427266202530322140415086426354510593340144343931147418190711422636470078234767208493926023788304434072584590895593386965269446277287526968870088394352568291877202319274445524962302)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [4630230433353636871,5223331519090638547036937002547347662553756788164248345750,297428516934245611226209431,295010370129103360006692009,3733781915305984529824146791594,362053791946310293114183997388138203319074485526729197786736237744,309521907705489559727774898,110874172601,20690533973234595540424794495196346,2337513710559841927693408279753,114634300621,165508440075380148787892417523900488923,309522350427347328759078156,115168025869,101209382158,309517775202462680950512911,2535609512109710710468713061656,37783526058004213341466,114095856923,3733752899757895970849162534173,85080409446555293239122726224929234206,85080409416844732296273599627350252831,112486948135,3733781919438559667069225147689,75531384962498129181355072063979795619582669048610158486363444,115169598773,48414231845978599564413793909713700388376123586621751907458439,169494257635361510844028435956245077384,218039090076299873274682913857936894429561084628179256620369863045303251377568,170161711675713076072135289223885757863,2069153403604909313643881680776333404282280,33588908374265346747397268000873899,3050507925195465184623451053484,152738340438469467284614626496440655161901146316211,15255386704402389134323853353212505493435358649,309418212948035252455962200676579628328884557503744482081928064677083093966274,20771415992205140432098727211343305,766325604004074834072324974308201933144901190461857258,4697625004187035872668625754036365509122004624781484293967382375149221378876787282185467487855048398223842813,170161873984538945570366963518489271807]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 501642334218563773230809395509403814146464822404165509610884876360398906828582179683553845981018438542758538057263831968412180200650087608628112275139977739498026098932522142678179548790332168199123726336531367141783623809238745295490401399765869861646985580806126512510990578497898589539510838488692340641668011257031550967872837715082124007920600916893264304926059217355894614128770022317624219398096804627186230169297564148077857795863091324290826308836272148685368373061266466088016373815038931876722514914224161865211973239529141710009784422607061283044500634314354125357747804877323375890783874815885943623300849784892687649148507303425078181501339781069973018540067068370149966412448874050577196865147786278472325732257684274412643410766425484685350688117349761142266281682898900510298629632160812404116875794111560230740020342301693594588425448755239433969985622956623334872663156894016580218901075567184587669717301517706513081286909081799113033543656990201353838861602046779538616154294277724398254692561694963206126099368450280039815803541136362632836790036058991170785003928137338419250543584159143869699971302459883535077029619127450479104415198745519034000829861941103111153956365338247968038994690138536290249931155090984836095612861501935945101108972409970419949998223024729241695507026684571649990609883815391093759091300395940234693757086702353017083703059558165454629881618129625008159591548549819907043769697776047557366579733697132695675124237037161350582104694358316689104879252973277056130084209833630881946671942925607428700645384368183128939198813459627206609383117130962777817001360766544932322103121999720254292198021682082021704921786373634497231729115867768409064406806051155626178104277563337111361757316544367270850977828320770196883635341726940051223424776864265474383086004405581714418598771959938350117829477449119981619397287397568187466594010471260621510803488996425337093065737429514744718779425920749320729027963614028315014103870436235798138623786063490948224904476100918289278158186213489991926371571483523519289104201989487071815064078435148887357067926089433358530020991342054815049091094297092523205225726003463675933529172188485242735154943485078402907724476553973565472175384413487807019080817302693803482057253584023727558911729725606365314852011042774890773632983401940582126558407537581511499068778159438799463294779619839562346521438207480137557024606844127847107925995138688427795411350792582350729837275548463523927968639677389653318791030567579712926145372428216130238236884690603667681704406974928942322536317201055460488941441416574994921221862255779490734318849310297250324964209057176488068427139995383682602531995246734357227369674691775137682184462434197109116336894345946524434814420454988916827018371964993927501944232982714176780438602813011574078216985945612075279145917110188244093331456723184735029768992916538368904938072)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [3773381491076774974126438882934,3451289530244303698507900294531626682844394423073491786335606985072273,26612432974071876165585884099518104,362049773841054914220152006186645588849791386441443601366910115489,101211872930,3535711512562530955135843835555,2416692303573204730794384957093,20771693319789193640304440762834759,2535592584787088904005767176008,261155133526665655663468361,95841591115,2535592583753909079911220322124,237277583079404843588110059891242180434,113021460307,102284042068,696981373615926288814909220071280999538522,2047375331797450693488095628601432407678812,2416724951801295813707712208735,111949291360,5909940405039562068297476650201822026924564255849918373729,696978713942792046971073328147257774088034,275167477691614204853775309866681638762,2965944657397019196655132297417305372679779688687966918660350239973358,3410834800702561859942911603187073981036384620871849912156830663221247]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 5719312445462842981472853924196081417487592367146286326472005037647117735914168602400813727489334126661084050123664745136642134275712475661419901316886334978172821227033201045468696364582494707261316953227880284891235438237740559807012149922957951902828113730653295504196133102061684643037718567842699856050555411349798001580492518730324931473342737262904347049397819461957713488880473262835025232490812681317262693373280965462161127588091928020581199245193099729592805366444814566132392441879235530266383016747939416458452072824707006558648121376499590938892994671352193906960111278773860485156830044656297181848095179710987114620065623144964532143089025606452659431771492329709249354144186724996437828448487981380344865950657564463632985796296878442398739788643384389702115019819120193528135293485515321102543214875339156812863714111949677745688994985415350620351511817854844341586156709154900903884106412829741760306352525869553107995015546868216220092224887945555826463079907093651960325511978603924872915760633373553356672296380921373645046016811104914689071456019927579890912640730862264704659009044195600169260236929024444126649885952777701691053110440089651216811547458085257325428635208208856060436269175916559188631609943087039970218923936073228417219326434471901523686343708109876479344810034546051927718628014106932806690577199112385811271837975055338203766923337128068057688142881045942225356523793348571641328366940558289585227859743146398877806193284101153640213800757312117020893533637422834368836718759615786534259934238309647604156206869069196340373725770857528233157100808218821058792427429947807490953891294012878257101961721887697042214245549243260652138743748259662557955322225668493853874025786552860195510342140833170608265749918599145864988277579006449916129582339938783675301134718563686510124413819617451498084060053711390895625016371839247772924720496200504643820722364780990717069589891035783340975399828226191632455597579361748552648074396540015602658468128637177682798092620769196314395062057012111825341904730458104170235810849326061062915897016985825215930990026458650560873379730812428390931914657172682793998405319387068498707993223414497366039263533087306707703250014707536539302895188581310159630704845935106764564334497934715895234301179157432132479235876029125347075487625253085419477750110443404552373636772749136278349259086443381095247128803432266690170549307668439837097837702985053322273289404879756250325351462294484816261908747082061046455769967551148435564138507172968308788278101213051774512313193309548932287142822933600475495183088581047140688329021541767273556087896072265187121073427069520433247542762160805506484869875547563408174709613720023347267993173311068726023322474617716602794014690671100226126064672989)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [70525884537775496818356689277560648221315819020425,3387123645014479282234062577851,3486301506421700763510507577536,637599460694630467690513510229814890706200709948383497,2466273990020326953752115192086,20771653708129330552812377542402361,308312096280054001072415115,1911588588438081488895001272717,220753850550859029701467563077493468631617395602528159080749641799217084244371,45941421001217350274090710968386725558030725432293514973991926824049975707,2139403405146746744934171713949,301051014243997462827770270,27585552831790244359244673040818597,36750112053307322605991,295011697808224134318662056,308312834257920928134242730,30506001942105612290022095569297835,3763488853161065929439659827630,301051014243997454774673839,231611678348548056914145419072022524978259675403574139021539758596627573645751,110876402104,82955903417,92084543931,113022509500,91545838013,3909566521305735614,3909566521306522047,94768898496,309522350517476503427228097,3333000191993848259,4558164037853520324,115169993157,91546624454,631622565933907760608991022519300987167176,111948767689,101211349450,111946932683,279293744178296237845062093,2505885650621626557101383459279,111947719120,115708043729,543216461881810,268413411711560621195207124,305890702523649436389351893,413470488450011326327759320,538817878434265,2139414284149948771611616125405,538809288499678,114634432991,102283256288,2822658050524519784743469720033,3367343204000553657863777165795,2179007815440115920856705540581,4053725690921361894,101210300903,4053699314453062120,2139419128709628192471013138923,3733769825604958437173826888172,2466237717226872897385677890034,393664624468467,372358007887384040822153717,411048357058066173695500791,2047372673909416101696358834950747172676090,3477168178373075451,3477168178370847228,4630195248981484029,305895130246575287620772351]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 1173186895958921053776571123874347073530750526740651011633341508265249584000125863270444155607585724154446071895549174608074027132289252947593022655286922912091633992512508021543814975379404043542956974057047473328605000877235824499432403040611788310106936477835969444326037149212397953764494957332436202973922988283940354324628681562810349349956662436825300975218972133937646929240291809439678200191747591393970442485578805782618226091916309376696716135901682463782519846337035926423650058704886409578939625488566666825681317355877028352657609313667570671718641269202994218531353918616346552496713016454464384806320808273494841859270345451292427037811081648035000152279363290030748754622517406741745769222060935645345066774034138326487840194501629389343148188580355579202432244458626524229382627311064063641557912800515001101457062339932354874454413781834956763500352406314710173224298027795502539453445219246082541234663502392006705288406091533974738024985724134382142147375638147619824782492539680482431544994604329477227489252268837226205639145727569484028603901536004969004252152360000712185231259519320050924316645766759396070135370614131469532042036914601005032395419641231993294587408012863021825864685621943938659832349183879005855643820159370923469216220030370492021986505806038954439918858349785784968213324146003347019625121708336790407096459828321119937233380942739422966714887232354379743263312307464391847745699526461012021376426068118949503245412797323328922176472626624481608764600448779759235648608649280104558465391902062486726479860461962818945983207315595839519189085799825535666534774373006632874183592222169013513274909739473583342529210311179223352087112179771447602740101589763130671265738548372363034472204602712053789231975501763562939741359775053374471569436471061838531958537252447854631118536840162240877737382026073210056002948772282650215781846467729575338841808728194209252271389105917375698445546710677922645385840209783286919208338572598524232890998597169852598235844726239161730017450265261689266046851963267909159269139896477112226160875291577492420910831884237083803973821969883364943633995619367964308975915021264740008133084912215710549865360279243149280040834346730062680791742258620089759968055506092763363920078955414362832496787832765867850392256303399260657867454265074784108249574969805019282345900369131029297034815990901443176468692623383045092862335036764205555253495856208434292551103070925905959304826555157913070569918169532806290721893713902072306136236941693875378835241595579334885338091253725439376888753021387497332737228955985975674113895678875100973192400396270056067803355894514990667199902744839320314034493310015950878429083150250995305587335211982491818491857226771344665127140366469928110819779765562379438022174929790325694221967054771223210982631136607215934451672578389678581455472219305677463261423419267312555329520790824018219925537336736993392724029058253251602355594397015223203596524670094346978665191694595439392171596661916188720)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [1916638458125018507984374061391177277514241,308313424607778891958723076,94767063557,115170386439,3981650504697389576,116241900041,4053699299419365898,305885389230775280165593612,3733781915305984538622387298829,309521760131528172884664846,2386991418316611182935186612752,30505942512520507894589773817061913,547622561391130,305894982708713084797329950,4053730104537195039,295009779743183624014012961,3377255188124370147898277372451,85080734143383198393100473984323559975,309521021829358072054555178,116241769003,37340551996459176796717,308309292032646041167405615,20771713123204816301605542233121329,516230216621349077870453299,696978714916476474264982386933970236351030,4110115690790947402684741460536,327668424647226,2337496786336146917072230195778,111409930819,91545707076,305885979526554850129715781,24989127021736596126433122361942599,2535602258555117275268959969864,2228519375481486008107172143695,301054408372735064688075345,309522350427347330101256786,658851137543780115003681457103326474281568,116242686562,2822658046391908618701372400227,113020543588,19797543371422103634332423969350261,15659604967093457588579049094685303,301058836167914263832044152,301051014117890070554485369,301051013685478532941750907,27747495163324271374933177840476796,115168158333,2466273990020489103136084238975,2466273985887697764501454627458,11107099720120176975757126215014334220005679754,3733733552221550857218802983563,696978715159736631650144885105955707691660,17282524576943847496705151156920977,295010370147111160102134429,2188929472002876404135522214560,114094940833,28558890615315806443604149726618274,15254194488525728526929091183092388,18256347678913287934654244387070631,1125508632103991030462686182256869025419969172814439084,37783417958417406108334,1203380024952541197647945583918601238225588,301054408534926234663264950,20771544739177414800245473228104377,101209514682,4125695326173930172,3367302095947641991225313731261,4268572012277268817378808963775,15659842680596105442085650321679046,18256308055159443653868521228509897,3723878398533872664338930377418,22717170371062338806881139238249163,3260977809439728332,455778612383807453159629517,309521760131561166825890511,170161387157154585189711884206973067985,2060181287704392399250813887188,558584391508693,76513321687,85080409288095339661887417726945338072,2505848169197843091267099697882,538817876075227,25070296340731645169339422460748514,3050435380791725033106872869603,118977832947393811047577944239087690475,85080409288097755299539031581388317421,696978713618332922894503631152354712756974,637612614700276879378637357791440585521858593264640758,3387150241382492785279350121207,4486062470865822456,551988664083194,305886717450398385488667390,170161874024146978508079233787874288391,34399838300349620723728113476444939,4630248025539617549,3367340786149004507199608333070,2047364698541441415170712255066095569478415,205376111140952779020607747143664018197,35274390528624593085206,85080409565408419409273415886410097434,3723878398533872664343494796059,137391190420599654524171460926016194129685206803232,3723869935315049426208776004386,28558900489821458297999871284519715,111411503908,3773395996563116707419159274277,696981374102783342633197795423546388783910,16815404409903687393688016553646282997443994414,19960169131705718057456368527975218,272040188053505202720514871,261158970233148043407827768,464033369695033,32470161110855148249914,3367343204000643734258934489916,2466237714718043645774659855165,301058541290275644221694783,305894982708768070848750400,3060342538067312797524101571393,3763492480380868238557358760771,227301668694507496554767172,301058098532389076026008390,252578308395567444243251493329087112008,459410703171492704633398089,305890112173789270858408778,1851340786573205404646491160347910930572108,2228553227175755047148752347982,261159413819881673613484880,276872497293144161027924827,92083495773,631625224633317973171051116414000811090783,23041728506157336133355975471407968,3377240671420984715371491238754,4485992089236022115,301058098586432271553438565,165507141783267514213567019254441714538,165506411458017094789034281427580101485,696981373615767782922593417160451519030127,4630230441943573360,15745023091536398202709564798879574753651925880,2525669720921750189614031709049,70525884537775496818356680808585900373838545429376,17850659854619059009275737274327937,3981527350535791490,33650464503393553621891,85080734143377154207030551772196119430,295012731600610368238527368,2535592586410618537690994746249,4228943418449380394298445013899,2047282288190812301547500559860902143992716,241813648884704646470443918,276875892503018377040208784,2069121502376488532259658396730630276260753,189425375231147869802389764286326645655,2900654636356608921,194659638096833835731788698,696978714916545807370400921198742957761437,3723878398533908695342758241182,308313424697861878548538271,2535607095586705494855033201569,309521317409670403855229858,2069142770024421090913625362110526580728739,275160580959274943605189786606227825573,277154422952952317414545497196648342438,85080734133502650473727616095751119785,27666474501114692461457323891499953,83086567383553278262497110602514604982,9817686608908242480069699531580347,295011108088938316237153213,20528235079903912113953252200719297,309518217924320462598316995,170161711527160271948743985524848075718,3909592909584802759,4125765703511385032,3050430545678742395942117090251,83567031604710905921999022505015548488312690040949052120277987,2047284952002013639084030076255025559806956,32470161148255189771246,37783490024808610931696,2535607091159018465829089354740,4486128434318418934,30830500685096632955806379701871608,295011108088938300935807998,20690553716194776374745640513446911]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 408550891076946081149540449613255839336717747532439603609643347970537521706292494886073872741431878582239034752633823941635690893586197282896647026126192081369466202840768667230744088560326640251888548978772284960291361497418820889313966644040231159577718480421500175434516623399820865867172370004830322552045472508813961340064923221059757246179801965708887608677541743359622163924313865845564461838019614698366311575381534839729806202812674568006421282330645904140109995425476561083124298222567450083531279600641130285603552046877005509116197280058027414064590544803923598060184637749229797734135987423702897029373838847861268966451818648254591916387796947487530684014335806150934992153336374614515686293335315281879032053413861369020501677972482922776480375282112947232750012619052366023476773121508004742126182783567632213635810908876965840058228349774426853486992819484259319337249428013760812932750734534713792238641468424844210589684032206889847663106804180812913621060967720781420002712025366213915248380741683077995763179787798886531099454034019286098696653574407535924233792114513054650606721947617464913586274368785938756202933014912699346060093716456583944331786195425228554549657154202345450824429404563213684958636562851462196780232615720908739652357126111534984019923672757997814657976317517777484728246430051872884673038589395045556430586204978417602614056681099773944290470892768570087798847464568386338116307112944234750243074129297877787889716174821629344274477413326837713792379542606979966745496075462800963849245543518509627721345455897750665974072068988402745188324146158635743630156453821294540125414019019128487247562483605311555649295038222585196648404020383492850991827496002368064378459088620928460507188615170647014296540026577344096750268326485510255259377041760582536212466323770786116481134507142862062753302518896899136357633288736444254584840125746463012545285673726250455737173917062839623875949719828786367719569302299491776012392935206361265038088965963204239253503704642983623580253815939305277055541498209347482727884746953233897500964832458947336194646630891308198975332540053852924994507236972782862007737293405736378359068611325594027013102130807350247123211969376419760344549015166065117600198071544281040474432712623888448077404957568048285784932790039263704253964269835821555684916943062614519158811018632631323309441914776599523909147812249308535424071548390990173651275434450013355220831235360568636173076313843326029319729130422467371000320782074999610925920865004928863827682501384438168487719932805603167400364490488964097810494596223161300137895750590604209719948347857614741684845341796127350702653205294607682212032029705408327542474483283815691414008244623318451505396411707994438768516082314910670957436131988351096899032989435788244216181761952041255777229706374367131463332028121743569478858828312724937747107892159669755641842673753442995823795874606173358265385282754213049033598305686018010357617952289075892433041685891825218952592225377778106425589536652166625924110315529817154695549425504640231965515991854803505064928805436070436468292792112508829977381712167942420450381162853862106105164145453622073152685154113656139679460052901068866861216400714991613331499442225586620548367743648275008564028503661641596033844231362928148671659121504311054430432181693843419480440673722554269584083240416656582054002964532670606916989359228929074404948337447434805916597613032726937482561130094511062486484074654174045411301)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [16771407327461332594139393022149968706108171271,16771407327461332594139391546356399613815596046,33798488866542830003229,16771385549389606205713556529441638531110544416,83681005232346111800123117391014163081889639474231,10385831803406527768505412305593412,10884026937243248534613395312752691284942169229,19960208737324494452344765805175952,2387020436816935488611519833234,14571684290485456960479393355272225216487199419360478075515905086092665738994315830432,5885456414713423216697465503677988405023490290572708193453,1778770054990900507870818829432967661609965272993279684152888328185780138420610226,257530865419563517665387711,1393964077190173596047091837218573157541058,291385068013400438760285379,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913782986,4477420021737472592750113399744010408274358946072777853689622977419704620525512838394837444865122818360550658,199393368086580535796344335724540634373,2047223800130499298846135365848633000633607,13661028604479801705528346209477792170845946189595639001358060649322953087433146770756,2535609509748473419240485954886,3367337155829698741366789121351,2535609509748473419229479871817,37635573774458804381003,23041728506157336133369170416411980,251480184870609704674927949,37635663831053085713742,20771713134087215055784415351219537,27747505066844585657975377033471314,37340551996411657495918,3050424500902124420003460687244,301058541002001273374516621,51428270743479997838819843187676236007865879743506146632541593,35274444571820121531802,37340191303813672117662,82955773343,58490900147502390790198005455852807585,18466394634293757363995945712143341365064508842,3367345621852282965716307158453,170161873984538946456008863840242542007,3060309892199630209352917984698,3723869934872273547238477407676,3367308141019678125708655863237,114096776646,5174360963117194696409208404110017364249683400,2436534410725430145578361464265,28558890615315806443604134425568715,472846642587090,1393962083591618358769424305634647139460565,225993748123297664182642430146966595032,4269801720039974362,4558164054496519643,20771653705711036570010122649642463,23041728506159402222755218484405728,4486062439458416097,15165900697084577683212991300057834766845224422,23041728497696921485452814261462503,168166571379957879760113825068170061289,20771653708129330787032541903136236,500954137036009880975372828121846432441845,22717170354137377278219939782108663,309521760131528181208065528,22717893329258782513452153697871354,27747505066844585657975377033471483,696978715322035523773821349377396588553727]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 30367378060320638772905295687263645642937419284221644435418193741135800284663625601293968351987981488638714214704397474367271054269544145844646376763122906481594818722960277002091898795469457697419795038095058280343821682099722985140699643750703768465153982976440933892311810525361382398256669930032856715550888345926462377099368736025020329668769339920406606635103453038714977166212850388985296676076726792591182256908605132173612047202246953248754440670221555625641956870914523511074209855809279193893854391748664558177006776754563899070397734693141567071021120622629408450727741762288561258051124269687677833572445011385706861228232956628925546622574104162946066451113569899869466207297599595544019098874481190014993894690984242430257295753639852023478535903702988187632300731027882223005033058642396150634107839613830809954742989136576272941488091941709874555209491700136523936860160957378053690268424558105366994690709201632074646675489621135523218340282904797753635959315763905243966892365000676073343816061743859882937572836799973773078253210555704561654996772396996521578880797410849887394775704065336031180929960367542517071042246843537710722259405404735894192321765977653288644420379564120079140999704175425700517119418517581981304130240349493551797150643125070326076387632908876559295845045534669161632728727859022716547477723001405404708301388411376203932361012807444806906080860080767374067559952599105288696503593208856852157195344549342339599713723243110141616773158981355780801644979467392346225112964990787718540713903646312429465574428762739032088628941689766529570454321972117082096358472624039494404078679028528887346770463197900485418493766485283068081458982217858897156472775739330511119710429089256835765997266265498976884496066262044773176697967773894419827517210654486646783692798953563796265956097926400636025469830295498788799629067601275035981390906054414737807525694723242995946412850064814008098005635373537471626504995240462680093891836436083641580882259272320326496247427998073539795908037367563195006440108492181131855347425986537793299360891793147068188749135256524008334840658580860036765457288830921006918945436243029632872180988965081851642967664786971883348412687242207738599399470881205305461172875521072767916761683034595286518794810468824217340871050603847458546872902599521386780956329016850716167403195655160960603410662370933359910358494231920223781160359548818581718331760860749775431972477548723624496696899330222511780107656996529969510386903480430871777465232098857701969049615792821011138666095030340532139294694731477718284017548466452832053980394550800181653376497454130421926914151521293312630334675257184927758426720127214505614723082271386134769989865584406485630363841744482556791858998632246427106551449729849258028330483208719736403243256556322315171905866678887494734921803960884679001187636846949221085179329014155398466265238126892697220555886285406363227555340096782014135677315395409199272884772886134326955865)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [115706865152,3050424506805154581182138689025,27747594198527414205355169770415618,512428528084485,2535609513438380744113234322956,35274372424054317786637,35274372443847674570254,5040556489931438519799631004106924892566889999,1377623212498373719080254356883194757391894,18466410986466946747482953167751821452758361630,85080409446566175637804836508893455903,4594223630059447841,93547390327539894691097195175040302224074012075554,27747218134252147844644,3387150244924393752633693906470,265991427100954327112656424,308311653612226236653708841,19797890041791246993900453969012268,3723995678507222218809292891699,3723877190198438995841274095156,261155133526670056931206733,2139353838155034741221621409359,3733781919438559667073520117328,3302963748040808803990238196141054640867736371615242264728456810079919,85080409416835059856608916077070034608,4107742508908586675,2535609513438380717723344643764,249914742197525363140272459833973417667,3477168185889269444,18256278286563715567167150199842503,221658144964200910906059952291278876208410247270009604483465335427158786582447,4413996059796023217,1815823523546733883534404599357245689878009509429624200396237526602162350026008546,3773392363734387113647961417699,696981374102783347463882910898697907349478,376365814108943916603616799305912071488645810226558110384510176274456469350383,1667580696882665885140890929401517116592175156037986102275720233549897131214120959]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 701237250517621972894360815374524492582779702702455183469664245153036522902266931736806730319874177192910853009365733645624497150463839011319234752080725906831863393252193709881449088075001265704181215615206031480931564060783852774068579477309627659997053812342664795241336253703502594913416654159148543829559017399416819890081168515708776646702940024026240246272351991543087886192313367906087810604683228350578746045112182921679166620095453655827330868200628379986776321488624826990322524595652243555681156800253096140155072885718566195208351378778659239806477480695202267939921246004185994448859665972683000678092870605412793870874136735418847296184379812395281043205598375121228075137416904062453041622479139971857087614212187185668008883140875354744713762563127477578681916253183196079800450172781946571537391195388468242989993974015506226144203602219148279731101880464270128534519493144764119127432703606416984898106454102099204180437859165825963611874518799031432894377364623951162059420453122382260472884701463919324252111297357129046855078206853297969017900131848584255878444196025920003264506017978111949772339705231644123356369384172898816713811538486976323091146854904935640418073209632754073119216169553926844619934258337979278049896302439516928711699792516950348613784428846853796849542438206224289368458029004832030096382784908119550529947189920462640252928156374664039508095775561523330767570287908857798977072559632429196101407636666060949503068307681528325323045957525233345767587929949500936318773109638226414839287248892414131179449005406745852949788198801320521530665678805482355802034398225646181094269778616337246285692185684018048106684942814981408107547880102752770427769194585833177454822648298455297760156620147223610417039646562001592390320350567739529284789060421578262628708886116350110081803680620456325383943174387768705160783077790811692503459479221187934914861300199407571485237534732051993514892636758313749299665604150045232819158971710341321571409131069826773700043039610046465174876501779585233489384381787706568185724785580509439402650206357348162881141687112885977959770072238856634781641951892932916249722802561924170367439044568657644363710835595788583723866166288556230644109628156053911890951650884194231971597944324647515091546453718980237265252580921963499651608462738095700506509439600574663989668830823395988697912046463489725633115985914647428915498543943605638220895594703242462546040147314804834943301909417488424919742299617880218912345397169278899709152231016978137247201469369936999987711772547604026497957756866147124969792255752291397381761375978376533825806798322896280120898214849660586443733008791948214468300453287426858036439276976208322614010028183591207282810142129857151238546838671731229836975806780872542201548135145800383967649281521288755741976240895716110505597331349836094)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [18256347675286510475810356862953590,658863766020897815031130392129531162437908,658863765777508899787310347042164147005717,10036386238300503767530612039314662966116002072,49217995226991306278369946559486219596539869962505938301757845,502932032605588156948687255,10385792148212051807656014795909529,85080409446555289696609179166680164762,2525689064472805861821340199324,237277583079410889398664550437978122659,696981374021653717518251031100181190551976,1388501613280131897311634493564652417067434,85080734133502651802055275002784917932,30830530399284500837738250574932397,6008056057977921562956784951579866235114180589484312242606,120903798879048162997316018,85080409327713050205361769213288130997,170159439788329008637876281516165343675,230707494349641414916213674428379384680269438414207965006264613667513026357739,70000534797264691563759062199186667185553947601775216118379212091612618931704251416313140905662097919]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 523053107366137593330526425435624609078796640570440814292383905407168070348845616890265145619142831124900616982465728693784245931309058982291882946945623034664920292700828001089445416445855887418376746380125989125469947650173165703437762119907755813354559716681488641002431248617948700853231823446740124912906676077629468701539823772470220017284685656352126205817487789530781178591836328296348471804044257653520977130807147598589082016153399766448974740523182949522463880273546622579553344696687449244633557128160332662761848241111478770853176849677044843224920038317035606259717995778239912629197960779568959644267203677024932100671659773321012291421093956950367123432911022756565079282401571025228661093791644967418372584214270937784294281392366951608134345905975870428826568423117706145849580790417495297562019758289179896825493549926971586203454855808828133441778222912352746626225271800418537751847600792766524397358654221344658832891403626736821020298399885293826291269062391082427055803108745078069374080692014605403060507775923237819542777552686951429609862701950181265929335955129850273391617935605708868441922817986260370470095972965219291545421143102614122849359447358830078030430453616710009707212116444941157379963567556564339039754437359884689023874195161902433731972796340584294556913018362955339632288899889102471191061225084705426169141487420330374152646300625257202096508938871865800796028790819203573745712478470523712788963245379811479055038659515748870178554446165734677115831878542996139016442842657330070907001683386170890545996890260958723912311080108366503390973429162086210756553908917444281837846489733501919174344201137249463752984107833762015730748298355810433594643148134569496324787828883244861544802344364416253193437275934637696753354884947192048106201870161779076479311167374614639485358173857150437802272642013087471158950958079565360918812660937340688738254464149169597051594632549204253377013125363732470389017807120753293816089223378824051450942919700619543433507360030790710373984936949145579933883886993559353379188901458204655782756236648967854334530175406323581988461336934310242600547693285017981438729472088005371849862561562566148531527253531303222142269579836469287799631418607807581314724550852778068685061190998114111391722758091529149026308623414719562895338087034733203865125232398488323029996513963723974301577450122037810911745448163733391431243792973029799185815659943193497264634832086747662794327752739237843594108884842291642766863740601587153307783227720838633657990278799939098942122019766343747128745120379652556661331690312893766003737718782524353573390038347026053073579285503138868882154263817888227814000342945719432927988153431875142646009777519784543191634637429229565321211455118608275663881822285471793558850045)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [1889955791503676680074578220203727873983901866944164691618485067353112005029538342,2535609513438380735317409573418,3837508939080608299,265995560126508718927522349,169497097697633707674127224990917896759,1225144804480041928744989503765014066932432,9817547926978122354813326592879313,308313424697795897379826515,5397292183875806818224291568359434528685370206,295012731618618159744035679,93182014885527433664596995400961677854527024081810,127330231038771996693803799196607081254967342410555203203315999660410916385040850095844329,28272990846012064411533829610753043687238797631168105281724555687469657072,230707494080027114195213328906544180722839670787573200185976742992083385723893,763347065630030303809874419675603688868570845250661370,763336834360294644760765050208379645194675694385146879]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 477997594176681765535783419945096627463400580990566805235171962600311852773664664817524148768910638665725740989562336095752033264323089974069842818276971345481025117707836599859047119942779932320439583958515682066094233175561388433861846379033339692462426911518809072827599951326689464176979737425108267438494548168882562546850669327407749696422478194730448494738379917623267218791303693586165633086828450026810847802889162727936179526828499357868168818658051920455930718703526729794027789581930073082774381053100212723865681480347617411466973861842234652833729187023746326788736601449827462959051922402775526668559182535695388310007065343467139235076771944181120458193248697634988340613286422116441708180121928947611444846216574545699760304285446493596172324429650272300580079782388988765753722514471128735474706797852711092733445675935550959482635557750661122319408980227676893592500586249612740575071386907611898516294664250056956847695927922922993340490906955514351760248457819134390981899966368731231229733090198399249086578853682638016925290623002053923947151797466542844295595130625352823934198740034323055007994915304147253247012203384779042209448627915332796030314228061725570172695967963442380619999322128420010521526964386143844521735820493202344153394992997310264844088313880085230557399371700370153390220462280390971108355987912505019164418671547221804133781853684926147633000520000364801528548707611747321083853470493491639941906544187526605993999670438535514794265633896112181056040669238958470040652723855411447931382380436072141635943442893607857434268684976352942856533474074784905808924528340563815143515868153118364636382814824115425314808949681875869563583660945736216435659623910215361385436523223742803790490656667762560636851738963403963741385987090939999540199133903277211485952453453666744607238828790608989649872872234270078099929532457831399053720768426278529062359597931661081882728785386288528561390111517915977590740282438424500308784920726811628189871423672385106175324562374726853752328694362980389738863602922824268741167809505777727869271534670233747597849597467608472728089829867611160755177182849874595928433835518297078316627987348823122222062380796046881105780393782797025624849590785245148504963945070484368563002623654050865908001545438417918233774116778300061388087379951705981190188329143382962401152322433432680899412657354081223815921720244268008131362345949211995539151099182732677244925081917854619891217996668213146834335005377040690712740877986792243755843964831746502356190139820098706260411993072717164942722309776280141464712421009674022552860804516175062746104496694078867024764650291577121299719980964944742638640383510474073842776002741832280208658356999859929344121738277328578000442316720510719900960491768535458075833346242386700)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [309513495017317664118582317,20771713134086034446171294494174338,2535609513881156660471224085638,35274444560822589336720,631625224633337783838457141342288332074130,2416730996873926539914798476476,3723878398533872664346716023997,309520579431803472500272319,37635916048028336598211,143573987109859426783292477270082628806,3260969004756774091,2416681425749423072238327737553,37635663806857926159595,20771713134083672740419935598292250,1393966071762383533127007692584784856624414,51227354376243619914464866523934265824830375018288387387960642,2228553225847157128276899802435,5709671412660369677701887191893852305970736452,6423311598550435232545209456174082343740190021,261158970827684766871891272,261154690570570116933528906,252570844993723508733944868938359680333,11374605215990840502853081248421217295131258195,16772022499487229543104469770582475816322149718,2535592584787088904004961873239,93180765929396965399372434329674339281044310207834,1529994602086104729265390968916284338384229,275160580959274943604685319674408873322,1531978384434364783204775276805815075799699386218339484826179439306360124696326867698919288183,1388501613280131897320932769589265196330364,20771713129248412454085742837116286,2525686645587860679074663116162,308311358410295443220344199,631625224633337783838457141342288332238218,35569538438201992588684,37635880019229707382158,4594197233455869327,309522645683371894986714513,295011108016880720856886678,295010370147117771401080215,2535609512847940792173610347930,3773381483992360453135567302043,309520136169443359844511133,1125515574459775812213600940895481980455807484165893543,37635699906023689301417,22717160465124173262914251028999595,28883300214535773545686455465160108,3367337157157936372267916504493,3525801946881099906468215401902,3763488852275532122107911187887,1290433822012900027748731151259301368966576,203565078921636998368712568297963427419297932152767706256722954971019129007544,2525669720331399946787579735484,45200429436972792386783459600397570282217474832438458381905342,1531962965046319373051250084132940884322573719805452051383449575868836977996809566283435748803,295012141214655439283826116,295012731618552189046369733,26713858069393739001288,2254113484646190218856530814700524784463310,130939343416618824950044408346765569487,308309292032646025866489297,3621195402294603218,327668424519124,261151591571659518334741973,29856974738309073029393002677153239,538787542871513,20690543876752105810274801710050779,36602664210315654475229,3050424501049752422387882274270,85080734133488141592878647091749596640,297428516934256610372693473,15254164748946138554231537517637098,34831632655246777527788,332092512808429,433248119991790,3437763482783197010497224485660822601253845347548711718920059355278835,37192869922289237241333,37192617700917553016311,272040188702045547884981752,10385792154261403776670171677896186,19797969280835569518417393873235453,4100212171066924089263160929791]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 410642658713462225792343011659613953797259286766284328737591276436763694241748616408759890859410514961916995759961707146441396598086160332845980502147545328600828793910372094767841062980262908997040171642918204587152757739523367092591941892443125036241228604737856147249967142257560720666108401758945737453956943822835432110999985930900821451273346238392821477209661576446979505855953303267013985028065901748630251737925827549143376577379150567078498896332684202894954388897505428407926166305504695000092888006875605045013122142787714313582091501826023897291224226839899868698610024010757139351395770307651732593460573378358752905824098096878377288445264692960961264265772356994424811194211371114663370867044956996025143897252088116113439831538919927309971803519076754529868347573032232924730613251050459119541364819783544735484988020945122394203870405430907339218612506381504252552212187080275703557097959666082018075997347633767355302295948592393422728924795621974345106350062331501729353558740469586107028184525889171819731103772188104590601470955921779259848409312706269641275655799635069143326239934339527857012660416875360768306730702698155953985769738093206050031345891433103773393068698740679564648083288918230978459857902351934443159983767732760307920993005450183049511838923654796647449643262247706130101120669724188006046730887703551023646988022445327958705794631796599770649315422172723543857501790185605370144017150238805152217864681042105343905192230314643749003375439251782933378442069841259787446048878714800593417058929005048466109075950337162230486661789324360713679659563617970532355323560995808189971522215679016623908963004896822786580964812594493624634968977421820335092644473919984662093817793965097282078428579186303458702064297465232628896043858130766461838884414047666262780428117004235649655134423062187229325277644521268655660679981249347479475167402897659871740916773643431546960347902126075944119705868127464750786640258540537891388326954193587876727440717112447563463970360762813803309050112965272386233408823660925242832222774346675511638884300351788895494140071852300249487695403016864141948216685548150842123556801801940007839686742013477538495257923968269567592447458285309768807360261010106051313106658209428514709544612754635489265946149121440615843500073034398422710529137750003286654398004927478065037902701773022772447834649772249390808744459301895101069568702623495217974608850552133448231474960812969944809461549879151307171130142630087525993409472735016592326352515074981241721190699001978687571254064423404608696807717350320887152565121153240436928534420534152179691796056186268977206972883561009157989697799464516672614139408843179196574275024485659337327013084674868650554805345473197317017647089058066655714361308180862117264002469643745169098320460032889122297687535411124210043681974395118532087280627936380112763424952088579521747097827420891366616691996252808120640223928027833751839085196649702076449298445251749010760772044523274854350866309070847726962268899167899152112332012560950298286230013)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [3723878398533872701730648796675,2416724952245188607386301279806,419648862546344490522584033025615058656197158022037214453639032510,169496123933995178130812131365122748107,33208084960996975357645,230706168944738427943082436368205063416319998542374066852145823177521596870380,35569466310229545758445,20771713130459698934467073844195056,696981371668339547112164735780973986852681,3437763481979654168143637514495071233447527326237878702883274898943912,28162158450959949860678035386325675877768130855722415111768521759753646046,37783526058004209184735,571203815931102472478476615901724938987560724323957834306674501669077068005842716659861060578616186908671]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 452612018494693793092255119763681334303742926430141162574067647295875011903173340054566200812850326994425093704210009974076572149300678460713364950768951820812958131378982260135739678549624731254652346100912913663091705358242570898385344266567241119368955803736774973546408460996950185174296827490729285423487709081867562039136080906157698710616514391100979971557387428409593755779095077909012379388542763514121672971409575790883281404948388814833189520474351364950378063053388800615340373591719599046551837872322001459557066766865032428992872977222411927552419507992024763559566233516993425243897809211216248220696344855667493284632821615482932288946335918968822891577149547720154880866196263568976534797679795618997294564178904574140750540469666396532070928762360034091775879078597405874076116996210234102468930559366056836154058544221371516835245797539670001809256998319523941826044145400499121806479202309900206740121323390292427529535214181310621998017500510426942472743680599698007316417659701332549281882793644026894222610127275401018311025200255725523848518229107049821362296013737773880897431095434603458622115877235567958598888366301920293151598167949652912641165457967365655082567795420276998183562315094414463386308134122114258946725164935935435414932949092598190733249091094276007681838277242160390213928524053053100928114812861046671141625851573831365165772039970626068510685442243986681539933307553763118899617098610554469999056177683934198887613258013614210201671509630193930011492440241923901495231506193672981541423508057506681344423691182952986411327329532502214184705500726468202604177058971718831084133963481624169908766493423856749631401426028498591247390373986880005360859693985381942398424405561092478099569686499754684776960060466097133515930035886818773712384218908268045417087460680385332411911900035933722830495361883528532040831525938239176729530422771269241155531560562291319983847861015241965254294084554025493894535060647808142412775912416534410497376443919730171621599550569354577786557109844354607644092800102212455728027805199408626999594488806178106022880982373012969383874190886974508935772007184787620723286962756480609313727240604331105694046500447156723415206437467435026865563193249308803886079061864575841949992541991718068627267145097204308492483773974723622626022354994056456560794173245520222240918687708347386863999190030826936320385085858158098597802251957112753879548159929114521274292707550329951501091856928541874084291811543725128419193734817144348538833286298641266386842187779742676662767023065007543014652088103416923735485781930094692475141859206105983269425961386631718530026297429539772434887708892577737190480826678083186626060226101160862197210211115793404950782643183638747551996344270201312114131496)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [419648862546344500388389189033598512507716368764848126708884320379,236971303337042981392003196,30506893262560675186602127021322365,30506893262560675186564740404752511,1181545458683631847794867498575861078470784,464016995135617,36011575443127452577924,295006827147071980487454854,3909313615108518025,3909335605877944460,3909313611885719695,295010368921859365391839378,3909388382436470933,3909388382434504856,3909388385120891035,481642735677596,3909335605878337695,4017487970317316257,2720464469087760548,543190959206566,3909313615106945192,3909335605876371627,3549128999011889325,3693384937729831086,3549129003306856624,30108635455094245339314,3909557724138582195,30108635386924524417206,3549129003307249848,45941003082534824581178122509151413660639868323093089179584801052565844155,3693384928871461053,327677014585535,398124011018173289495910646758676472454982734740336834,538792912629956,538787543920838,464029343166663,538793987551432,4197618765568028875,4197618765567111374,3909388381899206863,3909388382436077777,3909388378676408531,32469800785501563269332,295010370038993982719668437,295010370147111172987039958,261158675986180504375537879,19960307770094435231957507011031256,309521317409705596817256665,538793986896091,3549056431244456158,4269685152475918561,538792913154275,4269863279803904229,4269929250501570791,4269685155698979050,2416724942208124122881864773870,4197601170159841521,19797929617176841428231210399314164,4197618762345885943,253900693057180352771141880,26861179837974454251771,26861179837989486833918,340889142702335,393665700835584,464034445013249,297428516934245598341312770,3188794843964256516,3404994014356582663,4629973125887439114,3404994014357369101,4629964329794416912,4629973128034922770,227298716170479831587107094,2900529283439931673,2900529283439538460,4630107279459365149,1584749446703605406305039692065,2900458905031946532,3332927624225501478,3332804475701965095,3404862067592540457,3188689285478363435,2436561009454662877050690351405,3404862069740024112,3333066162691518770,2416674169685748197033971167541,3333066177724297527,3333066162690601273,3332927624226419004,26946952265777174287394178221043247554641849180343346225604029279891501378,26612115992504192394536138495111492,58831150421520380614590809015653246796559312269638,4629977526081433929,4629977526083006796,4629977527155175759,4629977527156224338,4629977523933950292,4629977523934998870,543192569819479,543192570933592,543220756853081,222465965343991384744145242,261155133346521670568653147,261155133526670053709984092,295005647204031185825706333,295005647204097173703242078,27747218096864454390111,295005056800169633320153440,130083280787847178787715108692435880935307416842595,37783111678449780797796,309521317409705588227322213,229723652944902799149248870,20771604159083880686265386021040489,309517479982482315373719914,309521907705524752689803627,309521907705524744099869036,309517775202462693835420013,309517775202445088764473710,309517775130387494726545775,37783219778036588032368,309521317301597208548684145,309521907741557939702280562,309521907741557948292215155,309513052187373504032682356,309513052259448690256654709,309513052259448694551622006,309513052259431098070610295,309512757039468324679856504,3404994008987873659,4269898481625084284,3981597723841147261,4630116075552387454,3405128185109557631,3405128180814590336,3441165773926576513,3404835679313473924,3405075402644664709,265987294922175630145368454,265991427100947726281355655,212794558642941571084333448,265991427100947728428839305,251482546378114711788466570,262354761052225871796810127,34831632582670418063760,19797929663126354065530604550762898,30108635455098540700052,267204780931709796950389143,267204780931648221076173210,30108635455098540306844,552017923551645,552013628584350,552013628649887,552017923617184,4522139643713368481,285334240503034159461446050,4269929250501964195,4269929247278510501,4269929250499735975,4269929247280345513,516831403192746,4305958048057799084,295012584026615990945001901,4269658764196852144,4630221644776747441,4269863279804297651,4269685155697144245,4269845698623713718,4269924872050848183,4269863276582678969,4269863279802069435,4269863276580843965,4269911669321380286,286545526587043738820194754,4269924866682532291,286549955228785302863786438,286549955228785299640725961,4269775323435250122,286549955228785302861951437,286549955228758911361659344,4269828109657059793,4269801711714316754,4305962459794518483,2540322667446677972,3693261792425292245,3188794843963339223,2179001769039697793960267755994,2468265085219910108,3765255598414246367,3765220414042157537,3765255604856697316,2139341748600321390945778545128,3693261764239569386,2900458905031684589,24794892168196845515248,24794892297952102756850,24794892297952102494708,24795396701117885362678,24795396701117885100536,24795396701105000198650,281713661005989281802793469,280502669871779273676960254,309520136601859309996356095]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 26489625872855987813919271253017698832765103666720773182521693776394867606221399421831570029274779937852933535141892586350998966789724534919275998149272895291607905600388667649779617646989657911748986812354182348027937098310914251848165478705559797639147780195784143464291346231043018774213613567214565511255204124568584861866345263623281736510212941904289489994982954690363952582607525150449230796040813610575132989109836864346486110858146367472955413070890386644307288698171046882148188066621683439471555736269294622505877184407370846606607017730175112438183952182180198179943587732899952678437914580133543154956031840928280793207183600295636400743321095018533387659542013932328548699749912091064864652268529192765050316941465052123624068242301944246048609516890272384725763430340698303050075020030311540115637151760953177387467882203143476623709502416623000083764846430325572675365492103971374570942230889971742195465418875261784989157095968708688880324765057168978119017056416660656843882328061354802354979926370445857992121138232674590310717351457965354593070410877609503667794024190248019601329553176719999817443487256999371166872966118193903399593301597314140963840507466873485073223188512566452112192430325955316375716949498203787068093692584599598689805694120925817736979801906799848465688237264701690253310623572642857723256021389998365442672502347372756593810495620368288334580842178394919286824648921279862977628627641189090364339535142515889056762371319600809828174360167330759712164748257566360910384626259245638069026305628833207536426377839551912366605992453052336992718022610704861655133743939426015739455297472690514958332561972322333714440332324328691920061671896949250195002892445711829257682959451338828223421373251438677027688688233633979927059695161876157273246699776942414989198005412676312566393307381384497948258799691900024470683032862914491310304419829546161027920769036286950542762824471481533965897616341270348748530659124709759975415248045033412031689488849966823604658085458203996273481573038455039755650221403852186243922216762397249624957492581954566388088352424091324004870644909206073865336287727734548342417284419022914750285314941339228037508510653809225028782341833947863466632656665076593774925698175968701710026985383103069843662178872499199271400653557788250454601382621565771955786593153538593918498917957239220851055175845163143427346033542911001135672123662984408242882045250880298183975372526446528891548560458109000902068502042747170232623516861412165090788570202610015006681129235215505615413070174635928041859032151240384138892515600115148389439868359049816796265810443190572702674723253120825567766591409378120694846593253334916122634446927233371661489541941453355077251893820528913612869487722116178902025988125529525290085911938904287454377344261573595446444913388826936387360795011888516255802938572136125524130077379585950092250504150976113995126224207354528651471553527966355738728906285472386086454672872558701927868398635411751324752574829746238220974190718630342987127634691752497207737198008375515565049987180300722498756540522755624344661922152477178008346200095534587274428522387417571326763061306978999773616548690937576979583887399615551105981778592684057505444060786790946759376778003249349848448047192157254818006248674457057217390576454712133565814232671813845557187290315646212245258578890493281472732638446904150107598287164694662221661809944700122296271959535053249429234498915011082478021674598110775979837849052697080714268909640334259337802299758797583874156984525122442749)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [251482546053851139497538048,251482546378114710714724865,2540322671742038530,3693261792425685507,3693261768534929925,20810305314711457542665,30107626648762680128011,30107626648766975488525,3981522957050458638,2540126954376933905,30107626648766975095315,223678138114762764062601750,26861179736819384496665,280502669871783687829598746,280502669691635288582140443,280501489100014571170837020,268413411711666180753928733,297427631382417280946876958,297428516826132819005354527,481642737185312,3981663682461053474,3981663689977639460,3981663682459218470,3981663689977246248,3981663679237993002,3981663689975411244,3945494157615575598,481642735612463,4017692479480082993,4017692487533474355,4017692487533146677,2535564777426914143719394914870,285334240503047360043430455,227304030166014491901702712,281713661005971689616749115,4143749286165000765,4143764709392560702,4215875087505732159,34386910944130993795651,214005550966207418919858758,33945342142012089971272,3134881389465743946,230931693140550125918073421,3711348761387053646,288967807336567059718845007,4215751927169659472,3711403721937433170,269622632606906276981486165,269622632606972250363507288,269622632606972247679152731,309520136673969689182351964,309520136673916904034284125,3134819809297478239,3693261768534536801,2416686261009979831313793167971,2416695927988831702742238638692,194654914559265511134081637,32173914026069122265704,267204780931709796948554347,228505427714204695943623280,22286062947366245020276,19797870205722967851824703669187190,30506893262559937046592414670402168,262354761052225875018035837,262351219097215336421569154,538793986372227,3981454772028715653,3981632903649833607,4630239236962792072,3981454775249941129,3981454775251776140,538793985323661,262354761052225875019608722,262354761052221473750299287,262354760872077488655479452,538792911581854,538783247905439,4413934498418930336,249912469606897051128860797345250063009,327677015372451,327677014454949,327661982069415,393665163965096,340888605831849,3981659298641621674,3981632903651668652,3981393199377560238,3981632892912415408,3981659301863240369,3981632903652061875,3981632896133640885,4017696910007612086,3981632896135475896,3981659311526523577,3909584125302158010,3981659315284619963,3909309213839209150,30506893262559937262784987995091648,3909584115639268033,3909335605341074116,3909388385120826055,3909388385120432842,3909388381897634509,464035518755534,3981659314748142287,4629946733313405650,4629973121592472276,4629977519638983383,4629964325499450074,3909335605339501276,3909335602118275806,3909388385118860001,3765255604858532580,3765464512067810022,3765460114021298920,4017688098882204393,3765460118317052651,3765460114019463917,32173914188804359434992,26861684241140236858099,4197726519855428341,4197862859297272567,4269924863460913912,4197862857149395706,4197862859296879356,4197862853927252734,4197726517707551488,4197726519855035138,4197832090420261635,4197832096861139716,4197832094176785157,4197862857148478215,4197862859295961865,4197726517706633995,4197726519854117645,4269924880103912206,4269924875272467215,4197788097068675856,4197788104585786129,4197814501453869842,4305953663701496595,4450068862515032852,4450068853925098261,543207871755030,543207871951639,4450033669553009432,543220755542809,543220756656922,194651372189866627919557407,393666774577952,3981536154948088609,310712679785004512639496998,269622631183768794732409642,3909531332636324651,3441165780369027884,3333035376365024046,3333035391398720304,3333035376365941554,4630107283754332979,265991427100934532141822772,265991426992848141084930869,285334240503047353600979766,285334240394947768404554551,3405110588628546360,2900529283439801145,3333052994590618426,2900379739120743229,2900458903957943104,3441156977833554753,3044734649991181122,3296967015181071172,3296967002833040198,2468265085220172615,2468130931916419914,3693384924576101196,393660597941069,3224940212033041230,402469307429711,309520136673969680592417616,287759176700890805498819409,309519841453954130643530578,508035310170963,3765460118314431317,302267467199971058545210198,37783183744840985621335,3188911412866331480,2972668238117614425,3080825021809439578,3044796222642991963,3044796200899720028,2972668251002778462,3044796222643254111,3044796222644826976,3044796213784884066,2972595670350181220,2337513710559445538330243380070,288967807336567059718386535,252695900208876776013214570,252695900208841591641125741,3044734633616618351,3188920201175380849,3044734620731454323,3188920201174725493,3188920188288906103,3188920188289823609,3765464516362777467,3765464505623524221,3765464516363563903,3765464512065975169,3765398552374162306,4197814496086471555,4305900887143363460,3765464516360942470,4269872090124399495,4305953672291431304,4017688111767106441,4305962468384453514,3765398553447904139,4017666091201016717,4017688109082424206,4017666099254080400,4017666099254408082,4522139652303303571,4450082058265375636,3585298547746288533,3188858635233538966,144901349133823219849134191889670353818,3188933395314914204,3441156982128522141,3188933382428439455,3188933382429356961,3441165778221544354,3441152570391802788,3729418120178447270,4161763684406014888,4161781306925724585,35274102256442300445610,3441134978205758380,4305931677227496365,4305949251964777391,4305949273708508080,4305958076243981233,4305826106662466482,4305896488559981491,4305896475406644149,4305949273708049334,2139414284150363155545570816952,12982267467400806311717228552008634,1584734937823747352389596230590,2436561007091750084027724608450,34979170574622059410372,2436527152446596538720227439558,297427630913880183925650376,14442541505098924770530442886296523,288960574339203587943445455,261158970269240612908381138,1862017788374426322114429465557,1916636463795692325614072309806430837289942,2139411874859382312565744088024,2535586537648440792181857596379,2188929472002606168336065115101,227302258882196275537261536,261155132968157723046753249,279293744088092273029690339,34388009956585591944165,19797097653767791632988659221410791,222468621639056402794034154,227299897410698060177748974,227304324917506126621848561,309521022027578026697700339,295011993460532464421450741,297429992673582371053253624,19960169120815644304629995424494588,170158465816623461223325486766274950143]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 31274916905522417387483315132077220407170181215002030966340429548689814958507616201583085368243792227383302834613302921267173862327606242778488699128960919948505548645064486421788972596631057641705377403412181380097079490826142931124456011488984782668377566165890236651765587774281873649374659489773999729480275377544791201290498926106515577511035344466451020785663487790384302249842806611824674514983893153808076613572639779531982422005294312010376132486989262980894917591140121125557764841359102066078898681383182697007971665842588597791854486602548991162572334300216456995731274893247570881142494585147754599175122014378542900548271237048460232381941766781412673269600904063911099687606474113613780101461383718663459294705356693797206330986340333370054034214179327926540057866964758766128896561051244866936493467538543450823502713963070682137025709901346604661340553234809685548581795148522140394400399633122733532659195949492975694971752535157538842698843756617741944931307478898116973049497375664653790301409509840437263909273351439356739439226247821578147642373101115289651521787583441717741765788368139923913272401954122145123240795931756007381442316775606535015967506840230243681701255030855167360165944414206012568821120060187531235018810455964119153459643457692208824707744176744410005394802178598007354255271185565279696129023969316514367813245939770435085018683088430084048034218507083743512360265874289679609311593348983913474829140935141301855850311411416647884033719457037876193489877040358904539088037759373555537226784366442401589009569649981502648770381535650066092268230631132730766361599894673736815877853274102486812907056160911274682939682709269224192967245254590795260898082934899872597284086055655454629343540878913905730130727532759320930437589413712795302316644017958610171443065299471665279598167636666837074046314747383028581481275964536883589848154170220196555136262892346932092171158062177896792046932322530618190774921040574624932595105874797213624900062329424537158530480860748216919505230820859512330821354882413404905251485237140903215282530584224703736493226101754336904371456761504397664881588569861412930033162820260094702310133580906819337898581787979783464755627893995465841196749490868379541830568464966831977346226204792000791696049713414275827470537202344012708928819150119406299280164613217760512724481820372888397011102897598631971487212927824457593034742586076052304294726659062112105690697000325391891273635175308569258954723555625627725739361219365197040351015322493172792719355673428168545777951451957207176491058176015906576333278981297709766607550177502937618212102716440696381115875224041369146060158663164312743896049580615309849768715345638715891227309130879398530047117260945303172288239687592748685303388665527789445272533153134016922168022856850631957534701148272456098832169816351531799222316054760041679579903760106993769354695301033494599145181475648985089016403245210053865440392749074168070575492937413358216644501537267103575229054415231086149980920951369087184022494845102154012565369051530484842490663191030630008183965497316598316112298093497193284804531295842123303143615733163254730433457969082024388058693872141620121584153975321238602193495302028434442501053254700579953101531227767996382667721189970405464522733664453318842661644145125026872161340435347718904467476444185536746478951753023098005567439307884922095650966937124316325436547471177827389000400621956387390981989777503170533197759915930187288616192540235721238164850321812354103662514568357423655609269535914938032354789884405707326506003213308590782419598372339061647647563272640865482012496829884093445407532790711178216480579959821335705541991293695007043525276674249349887334171621324722562895537697424977233289496313787534315977228718393992996212328435420754807842532021050990301518886885505156768093531759886149648127742)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [170155463524823686767427400600671007744,178940503226575527728788484,215210638998255837792580616,222468621639056406016046091,2139341748600753815682359768079,261155132806010540784628755,2139339328978659500904604513303,214000090081355298722165786,261148049256180663871878174,1584749446704686358186202903586,143569605772624238988365413941470868518,280502668286327467560154154,194656096249905278064800811,143567333845580147722294597092966446130,170160981231656687144048347234068345909,17931472532025100451799034669970491,2060181287704068120257170519101,155969288980203687767848000,261158970233207414619780163,295012731600467404611925061,261149820359863701973775433,14929438187508089520926071361909836,1203318877138182205433531314993798633632846,2179035627817570763241108288593,2535596211121753634608466637908,1393962747637560196879402538445858148463703,6007669897457232111554686454654086767195778847359805568090,6007669897457232111554686454654086767195778847359805568092,2535562341126368820440664421475,295009779653006064391697509,43390417077189467107295083250470017886594323605320982610457704,2188940354106518711008780498028,157531448378752326312118893073939608686,6277724370165843471061116714369653680199899152738939450505,1214212565989171554516357263764506278507659,32470161141624292914317,295010370038774063212278928,19797810808792143845019493331154067,261158969818808070590870676,170159033932141251440337205470414124183,28041321078955369510043,287757109908769475543446686,20771623968550035493797628031808672,2535598631334360073257549313186,2535603468218824695829374121123,20771663611648611601989458031817893,37767555988345878916132080081209831840041112531096971048531116,941271192896356175360425008193676190719826137551614459982812053280984088906446001,261146573588835516111664310,193440528647535644902175931,295010368723722972020094142,32468071220708540953794,288967954964510066754925763,15165900695090572202071140444275536405828613318,170161143768267149908631502665356948682,2367204931050850553443844568267,35273904049691459269836,2416681420877915379708755621069,7181498817692638388270973482122709752120915151,876647803271389440741655583903184411604177,295010370146974803480032467,3723985993964836054261940630741,137396855158333875298977178384598654006226886210797,18466410983133816078737676939245760165234488559,93547256490386307483084763831301297327910297580785,2535603468218752640433017271538,34536322565486465266932,34536232504485276038390,11419342826653051267887532238575831983011673343,297429992673586770173768962,34977260795473318556932,1290433157317732867077861960576318361449734,261147459050506075830662408,1214212565989171578701220453029909023634698,4522067079435597067,34684058707055683253519,2535552680641041085551484876051,2179035627816958242905461044503,2535552680641041085551486448923,309520136169463166354863388,1393950783449644545547652123200559959684384,2139382852079341359376980784419,9946829340583293572720397951166971528392520997,265991427100947724402308390,2535567196014765604528758207786,4449939106989618475,265990098719082874792457520,310708103893455169995453748,20771623995146403237001125813040439,20771663582629964478425108410545465,309521021757291681923478842,295005055701117575633974594,2198842661361722366229431203142,20771604179638571621174652308567369,81484425958058340947725492758567557959920558683467,18466220345254336047934232628509693876143535436,37044827386399963755855,309521907543375366842168656,309517479982480116350465361,3765442532842059090,1125515574058329688326262593106151469727911573586720084,35273453658931121894742,2535588959633141468272687068507,43389681389530805709016378851789564362725129757138069282239838,1531958485008390359219181217663830942899560494764663703137467511499731593979566093974053729632,24351954225629182440801,20365975776477002337445484609942884,15253837913429559394656975781246310,34683860315545277478249,32617572777710674949484,261155133094205713235588463,19797969277208054009418049148826994,2416724952243531265129094722931,32322586938345965368694,33945288105411483809144,43390416993380386019358216886926350166181066531694128780162453,631590128571961045261440076676106387146900022885496214,332092513105303,83085188219319142924822189584050435489,287123064924724094276169424281807762852,233958488471912458624851263858265601448,29856974723800044570442618959869353,20771544757314549063708646326678954,281706577618392367849551275,10385831768338971542009828029904302,500954137036009880975372774069854810977711,19148654818123022965204587353257395,28558900509164714169729300489090484,16877005108871725987103547402499509,35274372424055123097015,233954431920667086386005194560116405688,696981374021534866810227271243581487494593,85080734133488141592428278340436243913,2416744296533735573023362299339,3723878399419406515654096598476,2297877871589615669211180840397,28558900509164714133691718383449550,3367337155829680722555200910800,17850550866327872476093108213134803,1393940811561922637386066330777558029448663,5397422868256819770352848466716333960263546330,2535588955499953958034035717596,2060125674460034647933258839517,93546721076488264604156801840809511795058824623598,2535530923371389792445954536943,92082714096,3222080611204478827562522638115817867473696649669619968077394799375864,45677323458771268768375227162428700475876903892479]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 2469035876636600170852141774107328086480860205656129746786655300349540820257804370347981952832955242837826223031523569265723897042771763348704828048267567322961290210090012340476553769037582972088089254905147142085898762982126845042926253637590941522269802165536767453418506081268857913097903595632101901633790362099038487036042511025471553694993651808771896464698999930132763890143792476700829541175975003749506991258263314389619415505930263459696103055280826740882715990007501258307589203737428613948714254034404496721742561477199069611679965056571772386105126047973039524707530342681492244380925405609055535862537721605737097034507086711228181729426941808825473519066551305888255020844523260077264224853425798753896302029034862947304018636022469782578872122075457225130298322164734339646471531526482321466149573098015790168957926075920868973834586527343521958605646199262002268717777816652836182400934027429638910219421221363673378925913181510802017343299760198094779037753914702550788593601401215871207019657951911296531690638498536692397217653123336220249327797542004668672403908266458610548903661422314736464236150166668179834569386482585106420556596902446390148213585704432913837282684561522902589043086494445118537779436534607715470158761809069992538501916603736358686095674067728291516103848287283301548684481650570107974167299905983141136395106841967215460947334988280137965460257910921160629117857771844566623562736314656616403210438261418300672330933904041781511716740389982245093666328938276285096447598470108706698409598881666360185813753647136566349963690827310033241509168605245777002672623592533661402276489760612182737331573451049770151407714636919041111107184910659941673643762145770989458247107531195143251621604504362244233550722072441591746346255208598585192075037999846536470298189335490714578546994336053911671847049580896574514636678027421559631229237963566819942269082127617099389051781080926038422358703867813466129499244837884454818366414574756990137797886419488034758417358724519725744192153288188904997129906373065570983935538836520934041201705826135164229599062712518890905023224341829682246125677111288698527118768324851878033939149718782760421266193744926574585271475406228334100574095062904653020525590549895201825918980683874662761391982224092248198900086991065091738134630980281993323922271955154560389375131342647647623902392910394518527769649934513965485773841635031602601095374409870091561274736958294631463478638078779112829418168106142500100264329624729670956241915993676725177789831499179334142214294725581626047612313321208152264910288504313569330673294910910175030231698777362908343479956352589719622389375598819893524580545363620157231996390484535226106935349157263029107367467667682542744266633911488874701796421530077265522511840814325272697128044325835000775482194730886683702989828872675037022247255440531077732270112041628889588133489125684942678831986997860247795595515350865920273334789027597963543129345662508916392047534815344275610043883471743034874190038726699793413674819087005360682940044584463628304606792918275092428322339948309926817620752786023276742115271146361964136644026517464267688045364541201189170249065963523130005947774780865630823115062245662035142642023526204995034055165462538835816887168036212407914779644925)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [529834174849459761480064846577373738261119225394181636,231608806709769553538503693489129477762686288672137556628880483035602616071821,2060145021258005555851467175566,36454964027177931060880,3733773452382399262263991383706,3451235226183308672337691137426719931778148352059460245528018305169104,41180141578674694080146180974820465784256805456752752761910995,28558900489821163078004112544544469,1198452906013359217077702768350,85080409416855611595542364773040043743,28558900489821163078019504096720608,28558900489821163078004110933931745,227302996751809671010334435,397755486299115418749253363,26717650095585123794489253913589576779758902805378033772541787,309517479045548845933934429,680645161547729667905055652140372305393511,1203383350537975331182300942282685817436029,2535530924107241687664913037195,26717723700270607908415789115841383582893005293215630204483539,93909866286049974149907647263672397996089828325337,1393954103679779698685740238782634281809885,303475654573278418782074846,1393950118429958826380440399029102621767650,15543100258752604808090884218942153012365967842222630262669980704936089109861462063085,390028976358898867190739336320699955956040321735283629309645699071]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 245233115717301866497427579790772986426199001436374655121590506410923686338412988543261893164069910230858217378267746249076634778595145163817657891134994983574437688052324012602068813275511642084470964173859930345374323008458751139751384180418603057776541825611402476824967881135972613342943221245398741182824109086827544209454793356650539733258943740054149305822532057502395731436780375893909869232479175303992590147878432603769801019298940067155964993044689660715210583344557477371423392401613961084454556809495106967469124043004062187258985051394245597184217746675470762730259402514113983498305661928769905849096316081261509729099579082051077593493161068208543389603524180859718861263756369281847292888001125141511307649179591116233067086726665635210484468942141850353359555575312523845255038137144967485955804211774278023995450596105934134751618466561264049841710686834869937848399728827428384528248134649348292016387509862232524761557641277865892070571251070925463231896829369555455065368843193924443794502255542126773938748986353863860096621605449924284193345395650542965125083993775110561628005668805107699967041323644885547208571664228362812531043121866665346724126974147445870544487920954040321627651552374225770261043932936044110724744565024284110697793496801656606695528004219623619506610424727762937359320076681927982692816853646293575400109412012038040757021649757832343985067442982457114415591575156168553640221088584745217536931702400079596945802618041397453491955857089507718461147617171861279442972666081958012430010283274861308657545274381217858633652529039858638394442969683456496738797157318351229006827705896929016158427870236192814547437682319395446945577666293411069019060577203398870568923962179764904837128349943836513142485606353632396338713250210538343699715847851992126731347533836099689114206399272716865442379715139790496979745824050604395983770016403480311043633934285805701247230159044357474989142743008702873605982749615736917595090892026900022380489367345284310930369575123726247844944806326606332856998802682458152054690316668344509238136670755936811729288138363037810858378383137147164675628300049091422190687899589121288450879455035442720788654552930503463157766484794629928168510588386355392997283426273541690796244029829677831262741545969646414035044851500828560020405367711741600970547175173417907062168333845955508282242839394118396557348315252741432886532366987917565897052498254214350777535181607768942666519616521389061691210194404196923146089557249735722602674293415306747998388715662959359225274454197218043576841800892701447397427211041742757114576678613935347400404371137549357254362539920025681298952804399238663244661760760054251097743646820190344496167846258345351023150341291257149916343341653629874946489261492187903105677292043351517986141237267144424)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3261431896433329513083738557193894051144915311077072451617,1257898213499792208667982182496,1393962748367885433997987246779476648933564,19285561640884005346800411583454503030313957382097963227167157,2534537795307457441843000065607223014102352046496463532723221785885112,1630542598239175956787741605904325527118441984857223278807973814072219158945348044,230389521827578736505619378745355887475557757657435007178885970398,421298182943927871034842429446184755453699961635812082322909411837,4610273442194578355104738307910146640116841367364736924159]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 15354942804996075654440033422746601838200273768099640265045027792279823275136588773120972749312160601194769872423802864401279301000940464800272210452455423695818143270162920196778355181447507734406548462572075498676578383465195550359010533390320184372203662105713334159415127172700030129994543516223270048032127530128849947103816478805986053109715479980950720729019090114086742471098607088298936431329373297117805890434459289314741423953299435316448479044058645472991104730357041165633421567642028663771451327634856071249101076279801763348755465892638414209349576240140136138213605470990169819564794684755562621973765056779357647109865840063244109710965753482826151590995004866086891328904852907190797248382386492689018185687443748840908769083735759221360841011624365260909161822699623445268882632780969101808969986858196282126545504283928625092815786980011463584614139115085089599933985832281165573179084200076028999778799891724932691181135613815305166246030811393282946767399132869149115060838592325517811783515745152477930529324544404691643496525727547146154107600227079690717086629799396276055079734037477209131288132802438534764781355280518947820515545879759761341459811167911009019645839275566798023164956675583356857259084859195059117221564217458803209434841145411891235481650605792779285110656713990108586258486637181448917333445853773438402214079675992713525612868652595412720043262673666266062555351383327416030555921675712622854157860603817951744578001165565507062543156558999306897585242599107807614297200337005133113879476616377978522929169299144644793799277196862106681223049770387090025012291816243444603133111069060151243521542091370330218967052752459879415355769315369303396177376754308281087650037636883170772742891041592663770955760859302025640684009087166656980064293495675474966521177352607632189731871071477545487623279801463367260021326485581126668485699220741759486858708047176744719741512322371895583835148973568235630819377629248410068728033941960097397183269246470107464241993899626683774119968818647660847677171449167922331990159329271133733769788642930538442278992672952229502352481760789377999203887891576288914244895896020660864447037659610752399917059148000243059333590402050576456087643720961028713854835944366146864690876043443959742700540555115981685752578869828508151562222015322139575246278024936788706237270610606643860665367601568381304341619419152636865971253757229792077175262192798322738389468979504330526974979669539870118527522145716576224056556120740944233116504811211982212194826734043971265213833508429966437831973527887097554785610947953917494608457661187981616428445581661537204880063313384307303246695353306865730175981845833197253543969538634625768324379864609060930930470267568127722887246826705)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [295012730825764712262679066,253228318989209752806616308317693295298,1307410975825811763841018510091,68697178672112576322855961288889438056367640951571,1465880603761299216141966261115,2305109776122040296866475360551800047521456704449203551139,85080734153315734698410127704976276395,2436553755900015486608018258860,122302606976210525231227183333777128367,227304324917462142935251889,309521022045592425207643058,20771524945431133092949891904715699,2535586537500866839592181185460,696978714916476474264982386881187235281845,15254972987513483053308414391003070317294009271,4209121874843481996410426244024,3496068412215102958068530691001,3525789856442185996880531569595,114633653180,297427631382437072156179390,2079918205322091903617055210432,85080409446566175342656931329540635585,3733781915305984538622388878275,309521907561303985727093700,288967364398536516628855749,1290435816017202520108163290028941621214153,20365975771641299059039754670259149,3397062224620361103849827089358,309512757039433114537933775,2281419161134938358446809888973286359972820,3496097430124626995241842916311,261155131941134673973361626,1228181599515318957810824002523,15745725476217110841745843048727762070606429155,28382960256170967006744567792178309574795880761974041082215536106435394551,93544490827721238826437345432188658824371147127804,13387975083021104031857423871130623]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1581096800629574859009947832123754997156619775140508040731960608091340265222152680613437648101310213232119731169045800935204668253215457492784369276745682237151161906474733090648108245239672764456116367878341477029950136228856408490091586151227092565535467752109874730966432570672557507904425524450217647080039544636524131781862176339392581372476058038020455054775802639033645816762267588119738850060604304906369050983928752119100368643240435926143796790612779462710480254548279475319569210174443874043060044210010556025603051544073157169816690533018856510725171013933823306161529656854544018414540197059766943514355292223403718661639075367560889658940628632566457380207576074023427348352745996758476628678716153410197387975165780616488370159755902200620073550496032896722314487343468478925683909047391740485422587806970724917068551828447071331852940909759706206420070681956494307148749063745029014944473923325102869513961386185653083984428034601084400011694864962282503957209040969108877297313235156590967808261026189281723818599628534865701622886500107280036598910300489779588217735101214009265198261651031958536969132350167475597222004060296939844803065723410316712885838624981625895669604359192769041662328567837577666776621109409346014425559111805314553979222921252210076033025313061848492507883657331594035400338414178113953119098170036130243423859889946000844501204191891064369057716605677430220350168269212432462340332325594397626945993424703318867476423812602512949802491585009822386417382338962547532040719772969842305647439077811398236613796884849330346463835938710200917648594353974657716903117929307245138767311999460892364738795111554209421743076861281677190385967816303339623575610738482498979900712679131422761921237966704190763136289605913909003536827375978512936622930719967682585115165691893748434607204969688113351349982913540663755572483901252338917819938466485071930158769059902358699681049286450482014892172251090036762106978732672539166451699574309373217128430969582512532591514382677087769409128506815979816118501942234865010603379361093234366243760713626746820699499592405822873921182161990690781319183366251938123619802078006149165919525004196542955124395506730069469769294749226880989143648072693099953242513029500431614811029933400227905439757353589640040951934133701575163990192639059453524922760627255743796109946629600651301322386212643107249388503887615501252221270634910268787632415528131914221675544500965965340257145483452794520245238795641007515620460471347176824845061243552238814617539317829716149392675818421687936109653796059805063738983765356025849575791204549004554943438819976674192253731058719881733872333433402479283821645534552894803470232365402116915902086145795401101404403388377045670293871144712628586514685320810402202358607676026650510170064792059572115402201599494647499788813752229471377921378433237782597877306320472686774451854858650700341)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [250273620558495683493510146,20771049508747197579540382354390060,20771524945436446259663870707121197,20771524928510009045533165497105454,269621304405304169116253231,309521906696472113339317382,213998909291628974264695943,302263924560206647998692533,243559584990426246123091217143806902923610109286760667367266729143,19482031767178800020679,282921259344760264836660530,253228318989209753544558128860113288499,1624356273226471383263620119862,85080734133473633745173506402570386808,2305109776122040296861158205080706309994323188985240894847,2297853678904484611162687847809,5709671416650406949497135959607394583182622087,238176244948203254122691976,16771336503528364846031643914741271408909499788,13737890662200313302620939752606280100243193230,19285561655855262788832121472402183173315993729908266531700111,28558900489821163023960917016100240,309516889110017677432470929,261155132914114527249055122,297427630913871382464183700,170158709047117440191325819968521387415,27155877354625513438619,33913100087572523981766689873870237,85080733846266708632088552369308712358,28558900489821458297999871284395436,2060145019929407421476946591149,14136461674526597389918459146283054414258909138061007967534518561933508015,17850540996659252407963183596748209,15542952017734750503517798453436365750550248253143919627043618897659183578058558946751,146231631844632595875175642670782004673,189083888777866012820128074343291707656599696412360719564905720779673092373983,32911783951752741502432,1181540140797964283257385003646131569835495,184560760292033348936394832741389836256081337636359135032114408904363985747440,214420918625384865878455907943149833309182456892550867358042994497587667418623]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 2410343268369303281279401571771362153228684580909924547846865097119496209884504209872273543740789264955656071905722478706311863957856975645456025579703423296868660356942591136745351612529213663609371060569245557652365856514836704998652993237299059320824529923527735661873954542945643595069071568509831049549218252629170008132447373627012881227789406193203217386507621581067557120192960818186765805497661576678313438804445392552428567791264855037454390050140652773323230504928025727437837267575246382924361136072352752821253717268757816914981155074288862614895623780959787750869713660018329892865980342324883154720443262643759038365757611932096796954298596464973792041596375811342486587455734918635507721171648429225770568834261306442436761952812193423601794028191466024384799321310976572715311987901612528254612197073951431522069891631406016483390745616969735725040351186241267301495592896466244476256244624914952059960065257512953686580064250652221326939304755349473605354212849993846855739242482206103333573740431359429111231519082967087609947787534478947129228416192680882791943803532644621180436916806237351493979215685520760779131158160515340386600506075103442455936241478149526778765664112041124742135409298806712744823076976170462071507538995978818408930719870398799611836659084828158312282558960361090535906792378986727030568809488298792131727737988132131696207803172420653590210450083336310031770534392686006699275887525206660233576266513168219427215321382323846512228101275209892529756205827245582731721023464077827433930995630513800544321237588329377633689251865512023873723323489226427914384665745874752042551281181532825300781030383242333844667485895647877688043618659428125884732691581627537695310857980145423496048809988618819954625085534245023488648471174978555766827831035452630698244865098582938484290737691460067855026409598716011435846349742719044177132980507894463572227993022937271364495084097198739857735444512176836202344449696846539756123268907007523157558132316021740976768826318736978747482880838737424450139237355691501704956342319303982389421113687154767816002544796483438233032465034781102736206014358641763273409199378740735803339720746641763462952143538343991760572937691534627534855146523648022122573001582285920325464847474278994762862209472017777022170910555215459582622689193267535337835584875572832568142433935718734459354225810449498155741359277139328148144010232175640412744420595211354376883922536700274185950323994310624772847146764760500452202426913681281926950313673553111836241326843037265059378640097959559563504078341681518487436981833695603427116829926466602757063021682461053106892158579218337300577394819615686435202409423812350835141446616302070370615878396133491557117862735435645214636274257136383222758876505988741400099614884733907758872314744439356367188286397577490397921763248581300873741791682314479142613574491655023902931256149274500454704490603757915249007352220124797123208409210689995772)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [19229903306032594525466783772098061,80427056746302973590760540080161865270,13694358984168412045113464235569932422609052790978751066475120636547186295,227316080436576925349198844478668717690,227316080436576925349198844478668717701,27747218061667197402852,20770772142470139824442782507384601,170156112898578149606661467508661174052,288959394504172196780883749,2367161405736433252528250470182,170161143778169461150926210684360343346,421296576741541313209083568460042916585107892860413174438475743045,10602349657567156985107290622475711272347181321407189025332348868830052188,30506011840789780536712614140755806,309521317247553995839913829,3089873224571919007092316603990007568720508244094582570873,658863765047480833564429114803056401858431,2070073923553399467178153262998,2476148492572930182307738697624,421299389349075267984132935474863579123764506285719335492242915237,83086567423172195223430199457789427622,118874460913496884081336796500990525142208772720472695388760284896055086739309251721838576,4197832094177279986,344687018208417427926122751326850250165904794427049829032934568677215810076671]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 4918909706665884752147086966187793009465816794970911501945206265919326550714938063344848217500711189557927454715423770596965284414407662448614785219362166158235758268964491367140184657094433462752014135414128510497742466106021562326479377226865735966226529035654955369294522586478562206072779139569839867558814769375881519094821620450459016897610308560368736671870795057495425933783679721893361082134460765458809731387100911715859791562156438309142342764984080547209477321521638151366108984026315237097657018606614070317087732788808353842632785415784718322068628369015216635643308506665423693629617403569120622573402013788552431627107010245137900726764229413790802552700228001057718196283935052223842525851887007308367096026282755179962055377337346645648187457886021742538154175351176778959177247982145454602743612295324520428412077897024795653216220388520267696733577852183525620942109587004951423043687981141148833238517261812017775374626865612795482427922563779345931811880566301821112635461774930114022362946447009216894152574141838509570592638693236018462971159542552100282087457720248586920313853435812878412273852121561291058262693133369501483232578047120793698554590573722114792037271127997220907530037134786925508438574236597558060189748950412958989153714299526277139468108256679907683062237760377829316583749575524825040861934295354920770420408021504830262898563179379171980687761778651288369785453712992557331401279436958936681650897044192032512243211206771018049734178787409188711974668157499965179592912839703199775206222330625630133871846626526471822227548275876144754578129325130061168317669893824379216528527175015447353708962655757292418580787145530143835475611417928910794603061822597700130169519292240967044315572524288133788621678353959779730175093997647973468264323465659429083345573362901885341781072961504872512649629043062133524993531950883515949058742306172245064605146864621245753358012644020676037746215931823139337336112373093553199381347706944736664755725920744186173221808769433487564160714034706478401709848701387700528643451617681405110177177907896146756267463391472653986701299772184616467437744488430765614421509974392075140396296270838617543906669416694032281149711958885594591276303342855960040264046204807665122382772286229589040823293149075405473498172951026858948334107628214265095372612729693233273984958848213845798708462760406981478607664932486029898988253483578303945548417689098378085834209382799777442488113987393720168471848574630371032059724619273999325024925806901192272299828499551372915238274350745011661922879899072360580562083235937711263116256539056320202797601855705038469917738850813742000148720159191198624508181952225537052505361723820223103866488873736670812516087003644100168924730903708059119051154946008623934187961270779056309439705953301764833959606668657149390023292315364957228599890516482457416527310373172)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [1290506929471498934744806764433229389152263,309521907597321788165472265,25953572505344592733751931045082858511947223675909239745081612473054609474,29856974733472189069180194777514057,134469569977220532463045815274796621343597138559055,1279545450722970522794575584202046189519059,204716121522546432317279392719275901143,27586226269962689858565979925823751,8251945478917522665645625362517447894324887821,236621487644028318372981568469512667513,29075095441968912056698,162184964378315542895138662998074638715,170160007675944926353579140730567704962,1294232135933490842908604812313924946052590192704141032672576529383931,697450874587021310817229568112018799960560785815126527]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 861236712115947399614543625433466089560264137805754054135521317459233170097875461644434405112015385276127097712563143058694841257996786574929075080736033987998720330063232338517516200512201857332420303390904084386462324880953938431769073422869729643187745042081203182048830474766818217517789631421929195898116817833895459789196065341806289606796021447392657016899320757166067010575655443299742601936569165515346629847447784588560459732498925953487992428800343514232041910395225041792554203840001473350365380152159756539546550651225111463282779610432395862412520668132386374321923921241521247228233553195741765518109304897612948622315231121773694288470511961081066110403077723390153898317084224852083091945016723708371445083509568910577289622278785775805844771078190048478695203872087582379184326669585791887724370219500163241599716360393438546813548379769880256862178308968600483711476797530072523823559313410163223437643939695907962278104446613744818120495517956203557188337625804300255455255009877158675000120027154131929496980381522907554873350324629474886309537589185178588375791963285708891125273625329801477340436228759543360898040060182040773860533257186479838026887589453130818534863262612369410017896921218081409347789219209381468986333520454847825187466091049878063068081035472209688885679694337792913146285065798748331337913304035200243860335032324642403328470487733861346127970839261017580574133136149710668420871115936145581643305792524650257980846676166701419192375681670767247941033705402612692583143019048406163769914539306928649841602109714078745636293931401031609114048539157359923226687090360393236998102351500807698187485919719580378337265142527596005789470654089820196867656145578335457754684167713659763665114977901891870280491144569684640923497418854743705771250050874425624243931071083706327702459172621563371261056863737584097844073957371760761032701145606624992135902558625807483406868609679487242122810497017995195780232177480662526413325442109056194232445846423841205513229960254640048780770236491297206633901451515315203449383195525456773074728147423117250628731691426932194212625812207130930335406921700783368737674659486627274353492394662822189204127921101985692105753237870983724905439608720147294605759260483218470871393963989861989005412435024374322528694119675203273803181967847028933122199119564847672377778164207029381914339916196151936916154687460221099484067482480127729797266825048109636094783246284567158197623503352032379811008002078272458827005746994282330802746979568511143345662587611381987698514154403440645942840925902322896996691516159579083792208355566113361394026081893793257814460750649296979615622362083549198379284755504935259798494738222094299767584519678863602397100458742528005317579152576258269886959914467117860555589841292199044898430419555098560557)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [154870071730134526129472186684343239173,309521317193286483294437957,28558900489821163023976308568277574,5688997635963381184741064972187719611745162385560984896129,84775302320069925134352934378095560781051101758094,1007320886820101421965167302425823148819089,5689174233956457076325491031780890106848463475391836504725,11419342833296431888251991100811944911658861276,34643504541972847946087474830394131,95842255636,1617751495939298520444608993358160514136235925774627902445819852374903,85080896432399607344208680686349730681,20771663541514236550072381660644292,20771663597138697861373962836722642,170161468227340440968850270882579366868,20771663597139435731136911218787305,3644784427818549212905823814634,1267268896851007607505618018205621900148675168890690596430569365717996,30830530401702795198805484865242094,1862147413749195516107245573081217633108978,309391820274970459108255944007768225020097656290497412829578576895]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 706786872611090768870317787494038395040162587293126077231624267632156180422222225474148417698891901351820417334975992689271649459536806930372237821612928488049285504930008799766141806899680842896995987837622273664756413566946075091449162134385744446487648877763533761852477074532975564921514464795704409550143786955286960117525991280783793787815590002912312052507719951392970737215754132065875239477657885472818464097962357557154605405279907527023077809872468207113527863803609639382202257051122977316058482445919327391773225641368436042803420450741387271543488872889270454802736457928751320072032079678799256619308801314206688287107836976184106492816074979381312338439042085046165834673546673958797390198405089552685741949617140680665400492741003241714319483764852552395633226138366271183873088814520235472302700035027937456727677854096765538687048298893878637280945329671216729558523755683329270648203829368722611314838561122920019088239298768192393683685649719989219773701175960932315745363330271699186268679138046140727581176313302226036155290047457088580892702583346822342610416116906820903410276448900116972951315567400121394573006170786852299798343197941650765208888822727044290843169796183507320268185318476070628935342554076778662626205957761514414053755924847621241381843647065224497784018746074248048518747051109161062946186750322724604968447391578759768058803278986690899225496756371588061868553102124425494043947789785150711350951400328855102820841998107418252763927825597694696110660412132627495895024546586107058062855945146366845234203413308971220373005629060748259102722692406722541342405781052101995371925259659765691658391820200460491890677325071216199808527898112094814595599057538307687825849051199211234676449629137664840493266740625612176326921687387855880499410465766218999473709873725902437672651786210109984881500997566526797165376117206471704768753784357571182893707966775341368561891032303394478464437775774713465439206040790012568232250302506496180569740522099336529955703507899328023781468689058031730001937551139519352363356816098135683569464139147984662304681714726364771717533272358946246543643654338927422073839514338149091224704331190705216283820642203010573160052135545928683879121932759334898457066449307037138094648288024440939875707517103750586896659158212847632366633914488777536100400801579355184740914687295060963225133583794313471034288794244571796502303444390059721774316416271025082183776543808269468093436555583189317157330851713327165617025941938490569475368499816242043041827536576116165688194066019593028434666024410562924167587456258068514935160564116614832572654159221012727474675528146915003990192458295471987131047341185812326517179614382559676996911053059124099104896490115904040727431679250107794407143609768320866450055239868062035120494092441253731560622020159906529276151488343703712)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [20771663611641675229852597520712705,234618883669215252889764537580670862342,4745255057475715620322058120781881208250837717217070190329891417277460,11151712076953426178616785884384918095436235980,154695910260132764588088136982673718007260422193553579603237422285,3050424500902124420003460170959,691528879728139837674281366462680204362963,2535598632220308038011507197140,696978715322273232442685178436080498787542,27747594198527414205361766840190167,1181544793663738148657310392543829838841055,680631866995914133150873128832839021380844,3451228644365971396440667665253716794873517510363698349664596056917242,265987294922151439010514172,691536856232048346562072438830242864874751,30830520495764186554722439661012225,36454765969963087643907,170160332115212391907878313500628927757,28964152526570973050110250131801358,2179035620733156281831045219600,3050430553942991833956418372882,29074789135630457390355,29074608980639240209684,2178967913803419855137935213845,866419994674486,14936031068509804429885108476349568353393796472832975987552917423677019557239702046033,204061448714280010600306097949917318447393128713309421201904518542,288968249103578110230054287,82956436903,26284411592885586596169240988208305421435569261033197470303129543416890867,421297179343239086393376014256989859788686099256610872095343691263]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 334039098621935932212943443287599996053869266004909509018529804412813842878406036435717854419251536457715280293902584290525646516342265905870109219122690739318286862041031813089993158537409875582574423007736674736664245706654677172820455285353468694394441569792637585911282687039947718368488869304810266672566644251648906945822951249948587144364802890682674233334255432077492228098176317406423138409993380132726241556110929777137519051926187709564158878334687537850533103599244233184794363419136809781493025633571996623556468532015512738221917320064558328943204871550223214853397227562746809375391559449254181329115418947641761284017004230976378640156976401669660124057478168225646012696676016553204418498325801684468763588288956859713843461373497268257000808879046526535001555570168955536423130361357059673856808152097230085608750655063860203242279469996353764026940159330360868094940247406891931520791054039369306306630249644952519745355186566631852482345575341651727431284156046480599738321129339418954003514302329329621075871156491142087250953267347857233016063625578168895580987964821600171885218331321506383711566965671165655505548199270037892500531557119775689905882026883691721266030906814352425322786541288471192948202278945054007736316267986064666881794357074063688898042446853494725813919892488746144724592125548403062571870649858888769052826825516820999732263102402772925366360492628511708251044746109348364621281300139539908899209774286982756276734255747233180041714763908596568040927512966563068832775750818227311631983259712545114184602260931341603334833153723810269306652360443434743639917660171954348777355486829997993373496316894935240480993976058446608020895878716950064172657250432744452896776830018942530137972914526101144194370817616252538224421474092402555686357909800782977746508365243255081796557755525218431400876632097236327772938732999887559473695346206930712592035433804679443392853641504080624274224646061830545236653305575865192992635995484016161686742385535372678432423637220792682076913350063978467153189770201804455017146046566201926127840185774276156955199846707423092423371726919163630041159942122585239754103811663017109479919066978944010159538928989085056084346023706330982028580898503821107431809457047467746226289682246169853329205904709169170989873674151217562569817198172026970617432648216164907651359884832889749199671114834755832474039594055758379499558800094956597034142510210310188581858354777064025014212133117684287753798331969548007175234105418705759954849692664897528935188738063581937593381371781933933770701440495600157845830844530109359733818619706250822650337237545287788607122038469896547574404373058390619686113187819858558314648027522765030820794846470783376183079797752049036819164301535732340540127008162170073603441352145182686756072649764433908995973766261967725426919671812375744)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [9679155044045136116434819746128889754409289237,17850590534816694935412564659422756,20771544757308350255089959535920679,680631866995914133150873128832839021545021,9679182279927662422976459778988722074249905731,298631539093010370434975477,34388009956583444465426,5174360963117194666684139023187884317865035572,20771623995141681014752196869375797,80392225085929375103134026126340267312760448665464,81484336727851632778955808289993254564726821406588,17850679612090334842163211281516413,18883606450461373089919312805855829533881374745518146677000185,137756342822480394541654604190491846955905446234111]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 3903300119397338651968231787298093080752520957976551783281348437895272847509497090238319977805664697217358157047670401577867933021809925745254618283557658399109999021233661922276395081031290110586473940745495919898066132856521207890921345507137389400662842135399414992698091088356187037549919000249213111523726443233256898424610136893622359365391412121618256383693274431579139012628552051478055763940623554309761604402547916638931213351068754007929111922934964596084148887340990575046766158630654440891055456402149187043694363774199723069390531076890404692205467509657717997056255373093651359668671296977492053724046158926094488793284178768736225693934518895866017113304753561737027090389061696662125709368397804326529150604472673592815797537585833539085566238718449103218247176559734799389314335282409357992915987256976301166362265716714348469025046221393641397192267973676472561798441511894940335322325144647457754758955229986380368898660775956867724711083868068644158472758912146826843483853701517170792911216364336244702655107416833597826769366106670732677214886341497924994355032590503649282733057940491162465402696069644547443013198316662127416702093465157628333212467706634532490780525658747543318321086790168928036770165073101941179689022843059568407399145860059590425311705430035265018865687357730424936991053055274486329935544530048969533078497572089940971405683482207631280213803580787983867384443141440393562718698191316128669310964879286562718890580844046505992086251654670705994518179968101291402915560489325762587829467952375893738529264870601197103290920100686456528842771761746748258195882224222546139772968996896916057780974366442749609889098820862232253896279597247344973210358573583931392467773896897341899563664932193525736018580525196229545679265793446847235451392846697812623825082603031738796149455200114675277262430032736196149254358344787013392051854740645636552683439564554010515148575677796956894300900838701900078689179186703905441917679522524147785554835975955382402592047663480131975587608751513978902852511046032706689787722541588690755265240463091656043434472571128943915385609517472332209722839917442716035605742461706114565851232618045539533844991016855936025210401233176227569773265801637461606948951584705173369625824586726597717437737158572418708197381833330201489374936831343639245990065659016259351726974296474398168807371051620297457593629667764869453057096625311155872968723808593323646824171298426606707151837615174005471228872428625089789383848780612387946164268329053414125015970744102220808209359800609703558679821719635510045848654694701999963199158066619893430757164685872379370542569305159919708883379779561605719935664033029880482792308719925098297576660493367187363584924015735026079594793983662650060928296121081142375488809500949840040155787898564574839488099956688503735247529830811566335298780600269)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [28272869465364173046263319623348516998371107139475986093880321645790513175,1823230599086309361424943079071702988024309839518002270351600830943961215771232295,28558900518836120690575755157489704,20771544740387521481586836091717674,261155132914114519732602957,4511948259607440895970911192510680769342177201339418953806,2139382847946568092348486043843,43389632304768859479929838316030468866867411499139331854059716,2535596210234580506016970197189,263305639016188757216106266483430187896175600578443415350025537787,2416724948111604731999782226173,37043296023978259237118,5709671412660775662653551809643870231494183212,1897347483326189281890663767165831472819270479345496279475357816996866564225780026,20771604173594680392864454817106238,159632825838246948039101482157003721853693888906501546576055519582,2535586541190810320817108830563,1393953442635812761000262585382408806779236,162183665234392549479556525732312009125,2461477836464359236462681736828770498823143199918323117406610576068723023499166803102890925246940605127947316276274285055]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 931670501384627441404006651455643241517590603700404103249518061643968763665982281046891730822572102957547110003634383729645291759796555072333702596774258049409384384621960502782113555209341780910309039154615766931444520610998042908589360552945484809895592336244230585237037426827145715136977303752292345156097790429200607266170649938714457834669140648539020409056207345115909156766234075182152048316522938258053766814537615535379381849325575916812734339692817835885221952778325818779582412802538892926020704419719970268249757106605202198651965449489648461021822861432511950387419852331562149331756407126275148736258737968390227357792099294450975013925519654262240053644512773669798167790655298336872232286867647633988824667077547716213030999291341639029523587739257787265109036424521548149218827244105338999386462943132057675488072165665019456442667794195769854032225985853743302010182582212290278016958809621680761802891303629884142987282073468822079004696552914293435873435630113949713739796324227376746671511885662643301017636576063425551200031872903047460143892078877271481875498503373567323031288959423164226011090577134152915882090602389327996980395472664812770115159461366890112487494602544990680142735590396141678771163997587000940540577388568800390277709091380619980246940103402581781179838647776027401907834838411953003545201048985767564432806786256799262861354286845125894305888965240923971898694682410728119659921959862650433463719840817251965144022505477784976071870684233116200490057626689506634701293410939593217944826874883089051787740755048132884156832703063355992442744593394258879512132719874142827441787314085647053458850717954180260210410936888756814870688213912127665417010420650417942140077299102758048850061606460375571491726355033451293352065754852635406352895386605033247681657220474007253682587919968060592094928553214618336475510084623921044191905955216864985120534254493260056005077026121385797460244915257075890686046716539878101716226100179926915571591100330042405834817328505050224271379309813608895423829734064042721304523286562831133820324293959183182415369297117831191514823560579924330078224668601786028266124126530168624154392318230484717358939413401736652513949400706584663549174888714414039807357764989103006542321964108992082354207097982620992898769378291640929260427477345033355123092297743649451177706282772902942714088190111424767890486582009272534792695551829371726650770045258804640021193481739693872716880708073579309758030187872917246125749032392585022970894782135853414904569277376331418709564098039546843681911763402228708237816018362595439247365918674239875457203605747105281426035488246587423467722325523478014742503870013945778745153283654685052929504582797570067659415291471281679124005580321695489523320709489470767961113802710515619934634499759489637248657197559238968)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [2254111490804156874202529509173364601473691,2305109776122040296861822819078598767930667003925300923141,1285044473919315515213890987942162798758666,83086648750906403705342397664388893457,1257898213499503969488221260571,2535569614457565370476894112584,5395006938627091488660001431296624598710370755571721685852,978324661452068195057082379523439832394334646671078558773654987753576259047803834,263308853848695193289061978633547957143522266884672941641202944972,658570182937953610213186389868710972450433303675685842,3763624253295746788246847114196,199125336997536752140306371656794219018771370473406257691850066917,1897334821437932869950204948501450908043849584908842435063621622480958951403310064,17189513115949140442110999107341216731379386568031448827375775798189387423781486656746304205409802161633044628098599987858431]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 7339129652709050569098193802501677365193088944842505440195823068480221640109387960984329554314174378220344367717247168020011469741130665469729513882602640876426152919925850937330021607710773551881353500365565918957551638352044780383138821477615344386060991571281835000061431068099025282560348232030133148569380706219005646276216891890120784021857749830117924854437050570059097982902339799923238479600104494458756887963748615127956017865565816107230160576468426790701331485547576942672145128154647148180145032497513105688598099174026746973840912829439618863568702562186687208772807116032589091010485526230420489305800564519367830798426560956410265893391525236144167502623613703984257126226386032182433480124536392632647098103681524233132435593640732303429722887360146725504663340463047796914710853574867397259029185458050645399410396033874184266222989426682841282374414788656789142725744989967369206246248898524083628342819419137023131469465126991826832605307039973353371301559698001612776485650856037634608577850806662428152195052046602036569824598931021926772969808597706205648336920192701094373706039323203414025992501959016447113605496761045389241543156184040062405388979958065803185634244914325831958814778697021296702753313543979106497207749361494285550463315518636950113857625275450324421915399238039060763967411008863825644120184263467217924459171262055055005252547927918979658373003292281673827064356305620613018103617291797235954603597832035577351268753901656136120922330495358036400008790300300766175744476108495155820638107456121674995657471436639746588909404766716098880992471543720001144723109042741464667879784277480619682107226593015980217721344931531840790585669321132619037940543012392508051529986895666012024896172439590411473296433553173124367643026138415318923238744943008724549840380594106766423568855961668478595998545475389118472684942848742192837106877107393565601249659931999325505649495136463462788454887701774272585012291256573217299610059383274165891572304762378905643925215056334097768756644598563611418862131530183585701267667943966997515266120666085904617496222155808657545907000236110527737926276189762200669886861309851323392258304389240165613009674015847552972497888926770088649995154337379926729336752332063961107843228318017637393493085677232077484416219900056045093708734967325541444707912688463522684245788400498240869294366371186649800896042088888593490349913779253292666124696619094142283304956304806391665323057285518447740978252661245256330728331370542068215324598328943654995741283058329539802587998457774382855988375379388765296503726752695152505618276336703619987915390980936912074600678363836890244418799887786970369584392510480582793193775048986331941326736200799863754061467111930750051001536389885208192740440820210919842833116971312497085237)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [1685195791631810139089543306161766563487309113016027116165922296057025,2060145019929353439854069304524,1393934830117289168279579051821067371826385,199124935140414071502053362740897446969946393442661660819561008375,25110712051322845095640024168272347102871549916256376260283695,285335421148453955318238513,1938453072505124126963317885601132298521906,1938453072505124126963317885601134714441011,83968790560857883665128205353010952274606923972343530946841917,124961793134527297363079825343017143615,24106424858422922402512833743695613132458693831744555258629440,15700405264262248925558997399857179481373953354,28272869465352924479953506691419723263724719001258330672923842095943404879,3367337155829680722554127011152,9342829212264654658836209840592815138541645832548680093029,19960030355466986186761991059459434,3773539862129851742445042978160,139219004098505126590474146291579996385255122324875,5136225294187927875759828127394374925675227386038439331282950316772815,10223522983585053952924259036188118,1871978128940227150820040265186,42074730924182007070645551120053262658675392659896509013384514373236706794,344676195730925329995670014004093084735795772861119053064890770543529123007998,2823685095555268366295832819338755194770816385194514420913461743151449909175143935]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 1161689492924097199376720387759666056914202351564234936002996285775301795576288112694576605179221049905223285112075379605488552425829624181672360821977201377687757303307719840720272308966447804214184280642088482307791861408204408497881118247903695237153957179220144327325647070808150732202572368664564570346171292981472638130043484907936204713976299825049267112852206708816990570404576410866814973584300846585381826383019335178916947245547041004727955641837857939316667146141173188298913893688509686108087280184458080009521405047479860217064280737694750819413480244325661422781201842238343426667213635953438234678012205401465892107663133485007460544093193057809243606615581775795260083551877969054708084573734839703748673521131328361495363340087774626134951466836731294727836371128445635384086750890942830261648465112783012282436317564789675163862271097440949208729794673565109915991503989874471725813790110765480369253030466585010758957709224939877206147259048061762559298980837982358887690560959234349256310504640109077706795023460482961222177000489363666419857653576733795794909894674885576110026531415861830134522662155852396802379050544224875546917052685924772126426545124040134202505351117625584927999589007638388931216329433726994380299634255873437841748442064697229258429739356458460689730236964737831670501457401738092834404587216028672202926084548857911203026751534448790565717866596619957034872608695191447241315038657184495172166185688379658127299767590644959990065575036195845823775159903168614137181444192540672945465388859553150284547391736666735127949948721181681334907184447630077730675490439023034227577933876058014673369275103292825632556064402978392245742057683941232142131688094199766647613659434782166305844695631117686277843210056761378922152928797263051644476211863105337049833685559325737203702651044481842991671796605236183518011926925665080706506262975400310002404608400257108437981827922904780313968956515834296251925470632544316855647461004167850842242343643922464197187772199973650924800794511597007984729367451141274170685026386497871263586132815644290956131172460941310914158773431036199815428217828550745246810081883806385932371996529608999059824086298701086373027191026911304923867265419835305464577560278713605498264911750946637871484785690298033436972901185384807774791834786953622897003708078445530430460471171250886232618263228221074562936294233259454832245435079687301860781529014729649884944154532720301990201569422636602982628280926193611327308406024342519728291699478355059643367844788734790580035262824277117443897558502486368485508750444705707442832029776740866074311573263477915896672256556217097281807350766308631239457320873265865815903498004680045411332565304434020134833582183452117199402739211066713720634346811443123830059566376485909486487759151918823616922009445433781430330963793096371552759407615142806056)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [2307751163739633055309863341720,2535598623364970281461831847577,34388009956585592344440,170161143768209113647870513212121173883,30830520495764186554687263879352188,16770982599232943103752733316568403291256147923,3065272467202495739213869569781462922751141655865901338582,28272033641188471046883779804555856645072447954505144036645067594376826840,680645826161727565198400144518654738714590,38481457643356476009470887483857332111549342538135877699734897365249840010682307594411609654767359532625660366847]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 625460664859339858816129543391755391766764993544990006269482917967505857846188715615145925249418150799023457841456931012304782053257994749813693509825141118223568639146321489792462487717210774769895457964993720045110893027560378781208955466341961691838570018568365299211223330598214273821472203033946423639209828381243063683113128588084256284120068598316393558935428891003598514705947405204324584884210564873244984118460748778991613835604871647203054007222659393336332514000865886805755560321708571743109173817517800940602128615957477037672288592755858703263985111418430260155720026284194162615359721678899595847327263149203848225870323465840690006077567647557939256035110621538748311037928198195123682466640918817812151297711629812957949742091194363887818019994587885635488234365923223348714543743797840369228268318407707986517443907515252235143407654966424394986207493553180007958003579989338694979556228826971334094235470696772799088540081264016830951581161542390538827038058056695657249460224934715812985936504880517044103725726927396322773937312711492093590050727374248105156066899752088565341185903689315749891867661803351611517600525780516125445062712513435002080608936183113441547257124323036366084177498284692977271174506272613834588827009852043917673159172692442647278284844511657218511531802344172138426456660176079198037069485133300881745528261692381388462041694706431477358191096206492140720455914004713142858871281490913524513001323287813240097612334594859630703099659297234140936894989120854291396667265129831063616325925420655249799383356757703857366394357498497123054568932508869942120030836466671953366494393875590703965422716033618722486524166455590625724964220756179325115434842990068306268780256158014799289719596286698317222618066868481253412829377920252996817215096157079923005112364270571525838670942314787780788025500848752259992783907140733019983450840447462853085235676109810805805004388022793581950946852118086604541513633950635755964648233237193513713487586876813042339639809828037489131687736070285155296915302128046264476198535401732078224202770195570319319861294819967347090329109924580256166929544281370685088000002503549529638686977521277183199643625552400399985858175202657784957553698557681593220000669545825134966230442059430937857240401311782983372971425438148663949941305228045684059742413935957062150226406610680805788448333762596739384873368112875630786601164714843081988478185999903819302378830224954328294426068929913171216776283219645775578241716471051467605601114176580660355915478008435236751122253514396836888834750114260206248326818371163302661070812420589351657544617813503818774243056251381833219043705847864843832439523113746805510149395794247594418016178767955533829466696756497925740070733408934521485709396717634464358909333)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [956092580318476514069955096773876434366422101437200921680356120634808443557007368,170159196122078928687156436324649291792,23964602438329245594420180284051269267532022965717241603202520502946123936,170159196300359219305725800727160967346,69999266298261258462536589146077162066304652002248519939173690357357857144707852862452380392356991200,3451240164504418286475506887108549209683077802116873597563111796396285,38482907342795542465273844229308474918402881645873336180622143238341401868941819218350855182192372313761182273805,37782931523471180517660,38482503615363467205475697267992773671516666782700880600227328451418580925596303283375895346000880042550684176772,421292759527842899386630336949443724008630866777461783416677880213,8544942325170769805167870178501060925545023243972147483256099552652266204955583226881722580259242,2582550351004202014940899925613889647371175127265466989479481304640183713388930542882756594060723768546266973127173100031]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 6801376721570563194251458329569622400871188109504600428757085199369789355392531476888715572020205677790761421659875526414135904317963464648885868652529942860857441636935479847733427571991448550460653025427588105627939082350167729077776602145912165931190620493939942340592335092937747899191696363030548189945772790126085281053433288075582752606592086899543099529812630356608819650057354199891806565137386525648662082759096674311567625170391197984135709496497408202564671423297707923636978477455653467634572185309108150667716135385334480542004759266340827408963659473007722937103458847514004565034851857716989639594283897792086717090166700090740319387862402253039623833283248357924178733649014289107877696538442397812513196489908784469054137458289117432949461576079227457206421214140590356610377506242812520201494000157008582744655128523503356528648427142816722412790027475347440968482660202987879857831553343446004442437791303709439447758467518556178946621733341837904807614828352551559696379923730674115312708898244720301810455816886317347782769410675575975993109204352880236038658100135611589757738194101368871341683851084897737994093201034631481877594221666429607213262546761649365561205902676356652910030833011889625814359765772336258389807924082808202372868830616253725125054906689099761583619310119614608099609740163502022430368273958980139293687926870346274668567936039721092762102986973128672712169169186342491142488655258062363488472542614008981217309199227542281194569817586775095912912340887303690417517870302972141269902640523123975490587912288536554443999677176365581490285909065036824482568491793007311976607777874178192544084550007061081492300353665347677049867908187644831016038264685264301632100334677371569964129001171955038862425089837350567888233748859185054006789227419047860124908577290864385738432007323233312869544801140055049429930514142084282942875998714045199145206798586783952044849487611965262980007938380652157454568904699031500783377314182286915010836894424591473322439097289152140183551438536643390606273057551244259412810948032191881069580519486580776265182387993263372702876137136180498852949656377957558209703430628590869513852725648466883966376799105636707649537806960799830497036204189441583284013926522075748304164859284911570026694849244670855121455460902603562393590460856832002913105526205181533778137390630024464922617125625581261529120736608710544181078652012365841565544040992436135908414630222877720194028314010262959464589814579488208846086338896354973769187540453954792518542606923154575585511556768931062090471390473656158513644879609248950101872061438145263281752778328954832597165968546826032423578120027891099256816258797600079468129054475039436565574173707681479715574974114622915156401366171871687221260095120602866049501673561832)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [1339510256959229231974047556741453926683185,20771326824241697713866615808119350,1193234778524387346019985171878238686101333400802152150577535293164837323906634304,25914941316964096526870754392886524151889705907319333665788664,1685195791632006361380882787858000347769040255396699784232108413833986,7409979184101031934148403109586755291231814748326667280602722083030934912135444437986594275873543,23041728506159402168703226862949128,196317581409065954365492212304340633903845846480019607191815807850654688498460,196317581409093928344750223729112545708907311628763774225958126805939698946855,1584732519972108175907804959550,253228318989209752806562236530836001622,734696430436820311485612544732430521084628098167829468764264013833243585736224226554124668614888680215416,1072658424582349537143467203701044407620484,1685195791632006361380882787858000347769040255396699694160115866424206,5321207687448906177893742829492310643805828902481054946200,196317581409065954365369588710347861002395107460637031060310087229717281395667,60155536497285922282836635077508644336295119431255414160643830054567604812143301204769091955030381567]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 42256217256386299315448814074724507124274642369377040086324492786532883886314948406668492075359234500889509247316104507057561786010148101001364758296112777202353125413177196006742567860345060400372673931224175065286779557532653864595081873750536117024058283763861973749777697697556230220571623850914840373570304709669243489875160695424172869549807138047115265619386363570164639629500785000633897546164909235938314798365570974037917396432855206255696616490121115015501990732493858358084586128493840127344467965109587739932618348270035019415497284129138856098447937262510796154410139491579730793270212665492081849279018012608865259436229272209216638048928765936504907465232378785253625215464130904262284360077181583012678210859138460190622988258665480280578633333007068554480705269772070690757800140635920571622141459622262483146709347783385227413279055456658428694017822777714340964154443243535301158422461015223768989248540441057618449087366955893839253994660927391503722979685182020158503044273239670135457580105648266860326026144076199087735010247824875356104116214040490408428739126417345730828701243444279576928601153310941123561972012176579758206154779439857041295543186356189196969222608067547197477979653005750236500861822126614181532125247308619340287996285994569192053601577865444987427023052204746501944117251524975201788659523658216641769453174734903165343992270149824660819525922183972620022430359052297425232315650327169018384685143464745776095483754781293687708721800161804657296993506483756108949567177703461405950479800392320048261750576144800113753854548440339224245087234790830146725632650273593019357346576435543754809189918598593284493506390923784707005181879978055849627821459390722201154203319219734875975743591358364206394812019449121872798606331583926500862612647339264250939849480374015678144901109665589030436759728865848986615913008291373259431664487183566240132586338510960152336301561011275418048904539883856494416060584403560686153904992046582162481254651319854980492996713913933162271979604196516681405716267197514611244330119229175749949634736915098177533615827895126873081608837725760456656398250110719013861072499119515552264649058770250083532214560259813701002075860418676658861723561117909631216106239202722073476930742198636742598734108889562822381208838750609615355662496931421550942379487970843104320651124101109919449523737351374403085455366294735322541739800119698115803696328107700145918888842912363214624864885399790269847317563149794481673296299263162048892914659086864134025836535078296799029785365150728706304544824193255712019775347488030831058685651965414545629429545349047715598409983224650061694554660808789449091012570889188346121765058063929013236053455298137553104219474076782419885438859499167075755186456608760900136680420589055826867168491217542723980740)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [23041778062447780691442246074553388,625316843156201580276382413669970150581772799050589343793616671792,1267796893830737765706001863764,4120019207563023184390914069609,30830500683886968924073866336064618,5709671416650406979207696902906889940396299377,5709671415983845652111005345344592256787338359,43591259803812989557832337408639312779633938838930054854104210,18824235340775347997534425465771172,265995558306801545015481566,205712376957264708738012028931912022390924592781359231255057683778,205712376957264713853936787393205617379216801743090417406335669590,19797771156016109621097509833823578,1685195792033912520927500942131161297193841354200008798617466159912338,696981374021534855929305049270319038748056,1685195792033912520925673797475555286178609049730494173062558172468692,1685195792033912493984717588908162867295583162854376578605952662656482,453157946382383302029667931246563478659486827655604686527029706778457406874129386037212195007918686784575311966262773,64338251075290231443438972915059981079293153175600994225418922545766319068828122782228679411420428464278217053695]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 786473437506323878034991252144454044325423587931995969252639057248826300724279292733724260207171218854343026786627228272119653022545897405466040957511323838347303652006016064461414935791555710266624472874767021500671831610773242466543960382873953675896522938770620765466655311668309028143280241416296495312016833546663326091063695497405787156407198121043801150026611411145720868026748015228733663722904168802235641487693319140213197959135988194040062718858396427333573198345313916980664273135242301635162236027382488324268656958966924415532185047777635453644825295527718699824508031413297213279805819046570899027369739487257473062438229886705109353125477094672416081394998317395018138463410545570007067964724589310942383320738294394917726643770281260243636431716544604351575005764512435325823350440792824475030460129052201800984036692161860814064201009587941821994216537468909776461991681451775246669451155480291307927682657468205730930161904930383311434795907374806956262668138624750964727370635274666875070049714935145378948996446604166412242365118447623407701400916377453269625272903960819126035407627609248254211671759111115865306510354535642662764782550842455804361769308413322505756403822239010759544921064121240343040438840338857542738980035314005033420496482451859233385646170755255280935943078006796690890023617730336722691545006060375451563065714926435582815101533045442990359249292179166197180542686857378682456323014714031578023566737253356320664849085363287768850386446984868848571994489480381430301367634111381957248942115929926800351996961152355964122282451000804836260062221655337658812818944812874371740007983873025142484727122846183502101359499526357075853456165520591404962752522283913490289112395423146752168277362616903715234024736589292742381574553001435337666978871610449474263618279377500744790567997855422603022070816718977959536801479187887197515364681786913957524858076403149934783342243794150620046143481093933095305991262652803360485574307004333632561785713835372688906495505787300270083579258295988000796851215967355184414124699219006854168573843977269744948109191016218770198468302478663464990118698698396721377684048210186533330183916715707888507834641551918887022838506295426784540125752742572772615857836524649494218160493084309159215692988419791104850060186208958980512406520913949962565176002652692484211095747535902505484966883197209827791828021700171001462443451606449825133122092356556849653392923449340583469579198345574409603515905333393095188410432971249820076278772166372080199398682503552755581352960093329180451828949442794006830987220807947840639790097795929164769571004922142598565459649415505122145679343051984645701942324753733573431895864350359793168443015776849422146443786162917493267533113715782367801797308202870644812904076714514633810473613232255995451842529823631086880)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [2139398573428091102713608951337,2139382853850444941256790136397,85080734133473633892297085828121548485,19797771156017880778713777266513606,1053669613641259913170790741251963410240296709375416023,261155132445660990427256542,43391839340823984407274911095661955212621603707929758970697454,261158970233154638063097584,3065353287878333756615653885277186219182632571799196555163,8544828234740603220583209298287244944582007455436465224777889367187827089720171691165777037252607]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 18676046453286425404268334949309794961611230404687801751157425571151070423440603023153075480406383877997310253488162460171495729853340493492363400086786040596489268908477501063458041372378251166706158190823137164775497688302278609876507257668044640488087419903882001107337112614366194211434370430498479321879764236519383831679176134455240265620817141509589555784078792196411903367388475912914376713294883178340236672924539033865048686750657001581304798959604242303070221058768708835432229883958177021558090366969817795350322392799917877303601932700271555688095444072556438652883727306174180349336890284076999593109187205403223867901044807439192163883625002499498362150298741698299265931849757243492859912551604061791802014692550803386970234717211535351976304634788476691369770133851257469078962937632082954978464592763555266145620974069927882211401351165098734714452940719780161999966864712069912415149045999420926350750231288770202171681411891456004902321395967673580718951091082784567121381592173867504626778110426163921450816697026903113237750943099465691554583578544732076625962068520406159049790411376726331260060892180266684623179342466998173145390599595933587506808808704774625049973542817233282489772565694028341768774434839524512075140226698669687531334351748637977662015971907239903757633262368789268967938949055156483468811980263737999021524818347654008964905072120143380280425273130142601194150858479080013496270070804760478577387878093179340288273306719841660632429062772690098260113398135875662167583004629678410472547590805047611534081081717195752773792205224973045822107801746028860790558761144897159722928667707738897577978915233443479420801599436598503128242772297145469280592202257730878828055538686604221007174661931105695602321079296328432466808389693185259053967320013681559559534990158714169627251036055269309752928722306303474619883507047259863504841653213413998638820630827422279553279762083110844545552305145507142071545224113462887686067088089146725969811746508743494869218727352160439894926493308067655366454484369153956873469230660758615639423121085367250483149891686700699892454085325017320468874580828749547980321666707881395827731917761808103030245376860622228321549510924814573278456284038998451172524243229235835675505826593639008708258980857545732316288505465552553149693447344227283713596379818233396764490675273056257233990186856236321592882000702644631541064189449835983673430957865672754935751857247305118500045784170127295859822922275934016111439836601895055435268396822841275722960356410240463940228816693249873770850178830910246238455467739805187000209275421769754417718793347714118507484050211601432663717645270995955964105830958278695688795277378807908358898031041196884481042500614853488925788942325354185639130829100954875871100)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2535567196014909728527961315345,3065272472318420497675163164769755131417706922439317018775,46381420647870127121394711643992875850034524169708389332157202138465982673,309521021757291680311761106,309521021180690184077531347,23964548470710855494246880462235731941456093581510667219630918374000842981,42388365009856058952984241292279078079973869377769,5174360963117194696409209141979780315047680235,20771326816993160454655685795010860,1951196625802976387225718544799,277818063226809448945831058095985023411,680641837828663489052670360903226650941883,1897304054997577636219186295856226413541305015376610704352873676406933989921806847]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 34321535207960939578850298959381265966395939524221585347725980200661966777871094843119608149472140357029392966059843927147995987538840996824824905228452232897778834145940359262059786252233282802641597210943552052691504096109874812964519500890769595722829847840756594459884412382645429019200435585509390771574491191234154931327502040461889943051154386900307439671713663918254525811999589828328321944293480016001978710834504583761920265849779264558345116017731504211385306800851001655788551673407670169478035351530439862776087021685935044552446211421782242616723264116502405985133158181985927701732273659444732787871538867900053358098347698225480124284077050916031293342307252545615384881430305416967108281199684162026461299752782452422546874154478522388956148863992569448019924569397935648941102924529117219499575597940031331179223302017794162460175788365409724319678184976512938973170835758005122151701596236250744850805499436168873534644119712764263132468869807772302745808037504696394649633129641722294543204312946964644075891235316016859696301625797108414183870424304693431409934271141575319074582586219741866475920830440314297204192219786875762876673392426792337814788172830639324770547104715748348724992882217127567688297197818268783629459411133855716664268538500006492286747434675973427588957721946724604177583016345756886743494430654687387514068573150160049406601785569931293407952003464581711783013571989268554361615987938017068675127872758265546837410199231553119840988736483530642212335314740241646450852330720678206465628932534698130513661389452063876775085664562387802108923234174751353092633930532148215592098531344379529160149191170338670561485046532665037562819578627379755684092440195825789479347792363680933542182817478857032112848540201874104464404990083326434539018907793543173454123958660325826081112116682678050107790313864794615689339459319783302020574764236511352136510112945767835923226879539437185779867143394399869926602610057843876928408652528558975534199159399822010519400165330816391418382880943198462683129919027634810900932362958645170408460463319944187145215010964868785768107773018081945685302307198641451880240141041987264341915821886460241821155643337570596075317243729130758641481730775258135968185310438021189585910772458697974223933084880907102099195025921937644024157098439986639517019889227817365150464473606882934168604800235741127007209904497222291001308353921138654224458777912247530250046165390145444781004911737370212336114683347462570263704401058175571648971565601660141923737584949408947425001043063987522993370723881781602906643182055489927226202644243251091409199126233276937136340325099381034003413187181078456806749742108437417437316110093975042909957089901207150814589622334511348868092214752559428515968612643983248116584)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [3065278458994502414386241856613751145492026188052996184708,4512041061309486259224762421571043917481087362160628095627,83085918346450797260202215567088704143,295012141034357510748789613,261145687928841642823146395,3065272469030041813680631598811464257806070128213468797911,2480520800331204022115257835045412002331605600085286936508490261355509,309521316328595364503641082,3763491271455481050865130691579,113091023054305137632609801994411736247012611623008415372722323294335753411583]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 39357265198996839078125170905698900717219414426401416273283184964792067694550473055826898640187665236821019740941934788155758633446630585556151597882115751660277502680383562601034343587339392467197484091717015834318931018462254940544302512955138972704259405405558177768833402046011790426395350674814771433623796732412435997433331796266170762294775490460553626451007737591773837426270311360635705736277543629934049256177723614738020451519619331576620280734281045201369078197789662601487962112892394187393860510068429449308124080489708458587989646564594290628706051872847369289562070944180741912380367749420539059782199458966873195683245195983711939621315338042637471040031832975949625645425628437079344174614894150250704645459139287712737112114987951067589062926368293191848903996584983500459115639839110939508671873330080017767934659911019585823703004562158769848487865120827517279133857027617004709959071686276695524113268607653287119306225560568232902389603876642631153100983274837783832188171970641292896445713805562348391875853862201842550619778984366915035077259217657325008067078484445086267869552372419280175976831004258909738014741607055698919097160426403766686200442016046074627415800519380045190261919415613145818534214824815305221319606485170424493837563182154397516535486335151893820972922811579498327317955142291221131342854019495807003424298361633019333547568260160735295658915615005008266866547655372326352359035403206422641262571526417838494105549748381117640194319882273233581241709526055458158154049829709112468055666286049276350552570301712031526982501389010937314389039929983736952373773392554993948551196903307894030443844120603740491876038682171387207411762353252568645452304005210981285491815470738243716070312537485701582958339841157475131973257983554948782257732189085674878434389650426772935127518913551715285487613072543919348388338738926411647262672827581676271220112944887000880155427404018911796388631871604979711251131017247509170685938513315194379027772643183103894724138178605072738459652218801563492450349478761553901607896492483081241871624744957430868421521803393748712090981092927074678156165477273409395481598175665638017278391856434032727767784128408990098896243286136711215389254516777721545408436089343595173539999903473178646575488763771310411625232420672132656763836941824461800590709754646597911736886772621139904262659677640313713854468268116207081527699944556454929881564170375044202173477621028408559914573950277935694575237612759658312158506653473767576369847397068478301927765200286786358827130268790927380567558922264983050586852071494204924762330566393430726459075715507661310498313025685884886565646462549650504528087629080922242499432783532657215410361541458160203828826532891998134586296787769843983307741063578499202472895670235266134110021469417438846696)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [374178767969054655665755562717463735651348831384263970,34977260815278487690532,1197938163022808677815123372707486578302278,2535567191292615268062612577611,649561119864279467171774651913153512460696988311936355,3549230175824272740,658847811715105648047981744882722844335471,23965343830275150346631048827624114117748970199424936192327169322147536289,151275232597508201802004494266165632487642573233585,91515125654945579092689137994660281438800824815919958125557329836099738567311011906477525,309519841453951931620285910,23965343830275150567325374681732253024338738944980588281440246167167458779,2822620569248778707427927285212,23965343830275150346631048827624114117749538146520009692315132280594128371,315253630289449926658303012135421114876860097121667347060147865772627556283150749649911530939200038635301419845049855]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 20771518445318871456483802263663443328061113139742579419830504350945385074025442029496319331695994129541952820481390789037297211779143634158073043593614904347063735570816301113389815321643595509677983565832576752511474637555625812479472364968700974276743874077796595420980915679544322407505711925992227274495577474045969993088902507489903456870124139391464975093990397137472631033680105925733378071773855512487392061078871934305400835677184082607364131001143454025519692027621460776638263849050482535414240491312894918493961925541545231553947143036585526857747972435609001218014950827185221744036307267802394041450263089785437311057762176300186784425689573694144973805229549038778605737353824418155512849922562753880903386627286675413682861898221899685937480111060766365144571836043809311811862426416212436131794280731362777336222925543207860505492383843801179841616162458115422499002513391747483952807955658518750598762519820707926075892669151634781411797445756106736894607278043713552403252631428795371716472201780322178512300608931348071813423321479714242019423112026400804731451721057853812957671743052131854196013256779501975523107761768008845889357946856243899655596818419391237100947543996624771816377484995720751752485193773915714960583441559558257393515428037171590437187031729203697900351582139324094182223782200057201117592203837386439666881887780404438764491755614530859490982225914750347475443851079922078768793636056793589469055152980492918592815314508036548660945026051554973198670386639746457916888862923322587930294808330976564418294065245430409650332526849695961019708812253582454988458575178853154993611511625731616639224190621068678819349032294929633111069094929615005251353302451645217416449508498331539481182337888477952193422905878468209976542315513360174289462170751733810621832102112724178903352973420577560537541557139513262713709101005359934280970910262071544253725252996506195150837064745219558785289742342285314682063487337322869934703964960829379206831626334396956573038898520141035652387119905913228318341711536193194028450516373988370263317432120168764314125642449495199385140270713367493232760223356177640262910165818594518439207922482548832556081220557461471826571400822256723032393975648301574672046758120372117177508968291649444187993723625071822200150172634011518122690914067750122720369849985226333748572577527654401270003655032636104901268483177368854723645340604275438542210830336648855517820250297024053516421733589058473074724583261519308817108871272248557383503026160150555688645004724503530191066522910067304264869359476570822171242666893761207183961226453117574139553799762717092374580481540374182330173481593539620394235509871247557725137967221787623957493277566327701206167746620240629425881830048858479561676322526470768267839104402245)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [60155536407654348574038542859864851270232660811790681018839188853176359454912829065787372786606562819,579265416003336250928860978179176371477432748966769645954506972686,170161468227340441263691931287271005712,3208536458371323968935070829219315248586381814665256493701647971802644,18596551996449538072089,1181545458359034043003303061285795555630675,1822400080781674389104430440036,5174322843515676861567346148466867138154094195,2535603466890064579184571407991,6277835138839203726278978996409780940882912530005119098619,5174322840856977451371709639765039052998991614,166465043722673780217705570092520842844199755794444567177248991796585287540496,11419342828646487454839128468262709872783318905,6277850114117916709369285306512331933640334888129493655420,5397308518758647019055452650082614998029131667,188763438184444053616819042146467864469,3089882205865034220790378797467198376924171395856557694872,7376714400536061446143735680182889708646729381286659369335013794903718677505942497674978438307820,43592706479603566956914627688232942671503274928661396174561261,24795396738501280456686,35126762262324090003441,295012730663685696769384437,1862084285050087471287615643638,278081128415299336834932727,93547256452274684741491557973108352079500480110591]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 36430237434147990158112772580465110681225184966712746930636662403067385192722711277147607136741307841812193136283193264247772455115244531975290333524566626212744286053650464283650433881246978729532500737285825450433543625818843940725136518460490678372054873520746428051935623767023827160455881548179692069750600189591758627033920684545751971400138737561841107113278118706509576021263627853885005965210628840165416655243643196647772233235743072978830796959511514286347258622340520156622350730430435621468260697574212817787261518572727152074150518476388516690749878460902561926878289986065298340421438918535567223059870314518987888731389879751295318436185792629195957170291005045347263171875294198532655576977326536791192606796063648909848841558616057785178183957873036132558577305230386242082970730951203728840071262083532677950402755453193051275996344625957134379627604021294745817317580253707655620010522498029184941622552177947950635957702909779206333431799942757162662853524791836609067605927332801637413297375925582223156255536511837192070048666487424410809307476764162677962296517837059789709709898987804592590701385923928082915008469733265044534919734610260328454386600341332497358420763992755448761359280625265520004910320670609331206872382996601359642973786220013529033095003169438723893026622008019435971861504045155469424786425730951974650465128738004676998691171229425702543905386851543781248312401872705655803452147969452268998158194209669157178712631539492402029843777575192312776724339701107510558985446921764370983723133374311119766629788730196241342065035394559449864687914453821279061476861251467772058027415121690712225033105480062100475222109261248006862575052598864333846751136842690053986349987664141972396865889723337373596584114875354770289863386732245033702711854549324400350259625694187773587468386022067355164959859047005147811504242214951616090706271861874918550554679854021876809184961675314833913886758988214659988970691745599181813130407891531759226619706739968449441508959369475621931624231367063774657683619466100683530153459686470283933266572452093215748282863908910581140035371898795059930752616589320809144085637039404614395529031725388984841303369705198586927790464440108615740880093520816948347406703311138826629937717420076054456364365117214665796845030793601128113418987169639290809221516661376327492318445756363362335969836851356449546226155641558205260277446159550259002876082790583764020167421842641541974238001283954295222385999072680822072728629726733686218459283162194753271646412446197542937669061300906147261658847126100708743250804411563045847082250425962453523454108123666360273043183068996371331186681454678079431190991234388199028155843700350085164319617151363297243215993624680362376626215583085608022322159025693136299258246646481491639251134006126371992971880867994881939866286240859702652289058095668)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [162183422479377574523268365508885372932,10571228424747354662625285058721382733783392265,500954136062493837708127184733071045353483,20771366446794585816978292242800666,730409567712768916040561104438254665990005277121863734,85080409535697858171204295729114800184,32468539656637070860361,20771663601974991489778396503760978,35445607746306579508227811994472798185064245977177,5709649621961383353908069061060736727443628124,15254035992299359008612283017781558,26173686966865252414980360342870151701916243100850089487673820535974945087,43591161643277698302928000690682026531622960570753682392637783,1125519956778724709700121685324315469268432918396297571,357098796181745875755028213367956352515152369510346245442313019876,231611788385483146657227543944481531638425126090794715313555653337690449535484,157853596174554855669610254860255883631604122018303]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 26704398928836131824515520131728865514493957365953345187983876648235637016220811060599431551766999311399898378735375791304135589269220214002594410089324860629022338581247864189260704843180198981458280453035697110875039744952360378223188478734188417984257352929327772707730625957556050491759644446737529818568280767672185984766515843484686522050613970991509303360593378739805169877849105150909047092233507045446694267477953461959938259024371286319767221483671590079242455856405369577471382699676610305534649495227768835484594189835175677241295403438003578742744499361386354615823265836190572325470237673318559179861940362658352269015995573027807224120116813370363684856399353487016722509747906285893347796603068791142404016740440536756659725832483135592647090181532667732676780797411909321259492115565374913331796330516500379799591844209760084204610588119123807494839634264145356688287108925543473274872556085277835519553314077354399295531242871958560720715028299648254469527918125861822353855429009019269084598509391386562900854731863509950293127146594906526247855536867515074556901791081753295281908822322408430823999355800361856527564098565007149620496962402015860056929124788943933800196133273421973635316135593577616031266450922295895904733290795770128558358414052777131555402301759292246050538581322233590921076545754644528220271570876833334426690807469809151377519540853675929336202288958640500672356779369105406461134476923343751387412648208129026512610140203973142823724796685092065619996012587538423822515649264389856769913399880140318295869334516926800145596194087432655458983633129947348696760972329888505090895860478262702675764301428689103059726958671218695959112977099505801960493900655646924432377971556972601776954864993854300206849676881309767014242477422888317196727577851931612043353746789649969456974482685937258651207836789196150145727147460145535421766476056916972553193349584282428437304092623291832651013531782331655179880316800545222505220280487508540655991640002929795136817356061722823110479910117111025046248776662618765351494100524879484187141958582344432524233252007846237591318351568332224740117334919521538940029164394891444443464755042311876215000480008448803022631967339641265718809394778707706904976938970879747428862802811778926442045579913788063521288375555608948442580254296908531454486174602475058557340086007723466025154989829571266519600443682390729362986134389779446569237989744206508793044017709959696303745937079654453863416653763096143131077041588194399815325445292331172882047024347545729758417513617928449914509326258591627564597919642621766293421504992955686389343302103620249611064688601767991924716245501115528299793529301134450418326309830118221827093921004807334669651764623809885373678036646365610388587730793463086374120848847089291167692857531316819250600607891756)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [170160332214349146885807890975955641064,5321186724032922156119140709242441337469416559653458961187,1198462580962195445604309558053,261155132878006552507343661,207357881465501157949907293313001241470604214982392762435358581705,2416720112407803767952223396813,13915551866597442384100081151597853874390966094140044251377509890349229036,33588581530283629942862365277873134,60703584323065982600264796411600268237893202288550517981414210370643337908259592959670233018012951551]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 5496508651775566315521619729839004252992946025302242309990323702164492579456514348224134965263971905911260067641731342940297228507644989103033517121710800813813111192788324181474932581825539520045811364058844704132328617446151347655253772514733277061293706782535723071983776904417769983839886837722246657489446863552011353057252374532014634060028507646436893395000364011016153365766630330456394779181131736077037112495822370460777084685392872108122291514755062853647874170588719284347558068403406215483438952249591524558229803857283028206523345300998058983934824359215113901132581716121709250408643252421649759372557598176046896321468167353726019711287890939262246221575881676351409807569265219471312853591952437846966570252845073727141686027063547984803938695228219188134850434387587391091590919684539678457948964777367676277301901718412595299913535258031303031015722301516547872212676303603636470683255390676856876225536521880891169132761087097912069229772158094609708641724206073334828230961807627620450233967504345944052625089577798760013660316081213624928554890252022288218489328607412556891152079000542714816358231559808661405600267100094524245676325875920935971493270843296737050829048033253298028927598549123997015357374730399503122101026852145657704900027993754470289468794132176976000562068625385051780243558594622331000569540666093255353003180959587490371510295581266339775604558891937978223317680975746047659944721909549552194316982520726885366539916400477645365511259259637515130040708810789808904992054872200529763085685584697360704555664277695331260488406397675810750243961372215027389411984817345853296776455474248675923256697720503095830877476601646871347584819462414332057231958335239740687756989842471008999055851231277957113325696729488290704450857614630264085131118233884625024970664304983867421658976621411752147845185828193338700918842141083333832951601193516304932747155166569632668417949591582418030806266376881497922069759538391207955219825825155800656709461817091231110407017839098828262399534880122558470832457538549341585563599689012115604474455143639627067973902591399147369932879351937326579644783306595198931716060078379519611169005754981604171079325886708587268952994316464637074318585468962512506871614340191861040165806834428905497035726109425098313668842650296033932260177536217976184239398111972954130781059742512715937928606556000216218559976044526691534121089867514163953882890213475350063860816480102611568714724405337377834473784374682054292174698304539511028583746248601295144369599978778209443439695762314811831181760030510355305494646933108055719232054056641471868283349951724858197424607383381797999148113253948798673639154803932999193093820391164219332367008521028047077974244292010162926017254773529421299492)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [25312241389831683918638181890301301927932901516474413891085447,207357881465501154661483986040695642790787844246724749066623935675,1862084279737208899713297310931,13915551866598245975766751611859392275002264321096803244852580878626481573,23854134055215091290570261720908304503170662022739588389373001068999501241,24295845816467750113448625696157277413614528294329966139358174745683191237,5397411977226668329855939218527640992669951435,481944784253094960653264939527957595107409198991566288,38483109219955242751283594029429097188649960353701769138031660129121369509818369422063204781916931256648424646122,197230931816917854593699473970311228425691366629607837226468052224601533605364,85981312744965659108098745345371166571857778648487122894087679]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 14564105402072804867825860047460253300723212411080828925007523781622914515861628224750246665885946907784588786880384871688075961090425083373708215411433480379091865278749540137781501021365919173821515606649254459663007307997979684695710929379059987899160286689434337680812156455255029203294930514322989444007226876048755590415969572916693758136305392819123683078263755550735661336208289107750534223207508459040962149499512577404451701209774510830583477180949988617650025477263471378688352075756058507659654357310730376039624158499549767164658455143800286391087057342862165734093267915005007980709919932589854076076558096829651791846312556807929388493736311933098055283117883382222043440016510308612039645394414823581379727874206133557085683283041419542727664317802318397894662875132302968396540327393043232336540888550348561428480899047387160586598485319253324495430966721442185860671759110947113535687163761330303959684120594792462699619880928165297055547446103561075156962710559005441692083649594693481720547736773087031144161346718599292892768131855859137815760466265784690118874740725346852892131283907801425118521171830808051971525268977139535470855391670027641041815262624930920677911338548710678178144790111014287147957866943391979897920340011754601381228217482350441802070183674921229281474934659825942970513398383731016748484087017003968367791651370545058596261998839963213204904013572583567101694731415026004094069574576004513340567510449730297269356092277886784400777285966737889362061887816134348916591451394237863666349467952755407251307335912523142579871414828624548365958446587289913433705629302657181134151491265279110256988232912909178425993417169665029281159368251871422516516324960543389024167064989554200675007820145616081117520797915984146712302947159786002381141935910610161281363522039706224618081339439103570741044668251880226088975794478151352929078461063669301323371396221446310624124388869393519643282206569637748274985674253391289214356627117825626547241407785721686064704518902342020216671148496158877568183339513553161219874519472274668785125744258399957309751497591686905082387674808476839339403440159580295087464262002872779789721354034405757635676922826529546086111535094292486827497323901539401719641783387751432456650870747694496193415444904049439111632448086355813868772382782289431321058977759445493596233857309549322199224644918644634390002501917798690893947520975112696811807487172403838817935412401034409877694336665546224042025479661822805466920878207151247443249211807318882270194466227219921354249465121844086781159898429423382190126533622736323498592659492451422812406199894292238038170276301592636588926137549042894385679273132783191333273527595958916457453154801959086030701989017042207615244901718995723526072390962384672)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [2139382853850444941243904976692,309521021829408666232448896,170158709324407545182366215014141847427,362206146556039898959830976567851945154327431992207236,20771534851374907582130056791615367,33588581498849345023593161589155721,261146277720231247856035722,309521022099644417903323020,2354194538068269383402358578213720796606975175520277391248,2305124747379482328576365200796630611404826541144938801064,170161468286818383400169332258560305080,4193019272722586851936791041935148531506112450,1393962748367845812662584252497439267776455,766339125258518418349693129643087976816876020432398282,146230008974524626888741065815195412440,15543204033798498742296552839783296357414141651385575110824650398978210470683090642922,896387346776951572281062131029040482566074954996117659960072881510703138912768180365658580990,26861684276324608960511]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 686547499995869462419487698403991547030243572671337929742446424265141276674120825473966151578810744942108417051731565452498166008251593108726951450050697958559162079671800581879900588963359287970897509440596118107130246940930897425031559806583219744124207574290247481130183622526154256439746772459676589513558798147270525083783095482397737300781298702904186316041561115530180888522441726584821973637108710487046461248681471173443983207431035745984784255119044526219641679501489533728168269930839941573719041566634871247504553965969218423034183783250940443344546425932604534046182206628355989430900025705538877833688775442742963556145963072473455180841440039099379437268193379097174206760213650244152082417952880390224125546422348964099851927013445294510509899841254228459256186633826389937969781092014376015795033474931666026250250045730580714362514271857067233628774308001194395781115539546159406106566716369619420288360563227669230702825890174720282526824414139292267464485203161034734644274274954653828296421634633071743191467553954604572492619389395950982947036597074779200862106640763339849394631352200291824258552338101817810640033612912450046453217972606344828253221589262541884922355533487151251386325944550248351356435643314213373186621841969781587649775859978048175927831149237357585415517572093857021150338021578856879934297700746570538881140221275531636296121455379579188422753492276971906184258828488502793975480303952866764433878384293176760713284574112089303594238114103234366522153318737389903856209962473996243181816014920405206318248315972737468662375558913401620243649114251575313037261734102289013552676921919185979650664109341939747947223816127741335153990774880153816053672057363766635912102107768133605726385302855674242372655979633982263399901535755483488882188866583893338738251402164178315858709427665770849276141950096858513937907797158888197689359837055621074060768541560338093606411332366542030101458426312670034013976089451685201704760313665692754978737587745996251333268091376639038065594156746439872206947931469369282005100456025113425660286352307902388755744537990793185217119182309214202646084682306835476431816748596584385651136713464721844029942988328832334350962731785469189505392695009568526474277150305506314277260909399278035374938661029890555044638109106502208471152017519637592689805264557783939491728621597295819758950395783619016064920915762245806384574350157822715991743003791667983552149181894299536825165036179833984453112714373186059107610538777667193699323648325999226493166506481428049214649708459331554719832450502276423103783154406113187092895879839325319443935831678506053763434214352612057954665073485345940849481868880934669435242377368105778605020349714125614083020487337000283147628579694444097516675870619904187691247083019963068)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [281387298264096963937544510845890568591883846264449420,10884032354509186571883305230816346892091713935,44193542748481348387950561950981524205807672154498841169783201,5394719571596305538117753036226819551754497739369639733668,2925338529181826033682097840290483282259218066505895613259493845133766,2925338528779723678789846605420243169600532119225238795620059780901352,421296576667718125922100508012556933081631376294182755188194568687,900477827725148590890124650520382799482711642635300478162732612257443167521549237091228084735]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 245229000517161744768063136140765864427259500648254635116812014521096676254709617277081917232765657604792986648940144345516839735428390657018927026230889504299718265674647262052343844622635564048907218227384829997433770945976097636598582578437910732889150663865845668182385425872405602215738741159918710775647311514619760135768770557821475766337792783752244829842955571965649092849559353906505362494586870190428805920568099658187844925027952198925134090247895904658272918228579242939381395423775405828801246980876694321033633937139430822913572633215403633386151480161007207942636027384067430103230339953629781695649451716736118265249858459421638771378887104131099494485302124196984941557761494362190095663443698955468920167059977411685337842845673281940201674799933053184902700857227144131517089411960717115718201100420776197645178583617233460125487003586130761242272027202331860681577730355133339820727379961676672510118956539307825094881074410183183806153982272056609152282953090499655796162138742886047284271862678481251604603104867543876635715661703937508132602685304947649076958240420437559900593536131250915337518320158545469425098891004179266510124546461030883493198988253082343419804850177758146505600486888674630482891140672514802456404102159653919237923230449516404609264001888442171329687514701239388676480871910970066620169660323268438229089821710389412849993117813054614114888666239377886418811983706186528405602097001714012832850290500480396140053714676977455761071502642991070895828961782226179323898783301770359488832098720901691867854715659605947874433346094337967765693500028529547936792530242904380940231875241362964660279717760098635021932208893098879637914395371845343373493401257034727614562207113470664137035610618632509485452997225074098457919581683908197362329985108262320537342210375337261212256599197573560633581894002914127778349642164266179615150178503151022514541855257044034125736842909052868240600507187156053325155653351216192270367976500660589320224875507162467382623597357901331998742076177692728147621371391752737487071127479515638534200126269566878287682732338971405159719534025168609327280351601789039781101292311502796751864136894232087287660549755998648248684166363130817410289585552758556972254645326344603761567846586556977844039158585057155056790146875681593951624285936950356158315672772346489454397248967937940877916253771520599164160685145972415146801179858255238003480285952185089557747764893368219546395008726630098754221057056239050868914530198286279901362743122263014642747758197010307583542172339076642262395993243551574683425307826273036536864645422987654656488995423151577759591668094157374569820722682571569304872724094751196978523850106494869789713105074491386059274191772972007665193930680936970888813778472810482407003582010817250154877203962839893)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [281385470718022497175515480844555218497491920834685802,5321105903357084138717356961693813114242747687100748032900,5321105903357084138717356393746718041185499596309840161770,5321123867770503828646434605165155875569307197306650651642,332941131776301660591697412299335071500275103427751309266347688763189227973631]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 857712537896530147829063791294879506770735319096242015397951083382893167159722786209527606566627024404777167048942916606729240877330051358414426969426742116044572097322816058547584512529894389350655104275195365194764149912559802776905999377441541130892166713135025721511206580648144297753776736410124303863796293955521838121387784976595764958685379399689989947665276074298877819113111155732909179775191831535577564814574578237916706392795397039561467389777654175745271696343476275285274572887848124458056377143844240115019700852529390191280514638615120247391435520428051525170196632003829936583196866422359797781075081501615373031736215619941351635338641503897093233835125587565616542224262589939577594085428571088046027221999798967935700038054830000415224780907572853630522110200673411497214767066272024482767716951948034019819193878738997465017627413038483657739287156757857657230642238599183931039723107928464486207176819059886833639482032056021939389766160118855326461165845219337532467692634435100287876946940896475259598304466987979394480667903293594336152483621373123217368110768709939969313479650041188709608377549025055524001174437735521814256487763359196178034205973275347855801705135145585114078128967188236106460013930552561537782212306051759290913957105232149717447399470511534151373497587543009511663289537664457276580787021807618993764514769303217886049656304615489691139372015060469928835201166006174996160461475913351124471158633952765535941018684036021297992214263378638104877944060092860443405669823817317495401939944490237356019224537717326225927266723621466253467840604285616827107440930599416373874893978147173587772187570087003957982100650990728519202335588606141961095357210716553710651995053907441371217774376804571312997714375352526859049464200481307197172752036775788639787465963844477465728273956003826570777662755311127267173674759129542552951233548785355582486200694730289573680501805867994495006742062515072046919473710514681266855338090784355980970267482254795603384097628213205372597588971825372804303399088987093075338406063981832749453699233910545915722010640829285553163678805263327951914778323129438770619037265061567157509038247143616770456844523779167329040036918062929998871483543349305102887235082307994054541878365548934835387961098937885395161464273330733993005930821590030535368617563261662072230814217812616327441953617802187929163455422818950322528432374050604144340114105809266172850053244479471804497004902158486288553641360760549488755012232038330784070306964164122356690060060776202563881902110649270340204126616119371201044235138551887375656360680493406164852469870300879607603755679718866432178785357818913147847129487571952482051380939989879538698437868645910046850238584055870938892875114146651356659336165008639895185)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [34348812343508605612245542095282619430100382411817,454574999820965605759806506,85080896432359708217188662077546982447,236630168396481928782963299904695987258,529850250163050471661409876325733963645757516629044283,529852442415506468015787181852983038070287000527858748,565740710577290762960548901485081425553518364108942397,281385470718022497176083388313457760435282021733002302,281385470718022497175190863252066871463428486850571327,565740710577290762960549010435894583584986616008174659,529829423764718506294825473816867756612727419590306884,565751672508674769121353843320201276952850585564113992,529822846338246492842775143036245758770429400457571401,4305962470803565642,362053187088521665837095580069899644788612723621715436934977973323,28927161102461859163212,49017397430244398254051355937821590408220112294064091897687117,362038523778867802550831259665807031679864708519397168950355848271,17710892081741086616656,454574852319145377717316689,411052636774753270959336531,421293362816406950877983840131257075281884226033252721529599454295,3387157494937410473054398377048,222465965307826231103482969,3723985993964926137249604332634,28558900489821458207910286550953052,3723985993964836091648558132317,3763488853161210035821708504158,2535598628087192530390775524447,3723985993964836065257055874144,3644646609242095470455102663777,1267801729533547841065360976994,3248549315490802066600730979427,3367459261470054914375728950372,3451278010906652832102696599644263143759868574054740295098032871074917,3367459261469784698387616656486,2070083603224962338983527738471,5608032602848489292832288214991668739478576155449563966718594341039208,30506893262560675132521545144659049,85080409377237905626770460586518670442,148219307371725043276661224443210329195,186104982232517322365671068919057247340,30911660032861337989466492813601901,38873021591048567848504082611462480130671193068785542730731693100922727534,35049202246809978369700637818121327,85080734083956028040732793795911249009,80425758533430589018134332803845352563,85080733846231645060448782714455878772,80427462394501091991190860925938232437,249922448552422044208484159472370609270,696981373615817341632513630564387830688887,2047282288028295518681825068084712668163192,1181524187789909565274829165110598243511417,8385886066379031834405316965822379625117543546,128621779008942860494481291656733814726587444915323,19285561655855263145649491826679312553427781637339137397910652,36963498541809141389699221863736862754575191315013451045301375,3451136479436081678302018586195692666716938650590103685016899368938656,34536322565486464953506,81484336727838340336649520395043401317149887851708,873017064451264,4144310963842457362507695183416838406236061103656699849922,303472260372298475667942596,285339111073832814094216390,1238086335987229891461845380296,1267796893830773849479407365322,17606389428134831020971256508378316,10385792185696870026214208710012113,10385792160306032874743317551574227,2535598632218290407786259180756,28558900509164714133658722028547285,401528424301377774208952518126279899040818401313576971140650396907,265991426019929860462767384,295005647204031172940557595,9679220394877450259282688202802249248315075873,204065064594643713159343149508762817098111834473168995476006137126,20771604154251276929176833787719042,401532843282865889539134637387904210270563952922159995597118139787,151133585647605209122008468,84416120086069619899548297712387517864,631625222361430574600788342186244982861236,22499437744373243339916045657084508379569325555102879886503396,16949590005323705854446662890811864595938864618,4610120775559215422943034286819507606762545159224706395641,3289422877980647185532949168359519588777666158890642719503430691122687]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 835645756154082548101564382228243585725624782762673334367260630877023516377427547986346805704479493165430787197284397709236874001926038863857116174327803145705638735367959562333342415075105559681255093803757670626668243698361323840751388492965257105244238957468039886317866640023182637405468063173629236450547057381227985796645648682309131108746539072079541719858739920190828491028244473965700862208231848469763196240813165190959078162892687520600475307080962384157737931592134582156661581700004973924202263265043824536765107748016630885310913218286410048844919089915471362531123109827898306801894314417198439102729130287985605951565865623412422470456142675374368975314401845936599719181875224357659795516366870883827752634924144977135072719695169858240733814730024154186180700277046779781038358368279570774034341426736609477666062901765208118426458819936724235087159878234552205742970035310661957925967595899147374881245091375552997860414219434729640158121171820357862710541679316835024109254037159119589479576907407265584501049508386689802333719661227122927842759145783665761822741017227554235311184980488709279275587125663407278274426247690003635939890674275158423982460726635962803575157048990879949582128074704502122975001015379624746855649286776850194413761277305010735762895257660210753858750329067043398501511333491327343523310539150846824134037411747372001857058085587994680021013884633519809591743331911626127393660786692713903954639413182909144855752865860301926783970259243525087229569199047653290052970232914873124279684019851965085513568901859564955059757333153840507426118659551044136983465190528077345999202265699036966977367799658165269241903161102692866805689847934454862948339052395524601465208476071118567536693519981270660349444518447451964276148966070175638153550391901886715533301179826420125216874959823249790381159894377352825114573275301450952138290933221152077793326632955342212538976481345007529072699702524023622080191374076605187877350396758970018310417475262733334227640951248337458844137913444103541650672253485820745114971430774691667353557409919927719891864027566839060581887426416023491240826638281637031142276215306152607695784643129871959267660576110585379443092894423208865444568257570014821238825875906435577460569624375074706982681750527462571206549007446579880131709010704634599858913038902663531771520280238550493894075128171811190560679751993922954363653152746045426612573544998387963061106296829732320648611749581873316851972334214557915102285945154538814453124885010022317031515989042700055921776559639767576767661523606142632823036475920260565654341125926866290892945907985093985631147023669460478164768968498574056278954915230754814904004572896947682439088207559888305849605554333724268990737432692153620390657310984095537415567130987478438295171207745547224211854837408190347684769614372165997345944529833476563632152959816122029266042154950869140459214017706462893676972247986815029385544674736646291663831946963395924837237052903170399778431820995792635045714253830697368975336473408362865267149889734472789743821652276996374288883418270100253344439972332493539894538187652523751524140815915257259630140)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [6056952209848760761400288113179208426850435777601051192980,24106375788632233615458007750318225764924135450240838275329763,2305124747379482328576364308231944258483642143780192284470,289640943792096258950016721089514606640063009413894065478720188217,226646436103957256489237184257607757628,288967807390610255246847853,14026033772470057426206513455497695311888331567978653278726225199200628659,24295859301382820130085272312745772343269376718518686826580984648882614216,15542989097440544386296621375558916100896804968495757635164590955429030461486204612557,3763491271455138766296455213006,1725591279996111791308739585175494015999519557083129106721600568455125,28640030157249989430477396732702681,3154649468298633337618077866873093950996122036119287490317725080907744,4697645168452268605695050993863998487994005826023184402369680377987148026193379219779989007957527843412537343]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 2292369753509591269500537399476410514299900251456080442127981283094754111503567424523383459387708824984617545259006737095080486043172304573267543023504983795270483539814035606505933290777309103004015102129387610958546164305170340803709722419614696654921465256946236787711911893555513956067232796330744330505940124712382812108000220522844407331703378440616616288029021423328365413811338611788575747329927093860960414380048261235665173956813001325071257591411536721239981170516105461311234097984720692571421512053356483166535156322274251806440645784317203833557332252144408601841057299109383732581559173740502666859757245310662514484231147481061770907867546038178329322489753442005045533077989898857163925146119191012020434707274913373583954916250232190569833787215752173541316916149631455161770914689805430418196156575895736530818128835934903376369483342972058873315011799300053783438132244461552544116106042584927334617202934805892103967562055616305196849252571158431143720662174222825153241321758610144112242360232453918238125579308013961054384480865977172851895724244135638473908690724694073203082063083355829095075941605301965342642684992642422656492695417218166604282541724565146417282019438576137285906343222494662859465897800892770438626229808150430764788428000497950566726891166720571041601208486012003043001841217343992614381853467347557203936330519860306094891291209594158555385664096142669143964975044104181017077348856164652574771265146758190742902439245036319530774442418839626714370945692492893474632968321154574152850886702361142496786647132358307291725165190843866332629900554060347853693491974907400416336631526481345661552542019379894538681089134042295723404135151370812178332538788258838605904152661415401028038036057430106387564195000735379211482463708669873553237514056910064296030289234833841500582434992966622541904691254308427872935394196690596164693832779466955712054053468733475849218026452342470782664561559919999342484936406893660775837417004822511814456868168081547375502277835227414888952611510530211787046802217397603389074005633703558069320067031781594209436144270572415336295272456514365974291977158945871935995731443736701854998375496300314041046683590572553664293479841642754824196829272849341055844632714194639576916551624355066691859495595558956111746997773899196140516956902204390199064368774598243648770309188219073782704841095516443919049815003716041705830691632759417584634716918258067102780099785693386523955631956441648777238884292072322470539372820607068984086830489953780669922989089940644396295704494114788829532546233143338709659719406872008164445606737469093851314681014187271698542796143432281133273996570726794928251609711729018592730929239519017119541994562717759693545506971543276817378578464582206906059330769044604961613704309290729106811854946118686211452655708610004911396820332181668301530100302322078952)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [23123214749892438353622262155472930,295010369642523277441134628,309521022099574049157312550,143572526677257799496838896751829086252,20771623995146403237001118296862766,3377253974623127430855205384326,385073378728117823301750767273882695725620758009517424503140020394,3289325788390779378280697541322497755814907496811136746227685268811992,231598094066981694020384546895986829130132939346730308843724974739304281698538,124239058352607228393562359410718467345039623877061,2305109776122040296869133573055417014157583660374607163876,164170043321144034932062507691821134313,2967192752587078852278935035426251855283179998061988573674,25110761136082963778652093289055231792591257462205326599287284,1897250681087283294169433878623889009321670268094857990412200991691609724950835711]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2351856534133573762276185797756911217202866729660213796692821326217153660631986527048197621214788084723281872740265172669418784632310651975503471975230143543412749081666763060389611260318787571430089931988481284746088080397564608757185584188346544246269537991410451146127188487495190378214506520415287201127043793782215585020994348959995474811718856136808151411857460083225347479012898535376883100876037580262426482242023387739849275063346842313412740637060663360663289547039999637047595973781735668635790389581382631226277313707109381445375958991749235050783364457414550840638467578114488053893253798949934022628503019359190657052056545280901133308004272985823775755042364201848887545256839262765327375379438832072364514300052334181344959450473802606826632798319647698052701858924842886300060036823152719568121411048794824744188739104913942014825471040967337898928840528510361635313315565908444025417254762920295005599911485202167714950615456945416552856152536718175539635697638813104484754779397647280302625581611057497496636342848959573643982643632903792773524505460884553083773467964918026919343214693607301745823086797364316096069847118655688004705539729503704758763461079437004891122424389748133317546387419959538379212441345421219204474481265137891085023872229944848171586764467747914937051175393441528887380075780609914413996512571970460584732206737731093849794059007819397012239225354737763719363175902127811169097846778751161891123437157308199904217870856009514299340444313705481653812394352474373483624172355965347675276640631961962527132637252145504729100645047851423860389431056631405366185906507047363521494149070298874273630462614003485879790334713130510230320178182404852994394903287798676553597023829000610016176142833013922884187334581356107492692981134608678840122009591162778043099795994349824941904735307678093134881381464087245546419796019572109541198262332900705601339911634582807461265198743738428817923221194841907817955210845322691091071272789400287472401785003286012656771909259719710560200608640518045801016370754529166084258197220738871140929959593139990328646053935661773683324951065666057331083695341159365403175805136841154961145480644070929082419270110252814799139062774664459479428765820178537475436073926160546034426271203691261570959725334345153878414610437013791519628670653118023598678482410540298706346578555395875419396229672233255984863698188101226327371840438533143772800500780162648825819520943119825232763885004245971536290058035566909874850075461814254533958134570075483621548864164391432273479883478755661060250963837802770317871446427596348915065195062252743712389784326273476780768518037176598366301622744612374780353932183834379906473701095242234590957042377105716778831150626813936447034881990899110272535566392958554690956608483004884120187486803793857940091991639622455733632206801647284533)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [85080733895791564791943529023392477735,11419310128965793558600148561277894855741993578,281385470718022497175190863253275797301057514534761084,227305209928726561501770502,287377262724697669547802273506607444071723417919976226,3451078880951375979805526701590712541725203187313841361157653618914095,113091575193999715233801216473509289265842037501125673169737118245574502675322,144231055348126614810643696873431135100,75531384827794445112119983835847257873112316593721538027647890,421274278048363046101806306171310001114726340777772301580127859682,421274277386295040894209782468739273920418743978234447298331571175,421281308500386393799678689190398203438732163167469405118532842494,508971348446851136846722047]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 604234301985437243894486715437949978893875125584303459543701537187203250223075629719501611364099676976116697487918005892247582773728577952111595113444888384716601891792372848923055460247941185062060448887926861162976489422346647766143901993152654832058884788417220420988068456296976363024204574836780470460358402870791320896585580480467028536761133252685911390829985731344380240487753803376836584034848461839207490168275636116740268032717389799775544101492837290682017490034866366584789849642865486139535248001672312001048355412432941960580610298083755564525713459756572380225797674181771287713505137860309474015724150283665051933127714757921253081543023804579129088661742911607059913033193698573709239495777939282585147475432946849791654964196164913283367793666364642156313095895968285628641859618946569934342720982658824580874081805567157965669209006841436727438683584852807366096251896316687334647386383958214814950910892578134196904021807232186451336328618128508073689460491092126483188281822342437444407663227173853277910647948607774423766176200779459866827926686063077899164347138064591287569598771806608280700821925220405886846024428898046006800162419487799036870567909065461533985605487250925586023653734955978962104591978346493681441105691909164874881031863283458195235993612518026452352609792086841055635289696999988037587468111250216252882858856457051999774912120902939512550659844898826061329700473928030930449039879196024820251055968551220386991923499292210466045360216528462364647199605711082661154095331973328071100645278921154074219549460525824808286184025704861548777286053058099813714270446619589540989662953894863436825481074149470219900596138513355733737578570800926934363558541376308632602304022217840699933676192284704508261291461653429753200348085345074236574226417485244586381016027719028652317178785564724735762033591898384940816305694456182797655393568992762820980952955279274729056906246079268702087183757106580928014058842525916247520320478346293273128029388947725264593696493277749791963462661069162480076738093639503783149179483424072122805512362718459180979527178186802717609999347726557589258064759031277278518109624263753795691609896786314210657048896661048468436102933474016071336877262775353900561192319661545281888012671209308125122591692439061126031797884322042469561226800383576856198427591256899341763514902144793559550165655901774902921975010267594917092102504119245539365796250089020390091995650854404278150778903433015951674715404235585674072741195506147238198035979415172927782578371719202340548400562798381561391417483923083815356593025186942715517491037966434571060146705745903823185939723272564867124567672054345723593931111717767648586656676515176291510823061533977541053640325129902645238023855972381981004368827435867793770573417730005939890930620659325463297869559753084580)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [3065272467202495739213869650911101337505397304244582905210,207357881465516125918926017755237537691361820344372173666594747862,210649895578504205079754693549230679122261465252048301920610317816,302808194273868005398926213704187201839585172185739046498041230844,1393962748367885415861589790082391084037631]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 620567624907940038868255322551597060137949904516695630843953644015142961151290274679728346295485630556178568488723376644517192554477516008361664941518326845025363509155997448972875569252125447508575715832431025394013444686244778261912741277510695854869391351356981899495358920645146341498431766355223108685939492713228936606574696391353772503123173099012775028477104833027280430670496862116302511337503365745708744862172438929566527120774822738576246049206803196592196646753762234662736798959994932591204914055986863249758188786400644737270468681253486126720246896403838418453235324938542714324053719507519868866170659357492052095950831975106340081018471794367645948674436054945621345554541240640637800930324504819622497272906617466805333902044376190953967939796775645108847591621456873785346253974140998672197982457121583621406917741203706430382419228940709679609541622169870943132133977843812028345976422568142048053625534648282272274066942423759698128509178139868030140470407115616670631351138720010445260346309652615899711574920933837474538560690772797493413243863511760119254810370059341439444603715969108096720569227122187971374249200743201907122502645149862586163063716480678791911148880057038480268032398286988763552604559927897160452807831033199645237570343565321945377085411893373882613186636339553593441517060986102346344007141020709500344258674244909829176037253212951170343182296892307998380548502504827776087127535603447891661532695913725574308868203920980785700518264106311358507614658186352192466435169151635309849518990267342509542969750979584767432552212199094005955876939555379595009493297816626040834201198698805312909513088528885163543122933661589572940398453733502664141401711726052025659457484405513783822650461097349102395410401273503957041614321446679016398306688882117250729755745322177294061293654855273097732251839208020638109674115952092626915220312585583565948970251165851307997248717196438354065139579696866289796756754560484875397670164327790738358736713171050250089682705888360053577935132575051489859133867040855701884467592504809188341486225223595870065576558003462134443008894642787391116831358748126466549478627791419481470877640083809394520283433947262422827755307695942834555054457979628872034814539945813241785803816398142911279246541481794311827024572792726980404169644512713732349142051549453915992071295558324899090409898271669400503885313681962709683829776104504080159552881903152566098478668596858886365430951447388928549899059220904297978410800500399242016768655550535430060250475951515897832580264804042627523168453972074564807202075729622646681349062465913019293498473424232574246262399692133663582282638553765117506167934819323826914313800776111812190173121285415357423869721745003292176475188635283549518743159217159189771585752)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [281385470718022497175596610482970267919059877378553375,355454296598304290413419583200158181085327518794330064450903766563,3050435389646270299072333772330,14025615837347753837068899319390291767364573779798493963149074094547433005,107432869283407721739357644952106995297521920464360654116574823330128270269704516336252474,28272936899792465096494473698638448577263270307458510358791601102485354046,11415566046932319879763158703655332720773781055040270319196731988657934043842984494499927941084756,11419005194758802229513582847116056747951584853,3138832255356979888214557985625974135840790188134716569393,3451210541403471927111789243736900306087558162415530747281270099834687,20770930606056988493135633035196227,25714074058438567389174319954862692663000524858668277165094787,25714073986602838911085779719315175765329781876539880812738454,44193935049375396635808372609284438654635504862086732735215532,2965804783081085466656846796049094140485770774901612188389026662873030,2965949588085025738529524037326199774587358090966868863997007905322981,492803179464532718850905822915962884820436369198062374067646824218380206049859088951467431324703923533806,884171594178341704497903446629814380877488257899869367600518535423495993948617928073405429759]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 13859764834944291414857882641747064564786456175087259060987245979644758776666081672657174863756602014422337936269881785859435048437204262003578838535538352312809580980009550355674582932076839102959208401098162320274775319665594532942242018230865955119631939678568525097911799863022634333159184496465022852933838142841291881846233206685317794022114998192459528778514135404591623094451586928238779892659673873200652086424843192673349157794085848837872194437410166443398343432203589891751068129927218090343619940259222385752775230096305874574917336248508662103364074651977918924578100808416702373545567548856601191991871167447287468123729589040154781715844126754484078669539723698111241805373390562515237088498892943082019615790398991386138402807087858230616827550620853210095472010147812547467309360127187396257381122271915342726800406237172795378874235784877469888215774016874630754012278972327978047554124901126858314292113656336445585193293061738865908483949713627684700072695059430201221692888143919612376059696502618308408329058765166743964327450037036296002080298921149595398033117981358836846438641347109850667075377581309607744785448080202182062168233290946941386776631144054051394963876632939735295436255795712656678811738638996849097763366454473005511030744065707357749273226276843880896670013424584468298349861823776452346558120602266088601077916904190070719748643448452889519009446693901287180935937158409153230662419272739221248807181845594323276182675721554452001758921379040563009446560203275252091546736544073212012387318329416558678986119781306115402657328894924116947844251537136929220690703737661497252476353705969989307382899935097505677341478542361698051674640910018863167803288485171681391801636534672989278823591658444691451346062381472424594324707836488928195389697059292000089872841399628324157071539702347179863581540576264296970978228761757385136645863359954347343848951283662648209845863665120332827597036204408504033388446786668981258352694700699126616808401266355672834981722707888164001847594767638428894270702223164525863571713853573461896335886753250313814372160274885243632497561841958892616538528279829493794087221276041737624707888431853714165165446968703376470978071735081147234538270007312576607877588528187826479238808075328039646444603082711611842130338027249200751264736027355602341992394060781023779266708665739795671813779304335458321193146101528953953652348637767115559805577088653021044604852606033269680682694780270250913190417778988688392954428443750991333373404535772651464209520213409829838942474745982258539790164169534439685822522936840763772298766553036087173869727030361885129164430483089354869301622082826906100467967566368157307000429044333491778749021935103831259758525307147449395369971425706787619472227608067929843317195766184932763397303063233085727723792454699381)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [383158234028815723195198962703501620473942023380039710,374178767969054655665755523091292777601175973835995547,359212991202786209783349790404278039479899224595921398,1739120626903567140469857089192156301124017934773119092700955071904250,18600743490810614973603281713808656318908234239]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 512 s52 30720 (Replay.Compact.unpack 512 30720 2386638921202154691627418524341633039479090831615131782453961806663496497562847796547517687129600503448034425990105194294935588876163905842706251169670544129240937533689250170661457862781790548397079958963440104597406617885760158864805199189078969029404916450177346562710595860225890136575579928829346180545456975906299647946230007979206763188664188998266667859473113183527842176865119193877286887179987432854315325461705161617943289182670975210533575558815322344602287787089514078224636929464956194097049494654203147902345494598050970611923417209866473121755588406472485480994348972053375547923727751613720642129808899436422838319203516429502853760344968088660676980152658136880178499180500531540902428819856575068177389962515087077244440867830391903865735289341462748136188801175284332420977530370642028828671223687619007881622738356801577129213067081416492899345212387035663959138572837965965653600404476611883673479411112731445454951871400540007815380153630796925257766805189650502504936213094499236605767866992176684928123533378391629517337246949911260285162539480182746509443984885932883896310654626070057784184429225175004818251595236722430861561298280620367568199927744226217512404296868715965930899102662840828897807071851223921491972959132122928143370123865047456298131478422664903462156135088755097707604179159387569986321848587817049542546521750417566734967997452211390889162619561749672800881511416536026559834908069079484023031209498418402351827332208505881917644918079490703675081075815146136139236216118300021532773955458018989533592269219438483604867645446080975926596147367850984686295391740376544011068022687836455058742057978398036052969651306881991329916199780827495468278101640025104096550576351055413394411578928175895360897857706259279371722543853599623515100138057311217528602400355963496368909396453077221313661456689827803797838027533762798414785519766987864675481043087194855305713412559565909965497190947750203449598769635994962236301608679516877371315705813356248062712955155296682044989502965599050412392312215437232479663170787831431704772934330676714018055303080740567478920601068383463918069057933546125648569479202482763922245659576828360541863854554238353360309154599878670263647016890298453506571516023982444688227486775767279167766926900328742988347112985961205138588209039657973299906823217117979499442484758120766765792304230970954115565111466272069295135458711931194716181711297688433527981442383043125248382442790014179872970244157656547504924645374757261322303425370373610027696656151196299390899137129737474970320030821707699076841709713145129612302786856887877460454531905506500912663898944058325933739634377640627420381396545554566766336628628422411624640460377153632370369289008946543654578682123541653096900)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
def a53 : List Nat := [34348812343508605612255445615596902472299575409233]
def s54 := carry s53 a53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok53 : fits (run 82 s53 31232 (Replay.Compact.unpack 82 31232 13073285633537352845115377743918300887869254330720358604390676251854185748366811908888056840588229929403456002057265615952814938924392458658491458446807662326826429913501001100386118692607039615199430111285338808855062434747334279166136488634624478806954707691759732956429539699890343639112877281130475197434997107697072764321767997035836779605851429468601262623992069905621617089228875139570841823109822518658350208990710973)) a53 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step53 {f : Nat → Bool} (h : Good f s53) : Good f s54 := splice h ok53
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807645119722541145823395856 := by
  have h := step53 (step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))))))) 31313
  rw [show get s54 31313 = 19807645119722541145823395856 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have bit10 : assign z 32 = false := by
    have eq : assign z 32 = true ↔ Seen z 31 0 := cell (x:=31) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h10.mp (eq.mp u))
  have bit11 : assign z 29 = true := by
    have eq : assign z 29 = true ↔ Seen z 28 0 := cell (x:=28) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h11.mpr trivial)
  have choices : ∀ i : Nat, (19807645119722541145823395856 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=41 ∨ i=46 ∨ i=59 ∨ i=63 ∨ i=64 ∨ i=79 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807645119722541145823395856 : Nat) < 2^k := lt_of_lt_of_le (show (19807645119722541145823395856 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807645119722541145823395856 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=41 ∨ i.val=46 ∨ i.val=59 ∨ i.val=63 ∨ i.val=64 ∨ i.val=79 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
