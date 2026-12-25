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
def a0 : List Nat := [2555188035206958122131335024640,39464374273,234555518615963271040208898,310099059052547,327691245096964,362875617185797,433244361363462,327692318838791,362876690927624,433245435105289,362878838411274,433247582588939,433251877556236,332092513292301,340888606314510,393665164447759,464033908625424,340889143185425,393665701318674,464034445496339,464035519238164,46981746709,49129230358,62014132247,49129426968,62014328857,62014591002,278079800105610851337310235,107763146592284,90169885888541,230908448903198,107763145674783,406864673280032,371679226531873,512417789546530,406866820894755,389272486318116,512419937161253,406864672362534,512422084644903,512417788629032,389274098044969,420060960624682,389274097127467,525614076891180,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062571368502,420062570450999,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,282920816622902522117689406,204529834561599,239714206650432,169343313154113,459650896138306,486040249208899,521224621297732,459650894303301,486039175204934,521223547293767,521227842523208,486039173369929,521223545458762,178142092431435,244112790097996,459651433074765,490438295785550,525622667874383,459651431239760,490437758652497,525622130741330,455251237245011,525626425970772,490437756817493,525622128906326,490441517404247,486042933760088,552014168559705,486042931925082,512434434576475,525629111111772,512434433658973,525628574109790,525628573192287,244120305373280,525630184984673,521231599505506,525629647851619,525629646016612,516831405510757,31947657318,33021399143,31409672296,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,56645750914,302267762492004626020765827,274910391472260,266113224183941,266113223659654,266113222611079,274909317206152,274909316681865,274909315633290,257312835670155,257312834621580,257308539654285,556419732115598,547622564827279,547622564302992,547622563254417,556418657849490,556418657325203,556418656276628,538822176313493,538822175264918,538817880297623,279308438048920,266113760596121,279307900129434,560817778692251,547623101763740,547623101239453,547623100190878,560817241297055,560817240772768,560817239724193,543220759761058,543216463745187,279309511921828,274910928015525,560818852565158,556420268658855,556420268134568,556420267085993,560818315169962,560818314645675,560818313597100,552017925607597,3723878398533908750322635641007,295011697808224143180173496,398064284766398,398065358508228,19797929666750622442888318721102024,25962752079892577304330685226324170,305892473645230301950415053,468440545136851,30506893365331175986269552153202903,2416735833167861125340178551001,25962752079897299832967334202347738,454574999821002989960433884,468433028944098,3723878398533656513549465063652,130083280804198016664320581103066182614669075943668,3763492480381300689685440237813,16950504684325989337030410764894259761806741752,27585315141255268490995351576252665,36011917996005155180797,28883389355891336869634975299932414,345287726633220,111413072133,102286266630,36750057930947762262282,113023029515,102285611276,112484978957,696956778759917285346620280948422588240144,113558720785,99063206162,468434102685976,111950074137,102285480218,109798592795,295011403236843491831714076,111412810025,101212262716,3733781917667420008022474756413,236619865813851644096680911161841193283,32470161148251430588741,9501146572807858210608820046801158295894430105,17282603826867026243898903331508647,295005647095979992025797032,696981373615926283982748220930853237166506,9501211932942415326742920169915236479701914096,1938453072505124126963317885607733932200434,250568889313218673551303019961871634934,332941573056662628159590829856607962033510000015590373566569033473008145142271]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 71885951896420509374996058075244887572187538915958167060189939691902690015246007189698372370184006927355304433965121949069640873460102616127236643240359941004983021294959979644113675364699584234681684281127065090014878329421756343379283844118926279189809020693818263584798414153720644630500034994122628666748776569356727909151290010507053643494706187590075959715846691736033659690074109474104735504755778851835286370014390751277332058183292854919313787906024404573059254203586028797179164915024943494014636826733499013612611146303353207156392833087798879052959385870181469924080721263064981608731909104762073439908222518293137447943560213931526879825247239547732499483288353590804116266355236827539066858279467996952308518821187432999866614993594992497550263089666237416767589585668600794312512015794624720848426022432504476022806765261151137793128820098178214253610157239207862170358537466700191289586862634596231753437961735099728281423936100769899639889879547435901158386291072258306894754964059126825872680838565464298420818913184323324043056313943546999438121384652087685648959612838848688767600928795602096236137307856834688744177413522590941010554449769046119742444160467195469845579602834271187564275563849785243980375654959871418912092145997403446246337420644341907245376259246813799911004441848243705164777928700491865661514903508841455967563618633518718179663505561234367853429980314518589700318738676314735715804535000519262703501471593783433088810483628355172573898063940408878302184492482946597474407989363331451233178777847723161209538083766488120060495373001747632139718486534642970207020965257601922518978726841439135955463139101668916436960098305612556439526027054638126330691561358108306771179850026732673517549837097520373805498636336082666602820745265441406756136909177704141003653760774676512396921613451168433225823168555560520682402187268987552154573231735895106470842802635375549861975420146005465258688800974816878941765482732680224363074333397503847445937546075066808718089422512606727318443569826858421929403493173823822233806801213387784901432401742603082367860792242527797351761167319737342912945418991978368289784972974137536110951994830266936743483544119973594480978413217752703478414501749699504671574511331436745172232558192401271241156796005333471598735234408447842516350146740668200631779188309281952673613914063217934147602372348201460814244225499671941746388482547838684343906809103647772753564602499127079253349462136731124165792465375759389459718236119679135094361997779545867909527672946710008359390158330879826220696431723890930744641768834601797219261223975611938725709524463933752490211513225409257378640360321186646247157494782774983565330016576778621094001899158522269145479185507757224003741698070270720511270876968277141600231817304471484969269728970737027088246786687047124972421620123255421557015009235060336510198395310174740847076570386455613625519551724931971535460312377863663951146516021224631256834592084149328331232801525292882093711829509820711976963717106292994488460525935875115256101515311100914558532703960250223130524672510935826838000691135913182103377551296758155789866418245887210809638611799239887944630438656565651494396961693606569816897572773814264301230623456112176422840187812251304699457041410751501705509481111940347344916635642850120249366537185814802943569195463733737391592543493500105856352020293411471653265670216938866971302327374367432002423448203995623471810379445239037750050409892271015057634849355193442646990350684269255383759193144470064459407725615572572678976595081059273612183812392460633043019107432782081499146321857818157689304423792912629762)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [297431763849446150641554005,236971304111765484544889434,3723878398533872666546276143707,3723878398533872686337485443676,30506576413988409151515739703448159,2416739461273719718727813075553,3733781910583005487027845075567,33207976841616005436039,16771336546733791791863159814881778714424382096,137390788881926944998404127661442994149247440425622,2828570663971066519,112486027928,101211738777,3733781915305948501027127825050,28558900489821458297997672261128860,3763492480381300689685441286813,2069153403848387370242970064074012760347294,110875087519,94768960160,696976719776339251570046730901849629299363,27747505066844585657975377033466532,3477194569871594149,77833928154670248612746537212405040129338282119984,32470107067667943396146,3723878398533872701730917684019,30506011840789485334709264214954804,30506972598331164416485742591906617,3909597323735077690,249912470448704741061580556596462392129,3050483746679072898637832459074,17850630138011716246702509595726666,3909592900726428492,111412286285,3773395996563080669823899800398,696981372966780231897218115868670189933393,696982703574168056091517517974264265315156,162183665868291610893845926274540934004,2416716486811801264502432109435,4179440331810156906986159477629,637615174067818147227969140173877003282042797471798223,2179001770811017834515887461328,2228558062140731386156382589905,10036495151924844485931752929312022621781464039,309521907741522755330184168,3763492480381354750475570648041,13600312794523975644660281008381352673734680076618435950890555841462318891286049625079,79296054305402243865405499232008222313452430955519]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 32584757400567702014438973811554959434887453379085073190665220531010222602920719620133218404608086812505868769380931612825783805136127798315268611473331962791968354258343361749991458458748306405306160194457712898698229337480817330646618423479336171124418279278361762383359453323129119357540558622357717699781260998333587498436047178513009582214007258934962569197471183054741165889078427107916320933863888633226685275363997107189029429460756829889612123409737774269769006319315048146639336480492395508755131916246237357257221876736333304039860514406030702547913951391984781088274650758415140634626119492288996895714585818939589521248559975892554092269623417543088521691566585768336478534133465968010691667767483632203138079289783736031661740107261003928054503682186343770292613682208831562847412811983875161500706784887515927270080839965236457994644708368638399746371975540607405420690079682339631029849562803310681243950865885181442588518703206799306945317538336895917100449468532994711228165883170578421249738878052808670245967344514483781025726725667392954523111170739922877719371279286047576820171975910970724538520673295311395807514878396685455636747069593682422820924433241578723568761655823799684290736508831726365888110832307811093565266931730392951782206693681750627565515073985863638570887182681291275650235908305060269081570077249347033729191140259869045600781984171451688049365314130906980727498832028294983483086422033535806842074845137334871907897405824344415956034445930024949700163058917183476048992293533503449440761251364570017728146761439325418752364640718077952380975226459913872520075969373002543920976354840268972238365190614103542172397624713699754140914617748466011464678196316427965999650292007434258890780254923191703851420393135318822276847525466766613381476242624814135744895382679943886284030091181407601186000105852282607951667965276466047015413057781383619256394159443306150569806239879134860738565964448769555314712159754642235774014598092719691782295574669792442424311975391462181919128975098958500718559190976815659936729116965752812288695188312234980144832322015860441414197137427543737598368270349176630864133109859922846785671493356420707160581254319752921917874522394196109632967786525317505527784763311945508157772023233442354276311792378103578284929877804896098553824344908188711166420701714114509156022051742733433203811454221678294278693035859124983616221135761610880853424871900706384508700932313382062592323158527016380265509719053526372636146332836120311619663959298493447743808259112488756331761092968373014403263710804580279539209898463344029462710720783588080505767020868940085357708075434547382536184321649990331428019611055925336305561625766667119998376404752935338821193740734710901317125431605452601539269661884310509249679684321337506998011446995662972682911270043004343546581987776812595084429286060989484891338651190151285485084010)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [85080571636514735578580199012127511623,2972668251002508378,257530126738967899341624465,2468265072335000800,28558900489821458225924685060412670,301055737060873274921719040,3098725050708694273,114097165570,2179001770811017834512662402337,2416686261009979831326678324516,2179001770663443881926211048744,295012731510465797989471529,2179001770368223919152820294955,9501184684432953236851509859863044094067447202,3603145811899356579,4107722697297139108,236611995357473429665866564333782472101,295005647204097169408267686,2505882022072919871003725469109,33207976830610420045240,162183341597344095097311435444065572288,1137488195337463774521217262076307330117806591445898694,30506893365324092436534248543589837,19797810805163299936631322941625810,567352831907286,39195907546,29517817253581004346843,29517817271173190391260,324003336069786156507731421,324003336069812544786798046,30107896891158669956575,30108185121534821668320,30108185147923100734945,3711348765417248227,26861305980577678693860,31584104822205959607781,31584104822205691008486,27451601799733551109607,32173968282603196323304,32174472690159777060329,32174472690159508329962,33649960036470056162795,4143711926126646765,43978947525521274410479,4215751927441757681,4215778316257695219,402469848454644,411265941476853,398071264024054,411266478347767,402469310535160,411265403557369,27452034198080779261434,391704363136410020340700667,391706724319651455163307516,31289353326164871091709,33650536567599693698558,33650680691583862576639]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 483234745675276155712110526926316897327886572053319725635090300126948369222435998958971323448785701646528921860496806510817542016573395282992708370728742699195163648926257301315062722591363887915613752266114911101720863246427856339997859338713715549326648304719721049206058976807384162492222940542064996587248735499077703253741998291990755187019360490201607373901374003083336591989783802974357111843793648106793662308780231634942544884699612918048740603068620274692914761936723307563520544226506789460011014058512214823503182870840868396146244228313125495678661618518172243573685155600214630526507012329737262996275321298299608648283790283660006009745673408437855046687758209617104114493558028101547757398504763317856620121179331235875437873040430913937364081729980961042992590725510614101237277659659453772051293567720099382552636936658468062364784573877934246342032292287185443918329334379419173806657035333179893421277163881326524772583192791213832264552335309024658743101183704133957040193610060441916794227521964530558011435379710676061495494771803119937186452197371837177850460018137221744066677772535514448669985825818911623850702975357341328808593420079592687288045022552330651087880014964262801836619315092609361972985046842259315429858860424832391809083305307603951144480122758797337344651186240184339219829358847244879100077665446230979761636936465980565742251742588565760647084205260131661725245291684045429363546819805860372345371948322101625846990507129605098435749298396091357303314180327023511777156869991575429650506244153450197731645611439330316533345060206403447979743011963569410115780501699732133851059317158489645526838594601493340998792278162891693645451396596253186593103953999772881300217610265529459967182595444714136051662665606141489560161601944404637197330956898452352593243644680257329334339661449272695755731445436796720415814487765928749744820720291661934025191449294748961832266700562659312142869961543993437341665047333101790895443367988210912726390807385631766767123598336855996658736397222946891896587101758758359862877715144264745525113666283142248820659597122719625722035335957763506173479792354131223487542024966058046843141023198239387489988959486733940006778801999373390664547945096863943610777051141048686735544544598642856966128649959117117462314836933577334464284534499232813828745994097261143140516173955383147143920918954787578199933306796097131956932462279305534798136295326048219041496001304620227182584972131550986284693540504019623391645868112861091932400742928461953116861641553076974302309216208706290547546084739309906853976828058252364489307424823172975723757704270142675277745196404559847556828623757793544055956546539071268305078544019567625317602270934791584226720751158479818492278267635888950060397020192097739842347091961704624798012322915856488769578222498994650461187860098137237557986424281677009710469520799537475971630992177094988640644689812533355444444085538944077354413555555235260130899589998063312881513056117064696)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [3855534333513405953,4143764709665117699,4143782303461774853,4215848693592888839,191337842972168,472847183615497,481643276637706,468448598136331,481643813508620,472846644647437,481642737669646,32174977212080062010895,508035851195920,516831944218129,516832481089042,4215875087778289172,2047375332365407694500056957029581749098030,4486062474086585905,3763488852275532137509664200389,295012731618618168333965006,5983500205251256596994248138853654341039768965419983935191,899405343495898,27747505066844585657975389919942364,19797870205724148533510801257305825,101211412211,111411238644,3773395991840137655824617051894,5709469936918560072515004448829761915332368133,609134273763080,101557443197612856434628361,25962752021863400093065536457971529,4060585995976298829747195680586,37635699906033354151756,92082575182,5983500205251256596994249274807243848522802303859998824382,20203696715578226576073574854596544,20203696715578226576055978371225539,138856394134090651218749632961140965422449468807112,32027385062549857802186,2416692306082340262381890443211,2466271571725911845520245135308,414716165965255199416744448162992114476894051767453444147942234111]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 416442848574781984878798811510987245307239981358134045969486264496304301208445533666559186917334841969200116515392478678027859910484026123282017942174481583294491416229283407935409063632101358646967697743597435113171493648610787125456752362323173022462804852555310131495347180491448169387899144165711259725757472305758405090700635669955877038107703483305300999267231261030034086791024904761443337775157414337680161569287243427919039757901287960700168143971660841777485269402243017408896469000196713050848430591734284114949108888787262361753687702399221397988247749575421261057376965378888946643504120502379064357175581955344103739982572703419768711105310803026187474983423360115744176638621606597870573043073365900314454790109949722404626699964805673237872513789958528481864478673399304719071174954665890872689421719743827185564379062801394893259010291425515313092360410265783178426574394007319999158100047035883324064534258206540106844017616383293022140842611190861051626431831823327663337366731853769996131279392789580819768983102302528065555780059830624910207878520995688295075497490281832884693177812843887393850453739537643348400323409667638243131327934855231945993186688053092602366960049193922649560429293650701187283141961144373034578619138502747439169105786000195981452199698862676824680788627099676372019444947023007519963046222442006495280230859449721964830632820287356056715999511650016673008523428909972574888173547593058445922872655962788969295243872257291166434265067979257610827992841283922239220503603805196969745552831252936757341522111966564932334580764563407998012006116573486302064158900157806415637358362265151676934438914591872675137047383516082685946138329929986833697639362523072174402266652910142804710382465779203089548093144882642624284383193087070430774496428420810612558129491822208710030074278372867019298427918923890301161007682515028199470899312269449178588417994615544472833191096968306013776055817465440423302508554841989344474100767513425939261464556586712339408515622508003730582377039827122513393084006524152326169475744283415518073508080627155669305657018831069462842041875447984355804543007654555951317241041249563047617709894514989091573377801884703126500160336463048962618115397049925289111352797892415853357347007488551218365915020805520776413008081295098938388009555994899373175037108853618814892605107623283651067623849319299111218625371346071860686639016829777279505854814859690361864685100308741820792506641841484266665649066652797914749586391959049110400338704908888677090028045704578390499546479855790607811605318793815273605953029905541848979462319647806157850863766616857049621319109477605489569721993324738300894163013873890063347857595549945193682841357046290017594651597319004024398008117696394990137496226978419360686081001631287940125017573423741285299606211016765693072174245692753876595076095337864796803195807139755403356823221459488710678043148334490439445040954934968237092552003154577669928915002)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2466271564641497293737410828295,20771713129250330392972684065052683,4139811735620833014505708591116,4169522296563682141103287572493,2525698738683375951245570021392,2535609513438380746304740890642,301058541002038669656856596,3763492480381030438512956446747,459410703171527897864083485,3763492480381300654490598873118,393640733710440,26417989447521752488041,1181601951116881242089172329829217628231793,730407739898835033812774431012408977177679783183489184,2416744296976998177242364418209,30506893365320402961618717065877676,547623098325170,218002235469401622465695805461166823603,3981650504696469793,275160580959274943604685319674409392419,295005647258146966304594271,295005647150023187554441568,19797493833268793159431188872239458,251482546378110312668207460,2535609513437948295185249835365,272039746142385536235870568,113023687017,3496097431305398786334775843178,468448596138347,2416716486811801317281138252142,2416686261453242209024809802095,36749967902938632198512,278080538119499985328544113,2386998669362771676685198956914,70524635696044376831612986040410411586435039402373,2178983636923723615076922235345,19797741432158310921829472809032153,2416681425749873643331191478746,1388496958548881500465190639003944322734558,27831130780362333415254826189967615837428133664593002689671038862900566527]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 416442848599646137076710059319051554797817198543929681253391042228473025826849575764605506700478968815832035024075425467233361739847639559566869636083615803021904159707138341183783291607446254736024504310553726090825063884062743749980103169475866150927610863948033867432594852040322536165919654982871448377351208060874056578693738102404286027293113883834124898690190770494604024764052286262830113670475322857471844069759895105776643231936528855959982863459999513870877939717254497293559825005772833393818375691818222300678231793009893573490788833632387573141348061297140112931841166749598805482984102404453915037664200217641981581750231300860909718919228121847613245829947605164246831703885172253143899075164813775843001726334066686287604633724050031256724750761087281658708554879112486302162625999402791766247477783818733371953462988651971676897855012544226495749703611933661588141291198347264025363174349195864174733412579822126032385514853039583468442867230602005834188886343237961018156516239626142538255585016069967234240762952801574368444095171863466918816279690546278526808496942563137963165357413409675891448728707328048184284023886284706335249801208372561589915608683185966269612643676164467661014481067505174758057320243277165308840989601564391705563497940846634444985912293233203141367795077405885886570864789163018917932582916907422233007459774228244267627259867910209373625638836226743584488054131955214160326208852967397795823730019606826433611224976089346199988766179045560391226731705795541003336766766811033468406705355618913755669380651079759000618105035838186914953512955016338315354142117272256598459621231269298954113576009876914184817411030288334543273325107606002926073198699216297250447613185614028395731727562260425972560753231798679848755866213038219098733772251101591210075035045245202393049279711956581196506837039731949211235582532428760609299929754732357463344058793365330928451747390800645206320873386584934699728282188529081812503225318091469761114854133200495600881650122968734023277556260368408736282929528048822248121005291206345062121356266688022283075880439204901295921790768829362186200950045854484328997796457349252358913291952421938142690753200679199241718791511005500622615568197454945717952253496491799866714645131392316741522952893064219795838470388079459479887417451301477215118591806526137424016260610124514991770162725331535118531755002731543324826939253224446583768017505098891945130521286400301874210460552854760266542248751771537634942169441140363650707268127918046401907892619704694374399053705579361439986657885678357700790191741687521966328442674750128433361902107078157287994975706328169797769773151580356638608873924908912044323337601616566156908249755255226856847524504069660537256412757074742446823405429748022114681311323912794193393127044820581498371477547046381297572532430003203603804336255928862820550846976118777563822695718806362690792481635056504712323095333332316891805143359344503395662321364)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [2069121502376488532262019579972065099389489,1181601951116881242091386101238852461435449,101553901350693110162790978,13737890662200313272906749523541115590641064515,3723878398533872666537954482756,22717170371063667404800010553137795,309522645683396082896181892,4233764126655847183,637613710826493963261344858847288191923171246548851704,297428516934245611226209273,980098297141749340950156674240003758365695]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 2671699435739674567650388408542847515056223808151752048329947690513796339341153132547409873285246873068747086975480309352705342381089854730867943835000724798508100986003400443629488016629400138027444139345355972758367692479181441354257482344881991708152202317022068330456508587586379948529459925968025254062550893628938442646943871986839345361383921818180754845123871982595938673647268989276104749647880912052248767980116831444267020396968244054360156789627862658011655847755227810892757657054279475738927230188029300307263176333617899788483615277840722892627771191071882875121085140750360422964294243667317751627882594247061685802191968922077519748421402002290607357370510565598979647997836819131814052480784347084556212330015303101484186808189022728672883636518219853222255493306122364744451030702055861853759564913349268548816857502748282958198957859201552815826658574934862087150129725005005685726848763147111118019915065450894581676768215673852755255725700089864452153905824817496966610044232968803303916632962488002141379170505035861233186093347604408954961396441214599628230120732752428349617145993511564949908695873022044547787776031787410024670829907887707418656317359404586820215074311513631676892532014944955779738354234372204592268365982515562523529224736184352715670776301783781194772586704415283503302998206930402895869624993142281896885297761817110712329731638535197775309380400571630375755997854668146907459480859035151783799037237506798769484809605955487397209907156570485747614557750517963265823452963705039814725133219132960722675234944670195960574026014251088108296532724431209663631579501449440099689148330401241153520477699091421785370755290906712750787139577832445147291750888344836793268817333924205040273029995200479344808505675993832936379609595394492084698352966027854832502319451767972871821881662659652528553153229657033195408873828412263775151403191102671544820647841586678338781422313641917976393325835649546520464829303694128467437703867562094485838366064828070963814645343569422392540793376235176057006702352645674704566623147852331594539775549034060880136681756330536968835196319048659350497377099012762246629098214925627121627223457370201424552110237549488203056137521526279638532085940738747042159108641885203416146248542660049591483434198233146468047786405070185074496865206001482822411212659442800192772135326183311416335613011845289371331969452926109786991433480388915940017869961996276816084785496956732025187609936465857561855560004751740223453413433455026733193579307556713269044321751830876118177810244203549917702049886506030100869542727380712272123371374797507342721880682879708952711651828725504538141511224839648497364446881538805775202238479843470472387592374526490380584296660535550664175448837231549701570802678759523396728129214164)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [295010370129103360006691851,3733781915305984529824146791436,362053791946310293114184144400091140097265668692345490017578261540,20771713134087215127826616226356261,166173703189637101787670385428721015849,309521907705489559727774762,20690533973234595540424794495196215,2535609509748563508814213520442,114634300481,309522350427347328759077966,115168025820,101209382109,114632465674,309517775202462680950512907,2535609512109710710468713061789,37783526058004213341599,85080409416844732296273599627350252964,48414403605211237171562339982878280148807776445224945379843499,546563615396186804144881443349396186541739443776761750040773306273513477689459703060818165350241598447097,205911734304907028602305250106413372513995374688210233533652298710293158823917628671794687]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 120432152338889335788250443307988571161936884231540569409942128435027993151590288452882749603791033978203571341154977818894704861654018297965449381408991317635748908529338903294963616564660731100854964623875275950802554017986380625802296229456461208331126817731376763073477283649105385391110740951614475671285291430045729665739339547702868774412246152883890182685960611639169402424310820482424482942198742332850573752833236150415774914454510382863298794787207073656233700369611994834909261458796865308627100516404267776433113012562769860961862252933456272978726586695688215374985467917755936796619688341220177156294835663254479513926603597652324563553037078824271188915294971539118510944447626893072541110551046125541139877292030466481233758746037979889310625827481098529243542891304502728953587034461104762481009063759116663321093420790035550523773553021644082045423281655514545031610325414576244054431396907154989447980131244053944002966747855996619215605548351319231602276789905752997112925774980482685005755962913585199737673726033469508357200310075855883835799447801055570501183370103490584681345622218887163782594187151524642950762519855803915145795600836820152613245488237455424746078193967969828521394807102928048277652475463652006967947858724601895023836145004572546104034994041900170730231469240358717079723735517413392542927977320944667455780733085311653801427689170526257623880137114008784738822037327711948339581540596393484631970542882674401921803606374988279015621857162833555169816271778652100318988723952837534249153270179586509134368542221517712192862541683591984345754888455152398817552251106390810833402588159528399674547435792712590773559188645427454360671841674399398900974523488042498826199166835286008111135395258869104111883189773122202415687480883775334536857806559227220512572890202758817641112086975377479951748748649687707648876669930247743379528314085301652025526001598803020596102246546930508173906409390475171955306305040808964204231166422077231708806995675107750795246583434302445174735179188032164229147042465521997455164309195989540684612191450846155995753279714394032655386098392379191357936920659675491108056654721845979163294918059280856166612919826540491242760521380939691171578534913513867236328240751622840827262364443977286699833727032872747862973595578212612409161100191285565958988330005024673217901007808505421868337168039228269882468448963430061430921840153180617072423374388539475417273222565687612687312192210760350650717915302053256112517018992030513079126994507395589855125183193909494144543915781347396739952055635004630078609950072682479194303657360342893352169268692465463622944890328571430095694579776259342834634734273574529353078443209823840234311837818639557448683262084137430078864774165780467494384433939630645583954454499209014846248948708960277131969116)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [112486948390,3733781919438559667069225147944,212696033321576718561003085986099109423,2525698738978848183778019122738,5909940410886059517140355701879251712107153863364906720913,170161711675713076072135289223885758129,33588908374265346747397268000874165,152738340438469467284614626496440655161901146316477,20771415992205140432098727211343571,101211873139,3535711512562530955135843835764,2416692303573204730794384957302,396609387772700162060510021348424044600596656420828052284783075327]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 1102629443635185517588148206158205312411718081803119702868935842032111404475021950106963042167227529859011449108810540328121761410831546030430392551749018620607363421634072862839884862669366338409273531865464604783557038719946360609360636063445867590180035698382697098501839480739999439199971763807691384764344115834989945473844469018915154018702085669018549827600641204252023177196743434768326250941008640183911987004582003473361661909854774658261307460398745735505145895653548030578012820801695942974064400205467431000428245091387693363371515779521579807549687505813132662028284275778980621648613220841997715255740648894980512217076237406378787325781690024546328040957152154986594789491348264477992920247950756868088813934880159531451894099071696083294417756403328794389702903396661015601476200722274090821329047973632587626830299661951771217161535491806100005031640304913658677366174220201462204466101715537124007302640139661906422491418340432800414805643313774422050465130534276644761987882924642972445147766278037587907170767361347395352722810867532467837345719164064058539196035152270391130257990723512115942591468834616911042301690621811621716167619885317835934259135056607423057499697713556429651825223296156029982153623053502073163839671704406979547428150058916005858234404008388351744977057788157447573060961295532819087174857791310080457880656539702044868368549047833117518253309341104284317334698209333279179110806444186515021521425758344940647545577412192602592953774282365930071899791718994655321975229044534726006617980788988062589392698303771736368170469476063454499395507433954141887278605730594969622413536970426110051094187515002964070137616359093396045157054345738189232808485318040624046395250404262743688282438851558953353848268203228692112224827228974637078041631919675653804220652931539151885563322325253053863259116377813102584297942143099848696657285368707112876185764455887451534724451300716658336520224303167889864250923519467452861479003835807651988968738549072174458099807636596115118776673984766002445199701867488671400442050417880231565454327668751759286186074940290746244998065080630894262209128029868459153781896785326437279409561401673638676433554475882251681678795825976783189664937237334912970000275371640110857885473507878016871916772496773097113310906991087039331298733723657693485764128039837550199878011577695706305369281407846828684460438309665449624037270309930280228625424955484714482978199899908875334404005773408661221168782185617320920420471607599386432215781861765806676143731604236351315174618194151452883709142212386597046740507865956007655473757973553404052091910558571214842773284517143669828996720087428170930187722818982815290087302744729977027130291124379215709677145183209236664441227285572041178254436387962654293731714018733823890396)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [20771693319789193640304440762834957,2535592584787088904005767176227,261155133526665655663468580,2535592583753909079911220322412,237277583079404843588110059891242180722,113021460595,102284042356,696981373615926288814909220071280999538810,309522350427347328489660539,2047375331797450693488095628601432407679179,2416724951801295813707712209102,111949291727,721428272099555916540219327555109769605154580006576395,696978713942792046971073328147257774088460,275167477691614204853775309866681639188,168167139277537778100984269539244155270,44196019431904244194636986047646689862338390976831883418149326,50021341649464380949846027292070423636151274415443720399888884,2900663432448319993,167502200840368185860079440819627008509,4017600137148211711]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 251176168447193222301584523384254092509792872246541680793855013548722290101599937283918963786407631063593644151461949388204942730637549842842512152485636013783441200345477707542324360169794395666825225041670521696927386588298629523947642020712545413693151625998123042453391529000839408162363508650559236338558312788246427767439023645589397096755403879503223522213002608709369333633330714219081343779673425982253622810225573343663118230870851219737935618800404555511836876745898341493275600158180593432129034934128815104365900347344848537889659006858050475947790949460939159175036795030035139439023367383866470961179520310897486130523653612540763129921950621091136513912055593275944963700267948756710416273285115707957025344534832596880432649703624141451978779476622208068918477324463244246983334395612206958411911716249586759613751374725092735569046995291285284214354122653711170399607487993615849076101418413554208961211170661456133061669323983701080706688270048626969908638573384278342217043516669200804995080229346990455144398211655152363802069119837680366047939182445899523339133003789104658082852421068796765145853255264936884224465821506518919115105999394782351525213963848624766710136279653662888971417898245316583859103371502696814400960270852748842575245424239055193225782776405626679496433432045692522146413333605333060517530550662057089091539243884542045220785674471993861820964495401211195893019581814995162151190206439296743828889022485866071080777916616570302690415851393321222921594295940810259893000298599736511684961183440789487111377942111385173988133432069436404204756456446409295406223457451355040133327260009821454853083247834587023664930255924383362055755952644480967122774344498310149745121302716712102560225646672615586001781823897061596450529575170269945542432819073131550380559977112409708765291224647770099829117800087711398671403114938973046557944442993471394911922255061181213896987072742950743516376656198550796814422611103786055670738399701012641407969379838665954673361186250363503669928860957579957234795110099875028538357272460003471627249011945716987135801272114838564812087271555434887693149786517420213269692101849275692487221501007420445290028344625822109422170365903177947952372473445777852098335722553104596929275262618065351964047065608300007580308748006941753657767584582132289954106785490095445550665398322108142014253994101997744991605990013049334814922301336844544205063476284505236137404794186001326736018956581517808174982896381224573600548274483444574061060550113238340659870661459216980835482294135877458021457757521393668165212471412034747442926514305702190309884106924964056202386466436422125155891719477922241975808844802743982169970931635272326538389935594546450013411158516293096685174857543781552418177029286789359228561213766875820637895457103968836)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [3486301506421700763510507577986,77831965416825008263012040999392159615266634998507,3621230587740168940,17525992690126003298043480203371247,28558900489821458297982288225346288,302259202013680962824381169,308312096280054001072415480,2265066331201468635775925357416709564113659,2139403405146746744934171714301,27585552831790244359244673040818948,3621230590160052997,31732021037371931009798,2139420336602033732033748542216,36750112053307322606346,295011697808224134318662411,2179001774795568617424694125324,37767629745695074988313591307801536165154754592297874758968083,30506001942105612290022095569298196,28272909954656745228777516976565249631135214292566378933986892170433536796,113022509853,91545838366,309522645737434884141359903,3909566521305735968,3909566521306522401,94768898850,309522350517476503427228451,4558164037853520676,20528274693979708235415442967012135,115169993513,111948768042,101211349803,309521021829358088429118252,261157642067684695001965363,111946933044,279293744178296237845062454,2505885650621626557101383459640,111947719482,115708044091,116243079996,543216461882173,268413411711560621195207487,305890702523649436389352256,413470488450011326327759683,4169536812676609585301170168645,1007356113633579989809043786478882615468874,538817878434635,2139414284149948771611616125775,309522645665377284733543248,538809288500049,152736556182827011896477696010168569419336030364498,3367343204000553657863777166164,4053725690921362261,525612734587735,101210301272,4053699314453062489,2139419128709628192471013139292,3733769825604958437173826888541,2828601454055203679,26043881727981985266321210938631016,393664624468841,3367337155829644656380692013930,372358007887384040822154092,411048357058066173695501166,2047372673909416101696358834950747172676465,2525703573944166763373861184370,308313424607778891958723444,27585225974511820179247453560251253,2228549600396134266506838975356,115170386813,3981650504697389950,3723869932510838033847187841920,116241900417,4053699299419366274,3733781915305984538622387299205,646599390632283280168765286973482695975708757807047572,309521760131528172884665237,2466271568035752169513573983127,3367337155239348846021986362265,547622561391514,85078462236202976420017857306657694619,30505942512520507606339600282035100,4053730104537195427,388074043542374220093334436,2525703575124884535462131934117,36601799413621196596135,261159709220025824889742248,295009779743183624014013353,102285091754,3377255188124370147898277372843,116241769388,3377206820907361338047855207342,37340551996459176797104,308309292032646041167406002,393664624665523,20771713123204816301605542233121717,696978714916476474264982386933970236351417,4110115690790947402684741460923,327668424647613,111409931198,309522350427347328490185663,305885979526554850129716160,2535602258555117275268959970241,3763492480381246631094869959618,3763488851832684163550658044867,3723874771756413820453822178247,2535602259293131199588933608392,658851137543780115003681457103326474281942,3525793482629349026009961341911,116242686936,301054408678979835053253594,113020543963,2178993308330280545306609066975,20284875799048671740443613452084206,308313424553731295431009264,2505891698054791874441326797809,115168158706,3188933404172624883,2535602259293131225977212675060,2466273990020489103136084239349,3733733552221550857218802983926,696978715159736631650144885105955707692023,1529994602086124547191370002455920636535807]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 33129759808152756961635006351633484220127654891002614638768585435446271245347341401541153408041058804393050566909004016201280695044618558536965010601537863285565652088941368019167158251141849560471966668911506161165223473497322279302849703221725596966298572919887182947354000161672677374256468915529475571384021089085763156945277849643247632454163841163052677344287265908156767525655366800776569112104690010877959252975304108901533420871560984210702498157587846073609521691651391515721899183009916744052150569243597917332436082964165360608049728435272844285936172986896145072754595006420561852921885164132189941403052050274085380894240486101115181691487453784361734805646681373014831994806738549528941955992693141387332816319158827018246519927111951544902406882534792685362521852552061101730045471527818239205583229198362084018256650430232759740898349647969309874150951382715026065251183911898671180033815979717239820862551927354514542890938997853130808146310199395132389777518226313897508386404919764086478466803982151649365770378908314630335166616419813413722179685831061099476469283703867096819468070332147778429959026293030159925774743108693858482597376888146089457895684700036352413759578889279673646833572380616941710220891374418377003796838110293497775358555070969918006754219153781894551587813751312686154258505420279724062764239392229121764224603744761504106139751142718431064444005438813666309116795791311792248027554575559223552619783004596511767099193068874839654408820985210796242220230644453908192864340530315577109909804785929925161689630866485106385088010835075015725509907202251246100046287114273233620028525427759810577796967553789882979580149497578948668802937202198023611354531929859105529895769913060028649565521303201596124214339553430968419798003972302483877475242922142536468482065742416502278952498771043557246322427757190933507762220393437471431063567657698861482063614161023316845478849594011885138018676985560288704760513099085869953524271483913599581236715908751758653557657806723783985774850569133181071520552171659990664062325757817368360623899565763705508250091375902399555302668670337866841030379667048583497313389363804369062594778747819428160783771163342739254390560284881846692585393475683113391799173326617236563091829629594509758783255455258193351688719614078156621005264766560353679817013063417178126572464041490295226848954416059930314523434327050454850113446734398878380397648238535485878269347805883463135606138402307253196172400832249852543667715529623437542261847290691019929015058974599788522434300486681450924510906798687563435179998495153215070005740741908342224726642916643922803450810913776962345220096506529844954207386082914324860972195012627396215370355918807082215886494035449323323438728030914053230044658380073247653198783467891063075958102198870158671540555244875686259987776190841045654201404185222984784689291422889923994293707871464753586917948935133668043049679290394731259848959240743669728593519426574613565403384987204646837221292789413550294492251387209490822031958715881783678074047168317271419971430946862230786318436231036170816750829186658814191999840437241293226836439805881996317810972394584445251831737729103199604944)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [295010370147111160102134787,35569466286038946718726,2188929472002876404135522214920,114094941193,102283781130,3050430546416612128104173413388,25963187852927376764284967647618061,28558890615315806443604149726618638,4323598591941190671,15254194488525728526929091183092753,18256347678913287934654244387070996,1125508632103991030462686182256869025419969172814439449,37783417958417406108699,4159633288820155353187686032412,301056917436033109177443357,4125695326173930536,3367302095947641991225313731625,3723878398533872664338930377775,3723982367187467326339911820336,22717170371062338806881139238249521,3260977809439728690,658865094681134689894542967947734140199989,455778612383807453159629878,309521760131561166825890872,115708175417,2476164204180790063686679864378,2060181287704392399250813887549,558584391509054,229723652836803212342010944,3724005336778040008708385940545,2466248598445701970702373594178,1350402613336522243860871153350863326159940,76513322053,538817876075590,4305911890047116359,4630261234711536712,3405119383649789001,14686049306118177408229581032957003,3050435380791725033106872869964,85080409288097755299539031581388317774,696978713618332922894503631152354712757327,3387150241382492785279350121552,4486062470865822801,551988664083539,3387186512698874105117072893012,170161874024146978508079233787874288733,20771713123205406849617474164925536,3405132584231773281,34399838300349620723728113476445285,301054408372735060392060007,3367340786149004507199608333416,2047364698541441415170712255066095569478761,205376111140952779020607747143664018543,35274390528624593085552,85080409565408419409273415886410097777,3723878398533872664343494796402,3723869935315049426208776004729,2525669720331436369244125242490,28558900489821458297999871284520059,11062394778565036960462012813493161023825814660,298640689741153570307318917,272040188053505202720515210,261158970233148043407828107,168166652311554913960624999589125203088,464033369695377,10385792148216774912810595511837844,3405119387944756373,32470161110855148250262,3367343204000643734258934490264,301058541290275644221695130,33945288105427861021852,3525793482629348993020049106077,1938453072505084509250413354152988680791198,305894982708768070848750751,3060342538067312797524101571744,464033369760930,227301668694507496554767523,305890112173789270858409124,253902021276796855387792549,2228553227175755047148752348327,308309292032635029942903976,2505885651211994240328923129006,261159413819881673613485232,2047288275071379202564536148503400390862005,2828601454055204022,213350911158652800849216742856032134335,631625224633317973171051116414000811091137,4630248007016654018,29517763210385475904707,301049833021617679476106436,301050276302176912354682054,80427705743798627776626941007800313031,45677323447882897803023700617724596927443283354853,4630230441943573734,4119922483903759815498524796135,3763492480381300654496773186792,15745023091536398202709564798879574753651926255,2525669720921750189614031709424,1377625204962054981138424988636404317824247,3981527350535791866,146892432085930503468685570847589278981,199041508562257062501523934227715949417167869558231553539105213598787747652890,94768243995,541818489569212424795082836063683639720634992314557739,80757600544266084901756893431337685036722810922291,253897593932113977211168052,85080734143377154207030551772196119863,277818063068330149456789276096889234746,305894244658814945802495292,2535592586410618537690994746685,3733767402735228284338795324735,276875892503018377040209217,2069121502376488532259658396730630276261186,189425375231147869802389764286326646088,696978714916545807370400921198742957761867,3723878398533908695342758241612,308313424697861878548538701,2535607095586705494855033201999,4594091676042863952,309521317409670403855230289,2069142770024421090913625362110526580729170,275160580959274943605189786606227826004,1170677028085536417465327225295806397326688,3367456857047807555323187471719,85080734133502650473727616095751120234,27666474501114692461457323891500402,3369037809536083315,2179001774795568617424693634420,9817686608908242480069699531580793,20528274693987530789730627412206973,295011108088938316237153663,309518217924320462598317441,170161711527160271948743985524848076164,3909592909584803205,37340479921228655142280,4125765703511385481,3050430545678742395942117090700,18555608517424745722449924143454641839319852435,2047284952002013639084030076255025559807388,32470161148255189771678,3783433712218764044866279122335,37783490024808610932129,4053593749522490786,4053593714894316963,4486128434318419365,30830500685096632955806379701872039,295011108088938300935808429,1393966071924207005490235333394304406005168,16771407327461332594139393022149968706108171702,16771407327461332594139391546356399613815596477,4209126706414113260082641118655,1239254016560233637583203050168456558895339234185749984,33798488866542830003686,16771385549389606205713556529441638531110544873,500530266653338143456896491,137392037848919196018428872005521506458925913646574,33798524890939925079535,10884026937243248534613395312752691288968799730,10385831803406527768505412305593848,10884026937243248534600095947478644943449499130,75532071628276320749937342638562629957703326496950499209422335]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 66055614100882090967597015316217336722048272574489649714872408914262997199379613805532549678245253998188336096141728306970114122578742666496556369713533754800352464024180702209857192006947011094580744048267808437833537018410697666379977531326486459497251305097880423779052341558648506446470811855457346173450321242600933781589992055596615977493130129756596099779523768856195345893018803272453549677248155927604224816498715409239823979661981948116218825999063071525771832139113258097826654353158885159068018893603465409228354530212813411012417122296608441920028587448792624971571525559632113798299800671707041931710013550778420461016023415054840260838850033372625018387954239140851948282864792397159094753911301541469234685307022706508578405085006651174754204866906026554246394218562298010611465594009250494800707919215995038039007120858863706893352726845276849738809311657756413418654879715376762416642546002949753668389253463107174654333582255559807535996013066439380461253873045466158861172821802547153561097963821440746164502639039615486871708458802055037477116840165162250750967695929933269458333500995171467077912852381249094061537662248584823385879020425439327262920567612294214851367710114074516941950010770966450865686690502937492003398476640086082034460323051363231299570075575773203715770326268858267512480299870234869734714798056070688006820133654386866401769766214657730433239307347408896081159697607631347153347374118068394534536920978616084022101497501769985811138709073153329842364335320823201175496862585769366920734248798604203225954666258705418165250613848711800977810069086915392730933773561911333120802592993698739974385395948274881342446769051160997405154211241104066373581832169340159962405528478944048141085162615402537179622115532576070714309244492563098594072339825078062057076747871075447514744604653045991036519549731080261010883848104347946926634142210446985694761039707808933738875942279832375863366653374007932545815595124305657568664414503304821097091239380108674590679331524726973653583232891827795607120247335335028737457827974341180241753819414541756376460145753569612557765232631990671171598980819916601917038444595753301575926995666911651422256451577307548003555807530677175093749493290139503185838344902764365417657898991473463687392783576911570189531588561386922875609201335421898290344225959915693233006304714210365857707538228449259440478785328812442220154050965676640128421609777251841040710616190373447003396513485853358877429521576349992755277363795226405016477846637890469751299042119619574983664668143406962885867575109407677576817451948467647007275003527191873751262979418553574393049608009856188027629059866719496094575539601223108406944382519724856767518104987188193694999279567625848861327320157241462842001029071655683888428192344862471314415516374900496438625018107527982758368524132879446249155049236908752446468722610580525556548222972616226551749353842620679027365104971996066163287860939464732865189412757396508909780035160809203983661106494325921202953413116218680791290225347835433780821319640982985178792193095270149888518853915137287103739752546527955135468515962551390321552824442142792390762830030883092725495647172803981426310131579322010659858676642863197073957328783401784020101698904043640848872673033590885063863023808011858116475339256171339552018730045689563962747080165758895079334219511122430002401)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [1531964954885699985209929252203808739072014000372534734549098187062158446172224151837066012223,10884026937243248534613395312752691284942169665,19960208737324494452344765805176388,9318321265368873911149021615724841558600435135439221630542,2387020436816935488611519833680,1778770054990900507871019696688504054746972585371233238464830813441752268399584862,1778770054990900573696223719976890860684816066988521840605983854569269962951763577,257530865419563517665388166,291385068013400438760285834,1026787493574709557215508456266298907619152233212792799624361923247109004480648587582913783441,994186959810122193370610288397417699418481028777522879578048659570056382444612122376390878904,199393368086580535796344335724540634811,2047223800130499298846135365848633000634045,2535609509748473419240485955263,3367337155829698741366789121728,2535609509748473419229479872194,37635573774458804381380,1393966072005891313583303992896390014183113,37635663831053085714122,20771713134087215055784415351219917,27747505066844585657975377033471694,302259497341747723753039567,37340551996411657496299,301058541002001273374517001,3179184777706134175467579647754,35274444571820121532171,58490900147502390790198005455852807950,3723869934872273547238477408027,3367308141019678125708655863588,114096776997,2436534410725430145578361464614,28558890615315806443604134425569064,168166571379957879760149862661282047786,472846642587435,225993748123297664182642430146966595374,4269801720039974704,4558164054496519985,23041728506159402222755218484406066,4486062439458416435,15165900697084577683212991300057834766845224760,4209277832177764939280869238586,22717170354137377278219939782108989,22717893329258782513452153697871681,696978715322035523773821349377396588554053,115706865478,3152895787706754889,112546777481662147083346864021991273999884108834637,84415795329816962539971963397509621585,302259497341747719458072402,512428528084823,17526121502389274152722544131090264,163513948826715592325604758328233830237,2535609513438380744113234323297,35274372424054317786978,35274372443847674570595,18466410986466946747482953167751821452758361963,28558900489821458297999880411326316,5397422866262004092265109251983708565042505581,696973397598874832533676277728827463968623,696973397598874853085415211177519138514801,85080409446566175637804836508893456242,4594223630059448180,93547390327539894691097195175040338261667124062069,27747218134252147844983,3387150244924393752633693906809,308311653612226236653709178,19797890041791246993900453969012605,2047288275395967057894539212131096501954442,3723995678507222218809292892048,3723877190198438995841274095505,261155133526670056931207060,3733781919438559667073520117655,673537788052867419111101825207871488650571630619273119,85080409416835059856608916077070034848,4107742508908586915,2535609513438380717723344644004,249914742197525363140272459833973417907,29856974738307892383735692444313524,296222099457449857416767417,18256278286563715567167150199842748,162847711562510269136046826814946322386,41965691592689404417350930120604107114306208018088597496360759238885025782,1125519228213890919535491662797967988045112220917180408,1101574717476888138963428237897355072124909158862596095]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 256592848026373338854740264433628846192526711159283350566830487755558926384478482824972280400845759745007050910927140660899349183561826851710127513508675290142949393258832688845169716025802354025541475285005677173989908165163347987058855138712639780076084552797250877820583537596421852504107265371192070075905755876451035350049548320939352657613508036115524841398200114224045691850688858516783598507293341986667310961818122222754779310037299505103314469865329196222976828756353539276232029290130612968932676443133533833956024538764644315854547461998598806818640465029147899042474305975524266182786043732683295787054102613045441367265831598034079822731504335228457889645992277945699695081882217012705179901514060210121222770960185388296340674218216353769340877026535985403030581684682418727796653148500261993335146389697226283190373681237806207718499924761757071959713388794256574674022012595210531649814223404043176533561048061338873282770277736369521375000051655344650720833160020894125788015076461646293413101820266920295646796944121146200946880932118072886709844541165578277574228153765984541008655272248559190265120643609295123283934500507652484346838232795970065162895257671241821296177777875508857126620833606235089147200465036915496427250843759817465782740115858417300708650544749112300413558952583291448121647407608473607459012840441386946552212469620968824420891239318621184352492505303017180906905750750108969632209363669404159013183596339394914298315114390531087689285512798679911366943379563617773742162984352313743636171793423000585966770057702056999955392342611257939161877234241215083951641058340726999500633982914207425928183586572841151841651325895585777583270455213919033265484811094777185297300856114707881086267489682625691193184393129882590502363927724104894060096287491771496553934833810838673888662109100899889494332374301251493837711292380433173413875038899642572430460101121690149713731285703383925819353192304415862903422876125944782494356681082123503947913898538191194153299808413766759094267377892800256254465738631528327163550259336901874102709132434241014410719989847504182436606059499336831654607861677530234621763212427663793818935592242280109812935712241614426298366324352908577346857134205788267911416222726982942393344529534758424784453646991326072062931335286600795461656726488258800511490098400888053887464568420561513264276021694825494813113991278181451500887229532611955376742591772367618762666457867941906365139427219423681509840164179946477321632514323067279669855894962917461154512197813384199138239195369041085692533238613958604971213200632451095271920784383447712030170157332298313017558330541608026849043640208143370427963581696900219845307483905566387700209737529757993107090754572259604100221921386468479711058228047031552308779313600547829790300488683385298895363006271098519664520289327044670083724772800438565612226268474731643999630254671536102979092682922080809994505117402615471893578485721041274903228648112763978313043611551066952296779748559688588453027507048455813756292320366468777511000032)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [3773392363734387113647961418035,696981374102783347463882910898697907349814,18256347675286510475810356862953941,658863766020897815031130392129531162438114,658863765777508899787310347042164147005923,6008056057982337192183831448254419871274107926192293292523,4575800174832495088,309522645683396082896185841,51428270731499702605458005557629770081770471454655000780712447]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 1871925394408641635308843821532002612832534386036811395391824870324520450437437202480786288583196973796021884737401632421867762852290635829537319782304509847328076172241179463165633883595378599854631438736933429927158294199628629649826100793841652160502142866892214648727809456938720254229370753224435567145132653248055982987793943384677617838300519060847225460529209015703922948757952894417186572035938050949860565001470441337330057939651397904638712707565727834290608256773306212848440491794309117939473821554836298410255330729370184288519045891855115181600633171261149488602578801869999732436597442811611967001449669886949512917883445598271908706134320700437651026711480129915802627589371144707014978314110755462874557908752528063847024726065148823114419941255113183675017313185967421019836389218939615169189628573309658431195844892317959562590898951593337163169004619960324979778295871549949024919530339609878954116716758392277389165150611683765195847659963294223496447251960494354460948684964398478729594233347308152533521394030382101831097870706032763101486641418282984240054624893555043789535481493961686880230429226705572643563426417304889895738333654385961655508046842838535129844711204553539642696708840351917190534470212150777689845132485398582914835695317526181419163877317751779100218940354288053691157449165518701610026445574326843407746489862026195922371819065568307869766916071424029586087926330062944344334969764161591277690596960444091704200254589737498917743450622384029602906933350550043088848768791447736863322551603245212771755361449171553399231104954437033398990058481004974032488725746115443091004113153906442178544008516974243073940969975124012398250640813863112273008749923134010168697149703733979280640304079376200096656750601852114537776100472519196651017686857955106463414367558006973642246127461542010257097018785197421566682890097208355562938408659258615590870506419870513376531463633181295985510447075047536887101422259862891692254493425542706653575406876972406266159639891146605242473280767074970959567218005469518961260325604995409145125918947825989460177088327499700458975482886544484978890322116331777493526804749945827396487441388909071545245587883862221226433003929079660177823067362220894879743104498119845490465889198424472961506912220650358160229029514750125779937413839510435513805707949770060316976176881530932900578531664826648506022445626446900635076308749285942335454560635087294960096790564844581714002203560754978513009017149987559027930511398482178440829520172845082064996773728830560747530759362456918034293359542962959047703853980690765322428366336582567989762596636734649738073743464588569378164473830267314901219778127678179669221083933120412471641822613490169439526464096740216146456)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3050428136091370625695794997828,658573108305156260400954346303379627886815133409389138,10385792148212051807656014795909716,85080409446555289696609179166680164949,2525689064472805861821340199511,237277583079410889398664550437978122873,696981374021653717518251031100181190552190,2535609509748563508813944892031,17363010417613904281686655529265792,1388501613280131897311634493564652417067649,85080734133502651802055275002784918147,733405280514883003290704292671857320890667657569905500,548798985469971783989494393669426457935003712931859054869912865686925051314376454446153518913306723756919,120903798879048162997316475,151279871043618473493724145106590477321612292139906,85080409327713050205361769213288131461,279557502960389980726667779759994544870254333292362655169979079601506624875458,230707494080038657235666286645962875242175520948337241163015465029537760422889,2535609513880561791650951244781,11419370061872261640899817294064238734451944441,2535609513438380735317409573885,281139916073602139519560944462489857023]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 29792336449097115516489260190208052471285623404896592410589745357707229439644581118741702154753985969168374620468382458595173860559845347803297285275284811981533114642459200090922403960748958301065851169999275715659323190171016509142155526955886315308944087317730037119723455885530595442803211329925758702439275531622050560413978068714187476236663649468107816424059195302763932068186835242606563115605657480774811266347549688849799094707590398588257932980608340431934492683504651761114994760942500865565993677756516416385706532317718894477885111334002294329614948034783846614900254354540083422327315482370531946628173380799884244339020025788933664293072911497299939293067839941782180575332107688621199972050213754830471736915572425020851532518771959748800490530844876175466960522658385298324845114662336275713638725919475707356066280048082461575589353201482756479377170922161436066150552907288758914737495152901506877403929320595969884714402872423306652641267422808349223328974277420410463856818758475901347328540880915674325114975548534926445288038440191086216002434227674582177206489445000015862034960458233641999958022403631847921631421249702168087016951628693372788457910760031605236464321405743719670154224988312817884690177723539307556521869503524485864569485854918812691872486764678182293824420082862529157871829239137238219682996501442873276022376392982674751182711112901463582680122495383673835991211407530681364905604746648549876967413428415823289872813733259532605735167966587921313017048290176567763025452323697890708720030493592887445698609887623596651705547454458955624062238495897596336704308040504697793568989869503880473804890522028750686505454956163482563681215725690553718458701397055590575587208676883899686405157691751483231460963763753681549346374112942589299509959028031614649144674400362142918710189378776497323774127847528946027356313448208351445979462309504698167627854919840649165376317683175890396526331767396167142088380655626964583524631566353781578163938033478252648428977738021378289254850919336175569075802982381731593647381967096101944808070040770633589489149309258770787337486188159750506259850613101798884595821866231220439672132383832054292553250254714468151800387360532608472379653007357536734172630877469310376720938263829474265330450916376657502406474255689158216313649245970377463414827781891919630231728432533291674791536136502321567897970226594258931164267096440925271689152951480728275769867916719292610268755585470453375403799707570246751783791292118410286645889110992400849228128469111435911928411376106959454616174831029964685424844099800123601383768746655721581540129108089922600876032094267255295675132338729116710956766303388167580446672479857218152430703512043431151195023912310447699921475763600403228655075689831314270171392355353180)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [169497097707537227839052557058704059548,4053699314449919133,3837508939080609063,265995560126508718927523113,1388520224176756049160805226894969822752111,1225144804480041928744989503765014066933115,9817547926978122354813326592879996,295012731618618159744036221,1889955792828838945189459949290386016929546875580204147634616107188334580174302622,28272990846017086828630789900704559861519379225206658230172796921678802400,231612341010530831659285132171288978487349963615432208886883415233857052618217,3437809561932704074917656296335141891531685185560592342776069327826431]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 2985586563991209409785433353019159135732315832494400368649556345253474486337089373451128949774452250900172731612903999259057937343358821513833244152662526716722611228814383850118724776416991743275734533431683577589924919576548472697654052971622892567175918057741457692242166094329825672274204210344301748675442748692383031109113260446512357795631190780999127117631604726503258205455091903837476827646931227739304300813948910336179205467908186308824370959642996571393415565161019013937538471228816142291271108866943815097498505682528205121984611892086787449248600642174096085474231841966901489412614714871542127705966485387147164135748575684952535426234410453073122961304787061192802713156055856524191475362350698476852616518528942828789774769522035669081562650279019742697378627518376063266972117462068725331280692986204614567056800386068946276166063708057834621566186228069574471857892897858244784537473024416608512652497671998398835448488852928093335133151057396310411625674857799788139260015876543199833328543266024184753620581407302313265935792634267511933400584999801813025848774604094884813160184910908018334512633508026081595940934988478440988999856201395905284569329362173632523986779147349320855676463435975362249638742878911205524507665695200861302596091323538482184899003498662904473537939194313600218377426048602732053052663098394725134086796849939677231758342046685672369589885281406097645621571150785341383865336767706045649812727848345200491289457205205926939587123878599972066046799283775889928661285904955739433182869986185661497500395505869445174105634373805013988204242422854938643450489889537909939907863315722755826069435713645559661126914085772737763685109469985184547497882684122213008311340972769347146317737480095030938235458534995482758805552644574974329647367705219423619707099650260821851366915344078874438845581363455811923765308352256992887258867821322275955009740421009333197796733249720827469732807832730741840456447420115963491546817403386606984004538432799229059140219589100947865792351144587420064702016785235020110060115641880021763951643471208627307463687079375322078135073809063830010673167527530917741893594827766927552062860996570396445930545866797383791982955057933047490276404338733178996135907617984572151430072526145188358332419691842694752119943664332813526371973930436153419822497069778515643242554660614146519920922684296223045535846596368244753278997952739412607455736417844960988211200146390602400167737862133999315044147120476139395715502323120338858094424794116507120888938208324514111784178996288574262154147416934669758724190188513097103380761916109525338625080596113749697544799633033986002277436226640335659764121639357709163643461848542932299888676187588771866106937261339677054537097413894563380780869473614857263031488091166631008416)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [309513495017317664118582827,3377255186353266526451082473093,278086736225526344729144966,2535609513881156660471224086154,560817236553363,631625224633337783838457141342288332074645,2416730996873926539914798477011,3603145814046977748,3723878398533872664346716024533,309520579431803472500272855,37635916076618324094684,37635916048028336598751,3260969004756774628,37635663806857926160108,37635807867068273143533,6253339157256301259089949607977081764375976219134486785858,295005055845188785661620042,2228553225847157128276899802955,295005647204103766478237517,261158970827684766871891792,2228553225847193157073919127378,5517630535910651772382718169798828264805483869811661254531,1043089252123059276489750567275256347770397657492256052581821476986489071823347008214344544233,261154690570570116933529579,2265089596099513120972955662457034670649330,252570844993723508733944868938359681013,11374605215990840502853081248421217295131258875,3405119383647629308,618778413293090600378242286046761080794107387871906037841571557375]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 825176228294636448036955278192125172742511695357874052205179334838898457070973973587726762786569555322885827926406858179480876502750681476930643161414163657617773316819832869698481054092740210554311952049921641340728735243657337203776125020243988974473998716673146259344627989991655176638515096517527718728438198783168013538097274582405402406926382913644013838785390792808830278827144983839379484237967314389936351891164837171144122896230531980622935161948029538534283647157530597694585305240070539474575146368641713056277957954141121222558880224896565437050995993859843641283039452752767994433769016755507061852985337522681146498306320737462524914842554608684441235150287993851933043268994785826137815028679460273461411600886863093103153964579156269178606686872039231335105734251393635779892903218543263548702414652046691885958451045104066277335752328151082648901839582776046784439030784584244203137090781275057268316896110657987612382110732996777366788332032896325480072127754875484464806253517341457880319307753518706528844856847596582762608074871607876116180693199275521007110071086155534806894257035277074962792565106656475605768987110591728435325815628626278919012294759444963981615296438447508946311835451309613710536593388584200452074186349835475782728054989269765192535387330144067484980339567023266238430122166476556087654146206625234299982370155235065581692113557331097052990115661586032807912124105562225647664510768549046454711101612830878080884150675931391286741274758843716111480239666738373419195119290141772620847384109496875217762205046282455861456974394827010616398237797059134225135254988663228052921511453056715273934259398469774291480815933347008763480448621311270694809414266888684574177180502318557344116462955799995686902713563583254111701372776821126566028528009773536737125465803511043626221171331051238243361726263848396314485677581000306701952191465360628978105612239064511212897628132077530512535945729179451039820218465519291581517815163449684751976416738223648839196225847301443332606603836001390182679478524600061113107548172517103496356736576278168298915140926291181505598713530569368453253570242310422931220812554971281939830663569707699013523193138127420464176929412604529475690118394433704334705285729048103348634124269883862718856259731201254925377377169128217514859893445820436765023898515578789873321731272153161602853471202367799738074305579535110812040778746622580389091120638138207188698780610785806244662040296650874963386291468137598516777683695768312714739467406901780617543944394274184435769908926085225290297830231100875624407002955735750511622548341876678425400692795789137945323883443024086093808035918536295581498952509251088785568213912888710931698571194218162387729252933440827218136544865570055128840874033726776261933405245601737817281348430024906695891816832100356923896672191500732066190854141)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [5069032781183353484035836360945258661306461251789031625713718275223562,2535592584787088904004961873931,93180765929396965399372434329674339281044310208526,20771713103860527412232160318304274,10142403239017879329867730445283349,16771837385879624552580341709830894660703006746,1529994602086104729265390968916284338384928,85080409327709419738482046385229803553,49017127980445708872144510029635334640855125757423692833501220,16816155845763527565027315323481456398024192105,127330230972053134558307208268716944335358732006928033008774393508371599933449335849758845,275160580959274943604685319674408874209,187009080131148044824801669531959848120080491481730894808434720326139785828080917141401838,1889930461542349734803867187835909017280438704123392456372615966719056906920538357,1388501613280131897320932769589265196331268,231612340889211071657205602199365875886471247114860041046102305477098723226012,93547479394328644865481164203965297350895958143393,93547479394352573565949930472755317290392559989156,146889511369394916912506330647872024997,308313129117545159704916390,20771713103860527412232169717477802,20771713129248412454085742837117356,4697656368269838631477079993756551008425881388887240375141504208332146925968693930580571474195361924189925887]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 15742525748818474494856646318132048001343776491141142556532447317123413126989157036655487966296584608830418265983578809868538257512168466467033016221173689872595177928386506964624973755382069360763129084375881623918614996321724202972947492523342424506736513237887928849953338411152065488272602049842589915854299879999162631830616153138841131827372955801762295086889180369688343694245970606987674737369327432400713287802920825991515476542228609550916055643105025884519729679697080265779645155029786904384203192055641922452350572938311734825270076241721408793433788272355037212120739577277069006034980243640103883530261384872941138707844873462192441897627976434327858795807890949763424557844567362104523842953439491288152021201017415893894498650711581084077136609487039583065240368285716090765427447914354642195798696041603441423228880568149488187972360740152338152556851915061708731734004300065443991006033582402181546649587160285679621201566837046681913250412009251529273491850399468506276184689477161880321650324828067062940263286588740076853868381430844385763259348419702439120064014808232720079704805312156268263071375386384364047815095287579910375021585126943873480503458934143293203270402322628232179771450131970801285483736610871029577746562076739171124895643265946382367805206851768945152566625688817008694463464671711704490160050779145203190009988407256361578659173602686409078764274858910209615017013986937854727960755005640852624915991214980385672959735960276004755006070922168982184013686833373652473357042231501599563312100020901820885726703650474899630333414446190029591475150899041543851822129631801244941345963561722325401530837401046421375480490328610211691534792257412710394465987063913082509644759442218096450641105197365585596047226332183527425696568463920903167258445283594050503101565426637347414635637259177302368719356010684574985923914467455334053210555699589078968928929309507723450058783891649220958744833185054235003356020141507778285718214947674361343185183528873257001738581438701357164407731113258295356719733999055798185502684265646426172035744213151526670115414472371393753322938271302631962692840950303588506645729734731070608041447660807363220799122836736823363393593066177843784848559889395105352181002274416121375603945429989100888855756793043282013815426728927614563937987200455878995643291490252054998642089020859525453620704223944990054793209250890559722740878564495006176143813225427036551176814617011963919620672581262675099755826218698017092325619116696643149295855691178012543772879272524297939915676430766008187690758194526880978666707502650459331673766559913895957077648778490107490740958375113438289436391184988167310895302568981129902832762546913339040362914623371309064862797253393231887596901287777789695156857976585791340318748015704075142141)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [3437807912410752618148126153501708484088007260395145030919095691915854,15482480807717672524053730647633880435937674267929865802073001863201635086054832878174,2525686645587860659281306333793,127330230831241812081891594595667897760214589324493897332003365002536610783376373882958451,3693384937730355828,1393966071437825365387176421834016080835355,308311358410295443220345629,27585225991437814761618774327341855,170161873994446093104884662605880505124,27666078287756978340774833254183824,11374605215989866659952535873511536107002147733,1897368296564417107248172090115443860574105879570148762384528070927480839672574953,35569538438201992590314,37635880019229707383788,170161873835960750757325718839895241714,2810521070353429491,560818309379060,5709671415985387214280922161650049456648631285,3333000207026238455,225983769781921257688512752530190414844,11062438276215804420749539897528438926220342271]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1764886800652698309583500780761514909814080192030320836879964164901409469702817238596007737442583561876329440388641579474361925317260903753397975270403843263651241431897212477747598490589622455303000357498268899290544643820069211183340513969795080876016725271406319102023179190813975461198339524576873651761041656909574321793943598423395808610944793262538661447443337790274250367508364803241774162066747095380568056799177728452140140532192119563115397632965624002808473444473275542359589163828240823038313501682121908292394423306843557836855816488219209221434168047894343695474969624004999538376831671605279223679537317605002315066879391846272870669958602629427742960191587150395523324090123121745631193826178522821122234340927555947056047197213380263820520072982340906581450230849739067072943886444092267488919390856749044733011749167904535950184239116273111672211841643049687854848060716404504679890312864323749442451664298882455228382659034049213531426865429509477763257168779114962134054196736570448730115704912472643529540638586858076716809652024762103800526183112197868499780763623763240139459159566073225107047596599957208906288640576154512264151358891675955004043002221467578725370803593062335361862497425882491621410773739078828822578968509467078457904101287008977858573790186619360160815521947715290892157825683315796538033886075776459431594956409218735011934251176762642588508268299048577076246511766462542294150488958524331652975710156184617382490483570032086599295621636723454645084991526423282136397278378501631661917408057046886404594193391558139359568702970458480292806464667351749748080971568944613677794249206976067618277759428912679532426936818947336719053737378258206201571391276434761793508028062577419650073091160929421413928781417593956486442014099583502882042965811566754605619129898361973288566486586357547077850010799672251181145012510170520285126782702041135087529373015399297384371102191681180531022113759560201307388744264840805526439475353417635204835208016298530620481062081270247367871147865022702433914058338756730745477497517183627615717812216661350862158884062329573826723271303597481689364901461146234839841874238738688620528668908259179173012028516265998333641093777093040007588100625866047585773053776937431665295731695634263568931658741899341392866243530542550016656600725610280568498983728290468281562245460128159293205033310466286096503316231887760370172130024172816678152133977531977093299105824375444490382425977174635481255148101482781295966102263713314014418940926052638920427223105840744193660943581236771732356200292522118774222033382800977112898839713958312920483906457864561479777894275412470934929620491602084586266463075576680726107983944682682705878731806583344829702374275375304551334894956890259913717584314366296969363483813923346581704)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [1043089250969562568263935066465198978278782577904885513390965482719364325194668391029578806305,295011697790203145453450277,3437763483385896692163495819064284276774528365335546228319865199342646,20771713126829232270789476226217019,20771713134085296324112199046673607,1897368296564417099017636294676428043032618787860256557591119612146238786363340008,4594197233455871216,20771713134087657903736380098131225,1897368296564417108893676647436649902729075062127499267367263936561060703021184344,28162158455896463214074152821099125679259006949408088221795914309471188326,309522645683371894986716520,231612340970130407182531327413037069749694591645302481513282801404456183936384,347240370191310103189750564331380771676998660984026510,162181069709958823165982806009686144406,19797810766472360037661335135008159,1524614555018073516660421154983380152694179,1388501613280102143231133458088045967095204,696981371668616879535610481117577068819884,1897368297227308313748485405557245295014920336042176524674657990904911760148379073,55542236503303542936335285715449206853247666468292,173312929553500540482463502295774930620581095064281784306838705698785646414631297264107224314747422988039173896620425038958573055]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 55669663886737294607132921334312867431707677821755359847683884282741107481206530726220910734059137001463663659685239249208151301627715575623503781559636351673667191632912226981284457072225799585878401719875954111792233286961403118664654696332651079985613876343259939694231845931708372478217271465818919867216916815485739379495518576137718355227939211109230140551118600857255499142296473379254766230707271282018971719982350656021442074326659673942130990342145638548578725374966424394209257105947339697849970067419370818623559422378004431333781965517688312350287519607798343047433775746631992994052687312244093215123247052120740746855723103350699714198840938591551619987938034395588104489199366071294684981878142818746685382486630076293002943432728624057782319872452928945381463627681548803528572584477214924215999846118566762780890824224305696658670262083414240369485160875371838423074397152441055779550931054759666087616104068843954688051762876800982663642911520262075381238980916545374360882545507308011954002025817676998263108727834427551434381254401997396424853369145095437575476599264182544833914482270832869322209578011135161370773075157193647057187015611637344608504764920786287832677589998988345921701947500126774397009190751447428625175183516786872258050487187591842152563388807605883383048143483223789864441248462743168371226983427821925162983050066098848900893817882718665408766428756659202703259951913477132946328679643874173696804476651849678598152080573159290526626983494994530703653637383648709889793544070766580627234779917177070425855679237787342428409160379421084761923213943604531725427080060478177631861390433277474335278306729308723829596640808834070935028479607873011969034811456021559251975556395975427773949160749636395274055057311536199639523774882970363761065332292522593879128811442749414893523193109657970720221857532020999658236725867347662893345375520013770395560110630515619011785884270601980590033658356448672241677038061983854041088735625650307707808837223996062971384153281463383482123819126414138686470105404998763774119690455982171604500100287083409947869366543376332713188560759398088107596410095735878383529458032020676128252854724286657666418817873115311259239682406559800657710009952197693476197796414949193701385741554407208657727609742236960834031154154815446055793325990231082651235209288141225690407981908326087730323342051779005200999952969899347386777685773243042835089586734667000845363587585721186960491302365163678956212347315698858418711567671479880609097298503308094516593993928226541296108366545860327114362481382099735114755578991494169346332344489033611624534750720623986693467989988040358541289071636716004344730801502809214739611152495635462188432902969577693454741044921191601723766715145663439590065505843150387076189263989641213708340213)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [231612340889211071657205332812095704370450832245713383907204485701386553669274,11419370059213399892184681947863272733923817125,295011108016880720856889002,2476175089826243235139169105618,295010370147117771401082668,2535609512847940792173610350383,2535609511667114938090986911537,151542377351283815596458987877606111028,250569863037253999955964889059222501251,3773381483992360453135567304656,231612340889211071657205590226744462871714541190273891434311808455699331168246,11419370059878013721671350785151107366928824318,20771574470292605952603313021433855]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 7053194002166357019241129297704528229621980412462726621480193919574050341726818613893226361604137326955575837220630784572323523430277394792130645807378503339680190136330886836725573939287056809358692871358634707146997063669066457885247608063559054832893066112622368957432709430451361063588139206108125788594019702328370991678032772823160761876428451384260041833044155225785042693040784345473273740249503327705047965035972864961025757515586360569087364434814188276700050123007706320509428416028117566885359481894885325986166007063257037916526086832413586814134173376713848386402352508984824883524986599089104465296468163065770605067349928219001749668530128033458495823170293073849205950585682001360147955942425271098335565085129848518464188089355629888319365408674648120320573277034552171558943809935897053275909182459456313878056451777161796738911991434724786660059675427409793179439148225149025218676130988220773675917502538435779677649650154582708521495459019895432293874755136576547453187888352120978562914504507500224390493060941549625979351082286434603073662877465074916613551485574164646670210932300021301389935790655011361453276523953533074168404291606212922709021569059208361516180323254045411223810819954601934060219074016589045889999975706621915618265274401956978607429518149141434269101713616447786493016003392681582504170720786112582733613014327038132706709813874305943764478415544621754919913000521567834585938407196404801660628979379350154970593543919938652588069460520688659511819953588397059596310860312998620520792597729885686002364993566442812787601761793296875190074158137871117198158935332099386336543922247855522138795474727977400260907211620518778812147226270006205016366763869806330881570622252533260933830698228203402033414784382479319665110379745321130240280369759145092302101619328459916718273679945486270740908425567903076416295717944408252692577014170494840948308810708690806843509289672195194876890663470125272636642967112895063852130291433362490651815242740097035805902959114447139720477780668822059041283352578197710388606243911480413190832598602075623233069130067993368635338754348963293874618938903919456486966238017517447647794277103281736054618602624704076316065520929713718671835418626121454918917520040919898499056169311451627464378341880485440917944820410881736713270148224910627392055583876074086886466932569654991876475261990942533450694879241781567143985095475083002903318309212528429204046192377494929702356228631100748322006005000965889834028395276589927337555950093735929482656161687759090324387766646452772095833044701564536206860366681776245835644534428900092836924887617040093574227319590526725196528742304318620814332862664967661779811538137925735246084699707273269822517014354304945823270543895415297922703479661598816068573181130604914672637)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [1361274370817997264504687130654354963314703,170161873717110042143558576968635267224,308311358410288846150580377,170161873717110042143486514976281901218,3405132584229157027,1125515574459775812213600940895481980455807484165896440,3333061792829815033,28272990831202523395654947852771341245446357327379786361164596492751747322,37635699906023689304316,231612340633076763957272852038635971898051798226794070005159011791731674986826,11419370059876471941621568612197234027672713567,68333409204993591865947891653189388019452130244982,344690553048507643490771229190345007106644715024016813797355874157095098136994,376352563012112131873286425121265779927740394185897790435339241921978347534784,225978171401102459143261777304692013505,138857820750152151668982881653980938026911038060994,625367266207680546708217277952458157584147869855263380731957492176,57122794565452624410048889542939120822852211160856148496577000496476227664932550909728183254003917041076883569137,4090336455013078189851198175731,3387244546008696476932430707188,421294367250794260378739989923119410293886118009975790582177348095]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 5950950005059576372958094005873165232929515232970950865009618148806823727938599739837504399792281216579057581484539455702706544713537927368841926369985084569066243641842314335966958025006413396704524776394984758750359631646508196131658925802589140010352271601222365239718678153839849890841003919783344229889211543107226477097996831644480684426696789840246609892111822865823273799592910635726543637910423704347359419607648087578538564683879441727891597760617005295489465678597803435131480027710467076855832515646666652585101182934101216852075082254427359531248994554459438592892105933011893905371397220897226883797364341848607631721827304853052953376063127950596210596888264508023497132690152331863022978216937669371008091126122384054603410580534594735916273174114007943857293964117051687120605002952444719803770198472096450653177220253026598508435219251733780314692970927653565758108244949420155098218937373099328979874655629398410798169342065549216532015452732633477508752083267895979987983697725205531641322317553549344808260892936564935595555274564103168184711503322981266903124289520355219867640475292668104892057049593828413870751708714225657394516912980185257546371151535413360810022117938300506270610862452770542739122840468353056808419294809727073020260735082575330470910797782649112694199055241950465145705721699393536669023743744475694588187913483925189169185216579903329283847036444268100383616352858447538741047748368104611284786499224450994356458654237544368536841847569229201803840476085072953203645145982466318547445894017202836750296425770466974179008126248715123435153081123188653423464089753609306357079998169904562747277954440500922438572019581826292931758068215506979355759934503471156398267213554627807344433968244869731166156850683377597174687677704107482225661699319177157152254660226321947520519683955858650241734433244148675693919325558227613306720419538550475102904054068325901225695374731048333708726896905032650881763920861319158056912515332563800219934543413843912547290871602488382247548225716654318709002061835847966567019083204719473622049578481092634979512022599571150712313646182930519895162364008174789167559969048769212484804981841970787890586358260741816473448979617395954396005056329511195146931312372914899114774159437579440364791784702981900343594099690738253902219562230654312048928524719362770609221531849748380645090993478089730134330614080588899111547901274032607598817748217864106044112324389902245329332188183245632067780752223234564689779708028585191174104471446803895665330428880401543432050493235327246646572266663031077914881910710876229649239882384772364777605003428533425510368814965722500483098632277387397540702093349632839768974657220088613420654311694310723254572872787812355809924193055493452285031436394409)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [28272990799936128412741029286379829878956262887149808502295941680357063311,309522645683396053099854505,16414742432190301104717816592989951581058775722,212686864563108600930345722481618959021,231612340902691044990486515346019155713146507318881813069907546197234213337860,22717160465124173262914251029003015,28883300214535773545686455465163553,166173703189609294426126588039360658210,9318321263176219998173639959469907978578020518729482943269,275160580959274942571667651546674281255,573444380959084261745302104220891656197877640852133177998269574187893461759176589097415016837211278687139,3367337157157936372267916508068,212694735564308584833526041604590123945,15254406697167345071862865179502501014231989167,45941461488864215585244616965467331859245260903396432690074884215405525954,3525801946881099906468215405507,3644784443315543669867396905929,1897368297227308317039494176741037306086004593413526023560479657675326555685895118,343797081584476667120471462320731021108294528634966164843093745054344190868438,2534764858187553097347413275938329062601360303855614424924326216905880722608208871,11882821373108975132615563902691728288046327812260835503789281845855832382557121611450089956097023]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 315673868224286830923783050090068748810354836063053899344780832854014802807185721166986854562705327077985065201940763689340420885803941901492926775403528417724131694405946784229328232676319048228163242433452800838690666272718252366417245386504274484624694439906019300750194162753084092971683049456658408742565782228950490775450978498997455770464618236234987450924816918533718298825616553550017840451536501868758049461147668222961947641636488237212658234011079211460049164455695860361826616397475195905972915196811845975648981442829072880451889115544428256852417706783688408671807969186014622702774577768907207132780921605895477794383961666674903657166473831367158890030608903896932463997876375048602692264953723442726012592712118577168136367098266186598341590235596334300835346854395164058903780335896613583983062541347843150694755010420946291742954361290953512457028028071702943765045799461635466212535806842880882461870445281069524762258486083872118388047690581667188882777067640025114981165858374271903245464612926885984371714883774603203499094986802473293389993827473346505278810662687436847383493385908735974322926919890000673366101500543166840908928707276301567436199538998393322312912354959830751030490777659742199076567509683158651084075256095895042964636561990283713442708735760399244965701553762147059473943371707495093879179277664550765705708265391113842896077388614255724335912412062512709673286179767175648155695765926824625803128845864300806952337417179800822228564201152763694402202341705655917833584452975995516140475530849297890596294954316268518302461917700054252372725483378178274452094701834070902032174637698394744957121062980172480677559228638865613098064703580183878899074690647754156431121746980814000036796853264628181477667187763791796898557898875960242561719425197148580031169409558404735853896598382838603561576877280446630550756462013267379608778274165969844411526326346999050319425038848442253763946164720891502707309242074430664641186969159367686692145783329518451438145016119553171109290673896398848205200476844660802588024124795443617201478501824032148079805177917867974161979923719707695566346694542560228493811728927013589112021398668619705497852545883414859076573465975176189515766347729152090855453431000079280610136272098756298228123853588252885997291689339363989767648452978389608560055473254115720689991562697294453401813893197490537019025799422675029734632385011106926327581016983008331160811248008818595743158315427979803313984679408174553535012198420744955675347209347688019665880978953263285162431659087383964510410110887935416054303635745576391507563666617864271550331918014988868200936399522868281845029868804330197602006729464104887111285374443132459124507254598100196802823466100995384316014351013606564424949350568523989376005342512344547275005504301930430662531322020723615244748996)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [309521760077484973330578649,3451292822257828175351638096849510152807350752188823474516320709655892,5662270083184458336853755082703736430029040314751762183184103053704550,24849252798051391402430733434809988698644848238129357323528457499065859438,28162158455896463017642331106415333920520069086192664728915645527329226182,3068230761510851549282743817691177863728810649207390552498115430161382193592679886,2525669720331399946787579739602,205911248637798870677720006417435941146807463058594584593095981864593717460517801787801070,5517630546505467820652277864381293734271862426916477877744,187007197881630782843170176285759385293282924780944415634014472166196488626302876857286133,13661021196501292676701675494344054841709580460751502490666740351273825417517684899323,5581110511425925876742510767207770180084183519284335980982729115483647]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 432096718604634894188061888778321163026715028061069325450164776976400460637555775351537391902264637122850524229918164844806807318545404142714943980302202293047421711511541261119212437262176793847554385454323275356521969259394797619434410768521308929077510169820479734002830139133058737356004230964356913581643225784669131937918699840123413410807792058767292925234117860253717609028227140116806674775135349141914563205588812316792837181816551148782844896551789305997038479617405213964436432306402293310978584377972709006897473659310285973404823226361809055614007338276840374688771252888640689283785834461936781565401112968147245028058972667933439757768070253279093026714798410371918884076505481427094648931633468412128857841711950731017638028825516380726066908202156044399430683800659860755844860903344647194280057005408532222692160905423437793767703420225206689385614578651642441021066264900893147141214534826415242510467162047839214613361511134550618319712189803415430368937072674097837645174588564435327027908544673868299015630469931369693225966661298086232918517536784076443937532886113269737749321675463164048027730872406757827874597020291720741678340324654785614447551790868729768629120270248943343791494270449819632354073394529376865542180118178243848064016689740840321057871839835930202425051637444111569459025220201993305233157577420852152188992582650711441796823065556330407198186825848308367288153789696048559859877464391552021618365971726830751927953784262139160043709525294071848381573582684119638368646716559840353614419481670005031439155360064861296432608172145061621054975453459277081437323821869216292647932526575803413072691733748723524087802812049131211350970099035207925206601259150718944163477697419780070075475220405147269607900661414130328389952368356816987658036766988785674762636249927612807691587306857838332948805376631491938897876360183142699031677528841783106672235662250298416611874903707870361449497189536304398669570056399565758738849536618025432118399543971163429868711903036655181555565458870248139239879055453429651393916487741805955411473587280451488113083497296195958219544821371045184779706741376762689069901985862084227165484514100782729960346287679556812325315257003026112452783074270054592600849926205790551220099473532090359755892619575217289046003956028658272417206780219600959909873311438873592033352111653066404587324258948942436425483707007176569875972896004507004109020347069508239485149242074342071747827995647175773469968857396990389116649438677699849101086347180130093896612621516949120762020977036050284145876368619122165277427543778041709238692763828875901201681583101871650119287733916357100678492451256470778751365692848784481283318202298654573401619121191242606410666574664702700049383319766572860925)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [1778770055322346083969446875718106107653333874556541973164595623687215993789234702,28383014327474626359926215703578593715788361528303708777328912658835062300,696981374021653712680776631060793294470746,82219102023700651114921542552096072805009541971551,1867715568738823991780910386837317150129274362976259331751498660404301766259261071,295012141214655439283830416,295012731618552189046374044,16949894967450083475840103564243658275897097887,295004613826075077432393376,3405119383647633058,26713858069393739005605,272041074794409155326164647,41967579004537288991093751526395426985440304273482931533748756523844910771,696981374021653712680776631060791145676469,10151935958488848824291386932072658566431872558221779189559,89522684957933788478152869608737755516313903447876,327693661159237,2179001774795802811204803116872,28883389355891336869634971273412425,230705837755278531844204663467926180152367573002266544442566087923292226863041,2047282292328552606456527005912323101605835,1245234846055727155521386624663803529732908594357354450,1694929325205031355774613277988947465726139189949511690763070236056405412609244663939658137566,130939343416618824950044408346765574111,308309292032646025866493921,189004443931923924205429270251868212883607736910199722163091357303226688224208068437753847,33797804233626825146360,21842746550680366235644,1465872138919162429151257640959]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 153120961325870652232740530549346336334085896190815420533686015012124503507212512525356769776351099788836473697195764901784723434058210069887492276115713207860276905809072390124622106292566090276412395497598149058349779871424564852237257704330690468832767319940059834080632363357801752034623448140783205672286728193522226855822975490861287715287055924000240880658481503994683322499385305008888221819934668047088727663996075825526166822544781816733856727469006216696388658182739435191073858021571908259142159332772940602460501116821878052401338860332558080350741743402565331049532245359111586610119596871632874639803224660163117084811841304719660855662129887372127148320221861002230044416252839866598002484715244459582240536224089521875935531731097442051040143850284669695452607567850239681813777552073531975006125918091221528707567922196691837178145028661864940609115116238441142144410361840129934327625101775011108161576512032756211172350920482222719623096366757801871830114389909649130754161223260926856090591083059058732106130539816025660155386679435369992403937456999947965861890782312397413213884814521763905916962321607818033605440042081733715495793204375462267477981560376474262161401446420721781353887177542977700806180648514729379371014078028472493471048964471187083970501466861009305771494815328341665929080250690454555518709270601009005644004586530057068788379578926848147216686278454018783695750167232151678624549383769334399343172771311036414704593430451927367166830166061114158317771613020807216854595514979820916405893712111250821949783409341554448729471872451958448426075202750649535183079974154771564909954784812426674553449105990044219053005564980969104822738270025212327151914188339762892813935239697582016246011580448656154239726155065869339532630186079146179407564491943005786425897438475831088545530450848054841057668881580197156373545114193194726653812025997758975742341311678693450022566483073525547256968435375280206982226856142319945519368991257347065729643347885805396080895703663651450166829621601120896310514763422293811442816520333761704434161950441170056291577804800259136642884745655138787706651951013921838988280172202778723281117719127834932806184639268053113031024095779134445210273486855667145177854624776073317507445359399820487353266371353432449517953046535848675210904626558885030517581368180996259259105187245365486155077747164782892437391623230864823610055235230586808442043426788081475147855105255556573906896479323917190892290479042925266965247400847820800891349840380755892782600685102619206763073245442876100130550187225757678791746562123530473105548693933816365049393370117391579102821697249887400029842684074052061729641847967788834965064878134819757543757659438376000560529633342366633573752168433431298369793742991513040551006391931303051145827695645421078013)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [138857820750152151669062098935572475941899816747013,2069068997870655035339776343743965547020304,3621195402294607889,33797804233620110852114,10151935942045171105114812780525994519420824251598658224162,80757600544274061323891967377606375058472657895482,1889942222891241741100070606865970800179411280341203294690334329994678095325577514,1667605126526036790910676534892090991258063979347410200520363993456411560386904382,327668424524096,2684411477176926530,308312391481982545280450892,261151591571659518334746957,3437763481979139147859277504490918558967487473190814415897934694596975,265991279761195515935080816,265991279527001735822721393,17850105204286952136353837123191155,169495880515330683609313323183099527567,1889942222891241732868530475149293113715710462323597863270349494342321796494279147,1686792619916256045167698079460235384303177545466701155430561289964282958898164132344305435128,3437763481979139147859277504490918558967487473190814415897934694597115,169495880545077516459326008310153363967]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 208632726703639382954454476416373809570588831728784022905834853695421963922013390148427158511296394110355411809116277481835131848847475508204375933912165380810137146756965196297537863745265364385932817569240110903573593500469599295255127302369531034844717909259039238045494716755517674053248862339180696217557075303352592200351362834124776335044714191186986754929809667851561165384498679858106629154080188123458523623873032392865936404255554684102102400657537854376534110023501763645484461585053982211398813437684742784388690781821001409663284923948776376442641463833860100956468897794190029570499019367051643787249064654459276882475417237180264858731076213744442993579109171185644801128695486127906208321786203729031003019894227822628526945965260121507404130923565947790324074305773834386472444346405043237713217077997541784186978655341224812535345191835542619437172175499427582230756318033730259821059448361896472161553508543696149820749936572644828112173424627987514769365725416085598548093188962407606784220538641021449857020417901431051603369869752958426217047995890448276960620163954653157884081971650490544238597066675287531323404870037658220455195677502548063215918480913805648919608836145510581724158789744363004700265413251841729351193281910071489261223829578945785984000514828755016494747448146437688210892850375524044446430253663094138453856130743461497086693528966118343808494311066637022243037903231477474124589336868900316810090807222100058163494316299001257280526708602978990061884074694127238917670346431385388357557937283183262846289777267507653124480138275509650297140373636342224187311421685579115414956976372545065347564831994359058021790426614617823305056894339587114983551501350360996247944253530972038330240485704110101303436565838027595420641950243707788987470483724722761296957070076295167172709428908499401141968139655656515689725653242679930296972438050759558992841039702290830246092016687995721487456245416777252406382931683247670384385141025220449014978075106474443394606588268128803884651173652592707246855308947712965697042756780046880486124963436691500026647241839328633610892327505651606945002963512861346291169096807153488445847499151297366340885285773761577776564374147466907649144419290676570113123315633612950653409490673743542096357164746617980530577203240252669834698587993280631714503923207015299505883201545090222306467041367971283230836742289760610121172171624647422956302253412010233567974313030380439138671388505717708242801812541569128640928319220917569667868424056092306543487026880154178980811664573171340079847524960897389534229380118989120127649623751853709800607359980588239346980744802943037056692934976977392697726062110164691824697592886598153753231174392246177330973974387518565441692194116878842703484793175311589167464493)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [2416724943979461872136325251716,538787542876806,28162333710361148906763264583487038980658207608304638193812948364300534664,127827129220007209756102225497732961129563135812801169649124767417658703823752612118938510,4679270297392220920740266408660976059579859500418501846580170557261381535069067426420243891386792522629137324,169495880515330683609313323178800858029,51226986577316007342161535399954497333265493893107342833894364,14814629073276948264157942896857966094296256480541546331547129532678137308225667744734,14814629073276948264157938879439283678371786795114278456228122101489452261611900388320,3068257902269590817847083406072961778048544221996878387174528495090920606776050682,10973295254910600397103305132783578658691138559]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 1992794396780876804893208140541615170228410749530115152789325134640252351429648766857532003983656514218635555464752243045788250909632443138564059652368157688391100786670819677162452498041192966299907904960788761830320360762350571172055381668510931871360790477446161957161889233538826308264429461950228118707817431132610186153122779330546573653704108332248366625857724242175587413898265694402623507273902238172332287893494901427692835048961893488954401051416252491945384975643532134309962014835153343837924145557829424420036140248400675650926900480772940856551585282303070955059799506334324941506249299498090916768732746714762899407899437422064254674085269994924252054969053690684093923283360673137014978370603642660962575780902325464634469996823994338649301004263988853434501899472898320912173984549470810337603430771205822094776344448374291327677898660380024273036070560644161217458963794332359534818035947335201174122626269087729156931299088730525761527971782117637986792635958629610525021679249140894089072836875016350144745610491802724879121244845207259090372933033308760391993087236574989898642500072172111147726718887440650450113397195898155866743780349393199695719507964924181067628341378639502148611383307618691394447320478754839774133323270275079172100028096241684340072172705719121401473103708397430499651750197052283908282999344015396774568229890976504489358655594090320602593617755357492692533520420122399830929164194673932131030106371917461887888749864848563625728493374661617677044582612463851411972091760592438320173602361350359660012521140559383422383074101619468612625062644909977551586055828771192142822873514444900722621169474376911500845944894658782227964308019852954067585554888784055467656000634070895461728092954948730403053053816647738705443600825297899318415515944013442542680836616681834874343435139937972994566568825437848471717600309765035135159603483650859085985149101248159842677240482178114583358229965644973473449590570258602270170778199061188129108161861182472519048776757466437274279137493369958472682694599568986905258750265710872216219668159788123185711106829742649184465841461304917691710735885364846883914036889372928259173765893667241513168226079459218874651210760108730884336751218299704652040411886924150961002637710938957145837293529998853391416910160766927607538623770904853574716870920259454866268162133574455935005530108173871206302741725388216981438529531460777734236244710414892160441411259032815345419588502722800161146494067765616419221510259589948496525913178288864169725275780909648284324500788133437926724645614119099842257656688277296489668472444377226362999070667036744147567552944820992641389801990996493348835781643123481966397705972534938385069253905853437049991243043180289992582953044214)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [28162333698840808611643955415890084021326696297119431770062144915128861737,76335810420511957555970106660444129889218402785873544995488841,20690415101969076453852086120825936,20690543876752105810274801710056530,36602664210315654481161,299847991454552811915330937,265987294813891301225678202,230705837660903904146391123337740734528838428457873059322480334739208990246379,15603949478386876334171343464946852435809808359071536550795494078922059701109611709948,1867715568738823991780910779156175611796822102713098282230649666801517045261420031]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 634172467531384479385331880611997996105309280785433561483869093323378539545086159459836819375194916902721296178669694444401956338028161696614428963168665739768675514856413301780349868699634569880167419111196466189084785281021406291429067431229015764492333756373502263102352367694919041770339554043681033391261965136407380476210735976303329728987530951051300531803397119764370879494460464813649864151199668756787120828471521477480347308803132879288567163777200334066381252240155627549671558416057880550459709253864042845807608662254673106215555826286743148787073452640754266572397571395374891546324147306162514680280983070980783197431312937690304666308806362563043400446395087359500470483615004829777395792654745807153575002928301351097994569537710379620071666277792602176827113262985871317580670923120967332587966409555915481786102555898723831982950225491242801993373881639440393321325753388534097997727101709042190119277764046048619019403120645624303019017066662537475401905459491699931187988634640668708989582326515451419995322968155108128920890098476267956502942295851931448908502160434015431232551275549366802272912728611966473631282853904196794885628168453041333475109714966577639322557884119391128201471502980274994374554292529145612628998151635647362811677162969647709466189009220228572764022122660705815193954474163433815217942590034916807137754952139219668396671481568815770459689045732705941426674539066340898974349847349303913813866771986154258617551806706009461391247622685689901506218821818003632605207054048675582211736791643004208089863523112998506919269623568391068573155527926830650629065940661497686896752630695314838426081479763178011212202636502961051094274281636750493510584727243044379506616129141768492797757360096223853204160102277373789707037906664708711968139173602720284522884538388213875275312837402736875028983637542264797579555435981904512034691517133730505223956194135353134427162818557476871833630238775282365348709064466576754746884410969277795303453190388683825061249084809930601522446688867856070345635405745947377529071015767975257287300387715107246991988818591141598078769353416808590402966752834025419398165353327729633375550804808065144795468522004373146558102999003176304888358984897629546124215637722958049198936860323642301177921980167708207337950801894869820912486656746394262865414911091085137296469381951873245862942144382121472173095648589470659598170246465518143244533551103704212125202950089615961767193145468634677345598879638546427710168990443146479562658205300241815240635933851792149636800092455134671792022284120432725731974896666967699202922122919019108699296268741959623570483326277383532208697493375948594085887352914868637029898009268298838899165574717066837190448293692061364120904992837734796)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [2069037098021378679838237494041271326295579,151273627123537619163955136656000814951566763968038,85080734133488141592878647091749602956,297428516934256610372699861,3437784875346778394951587954829896862511947473467837417418091978180494,1026790477939190596678750709684280771176835573016814882633409568288447291067313885655194552259,1245234846323363366351473552783493716451662281299216327,1889930461431921910103519100915140787836573315055933636996759690286593446609307635,1667606936219183307059588748437116427487972224347436859141422129153666146663843839]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 1279599973179616393166408587993311637003112208254949726827317734323803096707542946530325505910299824987173283541949062554344287007125008587115630695525076914915084460279628800888086415972081712862687504754614320787252866973381101344663730901233011569711615545209373614667106263030481833711057095522084385950526638361389604697425885125976863307443640955184636114112091830673930311744716222587533403069044414952188793517585360611165353250529522930319493174426047564361010199625112227000964242677578294822004783251218330108222040702659346513801339310389329624274807176108311344437841857280759357954375256558934634485768693421549227613417814953198092189618894563403680442074999800795361926314925117573492911480167386126334195021882847793905458988007977741408192383694322674728102912375434067121503123242644497882436600666130395887752825878129920070760175133743211899080006766918257180183181317110548576127178701290889024238618625894933529307257979968776315358268143758137054263224822635685841803987724399964384833940784887051821087735113328509154595402412464735547929456712966058593280412566885107475354417850207206665550375722310739631704414665468138407632464133130268089532953010178436922498315965347210474274589041992409508555012739995939987933534690588533872614677778812640796582941736323043481280955149071709605909072970140034384808885696713880854526802312980494696945860176394544369853171482033320264981156407427912755126335335320533921226088764128491210373877952829687749811261130742868961966022863157334904390631190635202880700705076213669051134669777220310631335735325404189752140037952730036633741735823393256702309594818541787352289668659229073362661868270809425206768015137293773183634015432338329881438316499980794744129860512127044966623221440940631708557659823400270003110099773897053523781639714315740884867845454776770083583618073826502997998758400002616499400444717084292538228975351187360716710284131461613426271641340168201665025831354472880322160675892027225691411118688449489236403963092499615978480381543874142263021151948281147377868325141389861376473373692686958117566204637476263278818848247329150016490248602886740911365151896608485150445742942676178294380441692829186480511728338436325833655910975893406180744152958335662344619378205065099879010761077703121267447618159067389620032732808897115241364997504456104704666296305326224910350200251183560821951881580135784616832212906680100510476859628455590569620217077354689695880166700743768652506538923897345695722158355596131373885848810042316828854776077498457841705760249775945234488319525014650594813017966515946628860735870879437946797351824122526251258495803872761552931191136857550545496290227779902601307422275749961409962080650299550393320024)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [2047343430893508856515712272018072604035132,34831632655246777534526,3405101791461591104,25962752079892577376412467714377799,85080734133499020891787108883482069076,3723965442225992714942181820503,332092512815192,419648862644433228820461973347268465071756999082804429660813936734,3437763482783196941611171018016797309242156071325207309765622924200265,28162158444373110032541898840627549624009260068277208437297462423039658488,37192869922289237248506,37192617700917553023484,9635092635363863315043592601576240070197955071]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1137376952438188464480393242816243051550674285562414800095516756064450396292609097768209619533177249349936127150254127981446430658333068576423859804913462828535292294763143394571741656354628019478573849067475748522010647797757608039421173664362819354711898407219845350456963513621012654310969828148702059042502990088366190841366776449034675883054295725894949861583252909337021449088832724695152102344313099101606655793569540075929930878058288766167577402842861190081931103188924137525716227837982113448588391978639815886845947814099874865798321209101762605064210587604393752884615872865617337093281416815041915869758404647035266756471219946873047406857409728191119161065743423597059211623040252089957380514990425710527474980236023660794804678763933536995105386570781973142627750067717194368310326229264241190722958875258158237241362987204189214276389200105425016284664793392073397769343355145611162794114842730424083209820658446015167214659706455667969649145443762728234442522284263489872457871974123155347137871082133023954358452419108782384750710299877615390230847562180748871013834925148202853616142491790533316583856738132641908627206142510807670572024450454455631762722508255331790992310697134513617659500055333415494290532354432944352259341412672979745507465953683047685975035265735662036706790682132044228040537304230861201038535947146527295989949412316212109078382933822251642647270531343550584655374589812585568425819646151276206571017406213804137434897843034461048182358627386679737817430091239338824549083523642337818156433088678483166253436839283976930574730964645467080288777762921669918815640884708434902758499440661078177391814801717767115146317852043133459000566195353086126580090850678131435548150138448277916647108085464412312085905034871419922430835144699378819793137488224735656521363246576885913975974070030516000778484207157161918849123276910394313290109513244190228265386452897693332276873041920130210397762008338122408578771453286683527003087923356840140150633039743410357626319110911796437473612034349368815709927152780525827286882956697563645973806956048932001437756679972074953091723467667934767443248233923372053198111560765086065837424520720668225865173858538274041439397709067878779706250588002704179111760668522246897224963866907599732303360932803248784556587683510306676199098209269438123382855043319756495322640067515044738084222260292661243069003600868339262294341014884673474269055691704335534460740735104048088369517968241831880490735756359460707851153084531319051758747292304350153040731332349187666790969736040079724497386815828248747051523997618710549391173620402825012624158382179054564566521912876610909324795094069863708575239256338715609676738558628607113397116500237495115865310829131505077486620240317510076737271820900181740676)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [10385792154261403776670171677903457,25962752021863400093072133259315815,19797969280835569518417393873242730,419648862546281634260165710997426581796266103630196935058597759907,295011698258590702987824036,10151980874821166886933178992676387482465372316732207975344,3723878398533872701730648804274,308309292032646041974295476,22828249414113306752902341982465461432604777934151774824428083451208140104069126704066,1889930461542349889505201771225122044933624828446962378299502671797810243334982619,2416724952245188607386301287399,730410298419035065166854233106212770637390714331089903,658573108305156260400629798039158930019290657856670719]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 57486728178776623448940415907664900542134278322941238292810083855180666198798896685642648709421775595888505145351628002914930196193822123283573041606240725451164571398434948124731057749685248454100115748481963021848212612342375628114105386214525066999596918554601672130828337206945719508727723851281672118947661277186207445452948920289773871700154122401172301915529057410480704688300787212496138157995470777431772664147181063149994459061277564827105432671898593593938396360266230851138024758503073397169830645161719936717165928950323778125018973973743098917873606117536655362613279751318788632450729502883003050512814336652045610805017804985108884593779209595229683290854249334939307862402287940768130234163670378325203033120936405657452872050846056441491406497129182987415881895759508602547042738483708247031047921406528070759777316624625742035525300957658101744654137319349001505341150652333340338662847777322698713287967479008318592053163213796403672825774576931521592315303952507212598788860701994122805432818391216566783838983648559728985125552073233462890778586785197980791405931717372870521716844237077767047081665230159025627509678829693090478956782471829159847887863176741047619580680619903827279295425528845758980634183229585409438221710734293295899550180754765688527970358532461668391695359689952345067040511451127767270732574717279885004732384145153761494103705032215422246065172055328553343224316753927477758913394881916275919218179310664242554380807915635323299756351976634709156783090191473585472033604402989636280082261413649657931075348935340722032221124680534120817659931171941675095702886628773180861624212504580963557399308656950682771138811616771305721435566611387684601927250275241792709302378837831500308584673907384956445780868084337176277633830469172365722179250208052693426527032440523762333062588514215933652662951167847578634758857765137747870404559740842159302258476077708980342185703753544385474651662595623438785132394929766904263280429549345103609565268672608237550278335788836322606643380179614217440149337510747569002396796478120853464326442877577243527809168678905465158737319868107545984008046843802921294492168771104801809783462907178837861054166367439325907517231613013612344332998122663086945658102612901981092717964174669999746258221409498638523093220303439002011990454832214762690107675312667780588097675912364500634210103744485146698841218172869452765393390970265855133721227615862444329668516889101559121875863153831051023132255508120686683048831226992390376577270383930003689962348165784137670114650625056489936193065700688434685199672868884582206018100427277116679190524223389603039669621310283541089508343472099439615840371061496897996681526495268652229854214399834977976361940759285535681045052737960269533420513)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [33208084960996975365261,1889944935995297201709731318728335879506498872576918010559470958407524263697468588,35569466310229545766061,28162158444377326945432678518743628988919933511447394708957055314282302809,28162158444377326773712357265970655496216057694636570216452466939598622181,15482428915673364248464570314124689847963044711375875454621140769106513113478609391103]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 23719895659886831567927990684440469168880311263138696167538170367884384783188428413517860427573271950435198096827213363439657270613198531879623962924334714265534377274485155023789313917293841308634875700002751018867128176765722056607035710387984632587136949585680374463528538453399452854490029054359503095413996178574403693414956409794849459469867164522659292960322808289897287021977698604874192131216840296899192733267138786276438903315733253765175068214886671838855964620245630781671554519014669298889216629249571111478622890555210629492904928498702134494225620368043071520336271959991586693869008159813187679541295343603071847796843696522146435048865839057692970649423251170420807923605150306783285058720998048297701745694049619804634436071772086802306883259259058449084237145233231924067431430835839420298995132821421777752150803047104837997148492989152351227819245708657508834905734653637371818028260629951869547795869089993793578263210628937163189331924709641642728348722600162895656346446050707835440314745959332691835986576015178959320293861366977114778249692436938122673911674795525939059056467204890660465329285214408721474600358368812114438019378358702768010696960264138577989168377669864611352645998272741328205796059758819067034591485355132730045701503727003566445756251948205101150383863909260764782903643121153574454679102886795347742912687612694704051663374674601383627503804491160815333949825668857992672095486174433154942143792276975198615715013300797816708372007436980706661232052505156935141443405910776486219926436365773687312764743652545197888603519694224231977167701126378315323266774436636872734573681318854002601603482169981026097597953743720577380401963306975792200090833835460954775863841539256903008647373278081447352974225691225572396659569834651372883793043034380214416784110089898328403383422003688369957593052812240765524802377545097624216759030104832006211694502349222801371446083706818522292796625400284448503847274190078647163048872442198832927574934927334938381520770072061751931314681172174292280247460791001533491604733277905747369995596925382087383214739822950320477100973860622824881678011983960099278265395922169194710468553210381730080224842306344568621478985465509478493776891744560821155598917013239669569729865547486107492540006796831303940908773197947848593899559212069730731969584453942490235209194893071310436811590509757382287099451986173139877988768390324721025436834290019064844033510193715235199964307392367320710038554832341430671165386400352225906326586654054960708067771342098308894706226366597453402689958331667695718180667114965918421410330299437116671444096030457991166429917722953547410239123368440489803337801681545101762126647418250628268256802420221722724951939248538069376445298917904)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [3437763481979654147181684236568683532252867399614010791266522484592200,4594096082679320137,236971303337042981392010826,212690840539371939283139993321193492044,30506893262560675186602127021329997,30506893262560675186564740404760143,1181545458683631847794867498575861078478416,1181545458683631829659652038791913268498001,464029343239762,464016995143251,3801475731665145428,36011575443127452585559,295006827147071980487462489,3909313615108525660,3909335605877952095,3909313611885727330,295010368921859365391847013,3909388382436478568,3909388382434512491,3909388385120898670,481642735685231,3909335605878345330,4017487970317323892,2720464469087768183,543190959214201,3909313615106952827,3909335605876379262,4017688096197529215,3549128999011896961,3693384937729838722,3549129003306864260,30108635455094245346950,3549129003307257480,2265066324305013574532771177648613984456330,3693384928871468684,327677014593166,48599122438741856709048417327589611160135067127441,538792912637587,538787543928469,464029343174294,538793987559063,4197618765568036506,2416732202847744535641564794525,4197618765567119008,3332927621004283553,3333035391398334115,3909388381899214500,3909388382436085414,3909388378676416168,295010370038993982719676073,295010370147111172987047594,261158675986180504375545515,309521317409705596817264300,538793986903726,3549056431244463793,4269685152475926196,538792913161910,4269863279803911864,4269929250501578426,4269685155698986685,4197601170159849152,4197618762345893571,253900693057180352771149508,3404994012745977543,3404994012746501834,551988125060812,309521021829217316309454543,309521021829358071515533008,393660598144721,2792522055609634515,3404848873453014741,3404848875600498392,3404994012746763994,26861179837974454259421,26861179837989486841568,340889142709985,393665700843234,3296967015183109860,280499716879306876570193640,166173459523378544448469696753676832489,297428516934245598341320426,4629977527156756205,4629977527157018351,4629977526083014386,4629977526082490101,4629977527156231928,4629977523935006458,543192569827067,543192570941180,551988661931774,543220756860671,222465965343991384744152832,261155133346521670568660737,295005647204031185825713922,295005647204097173703249667,27747218096864454397700,295005056800169633320161029,130083280787847178787715108692435880935307416850184,37783111678449780805385,309521317409705588227329802,309517479982482315373727499,309521907705524752689811212,309521907705524744099876621,309517775202445088764481294,309521907741557939702288143,309521907741557948292222736,3404994008987881235,4269898481625091860,3981597727599251221,4630186451814731542,3404994011135364888,3404994011135889178,3404835679313481501,3404848875601022751,3441165776610742048,3405075402644672289,3441165772315774754,212794558642941571084341027,265991427100947728428846884,251482546378114711788474149,262354761052225871796817706,17525487604537522976166258582245164,34831632582670418071341,30108635455098540707631,267204780931709796950396722,267204780931648221076180789,30108635455098540314423,552017923559224,552013628591929,552013628657466,4630252431102332731,552017923624764,552017921396541,285334240503034159461453630,4269929250501971775,4269929247278518081,4269929250499743555,4269929247280353093,516831403200326,4305958048057806664,4233759698275684169,295012584026615990945009482,4269658764196859725,4269863279804305231,4269685155697151825,4269863276582686547,4269863279802077013,4269863276580851543,4269911669321387864,4269788524017241945,4269924866682539866,4630226047117840219,286549955228785302863794014,4269775323435257695,286549955228758911361666914,4269828109657067363,4305962459794526052,3188794838594637671,2540322671741652841,2468265085219917675,3765255598414253934,2900529273775869808,3765255604856704883,2139341748600321390945778552695,3693261764239576953,24794892297952102764411,24794892297952102502269,24795396701117885108095,223678138114639618760298370,214005550966207424289492869,223678138114762767283834760,223678138114762767284752267,281713661005989281802801038,280502669871779273676967823,309520136601859309996363664,251482546053851139497545617,251482546378114710714732434,2540322671742046099,3693261792425693076,3693261768534937494,20810305314711457550234,30107626648762680135580,30107626648766975496094,3981522957050466207,2540126954376941474,26861179736819384504229,280502669871783687829606310,280502669691635288582148007,280501489100014571170844584,297427631382417280946884521,297428516826132819005362090,481642737192875,3981663689977647021,3981663682459226031,3981663689977253809,3981663679238000563,3981663689975418805,481642735620022,3945494137751359416,3945494157616566202,4017692479480090556,4017692487533481918,4017692487533154240,2535564777426914143719394922433,302259497161586142177218498,281713661005971689616756677,4143764709392568262,4215875087505739719,4143764709393027016,214005550966207424288575435,214005550966101865803599822,230931693140550127528693713,3711348761387061202,288967807336567059718852563,3711403721937440725,269622632606906276981493720,309520136673969689182359513,309520136673916904034291674,302267762383909433500454875,2416686261009979831313793175517,2416695927988831702742238646238,32173914188796843184097,267204780931709796948561892,228505427822291087000522729,262351219097215336421576686,538793986379759,3981454772028723185,3981632903649841139,4629973128036503542,4630239236962799607,3981454775249948664,3981454775251783675,538793985331196,262366420385347144805699583]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 63745113932711558054596226133959688851517842518127284546930998477326360241668072988391236169429716034575483329828083419945131414939085682465070617702509860291924759174325188393292513922585716221754474611777739761328218380841672698666056672772912800443695130661836566672779642670480571388661839365468478715154495670394557772447563682436960006844267051469325386457375994820389331806569477690703593603679369544289759921608909475677235017660000919510930986881276474940112936730472635177468870466677574400385178340172134905119384639446187101053033194213942628113454354079528925026015495269432408364791951178970069704558313568580395203467973318829747879760654551705755545431659881549485302845332897776922341137369100790544092918155606551098578907502283528950247512283926885931936902753009515281946124106145987369628912779635534841232152479553621200602408802507608153539979179800629598921269128488430779682495479631098280003757047559218972674836657096538517462547409992789909909262761968293220592336361915551668172228742226677010288798872799344390876277409280314440091104727812213014905362878182937986127329224937076230566961490284165299662065313072387449089198849793600568930118682560879118758470434952455850637893252916939973539647972019698724367533881558071215577366042006291970119684850217214429751636200756949555353449420672868988617116453073553989768511149813020751560918912105975296075077368091225491254621389934318128147093625179083243236118120574790428495418928872077107599931544090844368368448411672000071972733514829613491331773582543755799637694478018442155414756113808714445068567246958441944738600148060256199719549095320409146755647847190062205043660778961702647574275674385116442053889852206349241454861388115126056520811049425098004089021722625816495679512715282204305792266027309163390173925019634350495037517593352347427255538254373819814924681811608299048882965297105746549632392054956795824891271244763881626912631862193645861235940813760424303408242053922976499860503334644449006978129935810305793306746350495962961311359225309686592879423097226108690899715097468949535547765986179633667347724174240985862137453519640452820401268939224348169626817496970603717338901210162576892246475153089377025165497168409660369594666658852512904099952712748952043755636164184007763583178102717898005975985069593237747411056584357099486333739431319636944819261720990981184376977982972362288682878715082518209976567754633827870284482263027342339242477744198310358419533943311309913636983460238854117617588034351424774396242802569624907685007673294258848429680862605757666709430451414479669636402127586239789638856803759126338644336564780909914737597356697368951359219426148924342626242233648170870227446350317450943537549935117086491543987455358031196342371836484875221496731157103181479209424848318440326130307339414103152046816754566228845532608375160349046095724415770829496270399069577132759113624780629422310938632086899075623786548698100887146608104357050863591851386473923098695730946392704998432410147486376370345714943999551129871345605231509916773384095331598394517082650417008924852779404988863983789099984287587579455676131178794492809231678158778961497948217728180206558981013472207548667051533966791408873528044382576370844499723577673066897422012937339210542440514619587036520667828614967867436069371001542212136645462739512895478458641439068069280819759885116840418779509697553168446593957223288417755693137133815082219092436248753435008475504956174515850566995526419896279613421417515120301081048968159129091172319460420082120673487732785403286946061497668259150292897150310449292222567550750166711424334328762518091958305712193151769676242090396143425527712727884)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [262354760872077488655486977,538792911589379,538783247912964,4630239227298992133,4414040056906141702,4414004872534052871,4414013671847120904,4413934498418937865,249912469606897051128860797345250070538,327677015379980,327677014462478,327661982076944,340888605839377,464033908150290,3981632903651676180,3981393199377567766,267204779508510738827104282,3981632892912422940,3981646117386997789,3981659301863247902,3981641709677203487,4630186459330007072,3981632903652069410,3981632896133648420,4017696910007619621,4017696894975234086,3981632896135483432,3981659311526531113,4630186444297621546,3981659315284627499,3909309213839216686,30506893262559937262784987995099184,3909335605341081651,3909388385120833590,3909388385120440377,3909388381897642044,3981659314748149821,4629964329795473472,4629973125888495683,4629973128035979332,3909335605339508806,3909335602118283336,3909388385118867531,4630177648204599372,3765255604858540111,3765464512067817553,4017688098882211922,3765460118317060180,4197792511221321813,4197726519855435863,4197862859297280089,4197862857149403227,4197726517707559005,4197854075283460190,4197832090420269151,4197792495115194464,4197862859295969378,4197726519854125156,4630212839019925605,4269924875272474726,4305962474826911847,4197788097068683368,4305953663701504105,4450068853925105770,543207871762539,543207871959148,4450033669553016941,543220756664430,310712384565024142766690419,194651372802360576362467448,194651372802360576362205309,3981536154948096126,310712679712929322119516291,310712679785004508343488648,310712679784986916157444237,3909531332636332174,4630177654647836815,3909531339078783120,3332995813542219921,30506576349909879917184437866746003,3333017807532871828,3333035391397417110,3333066177723912344,3405128181887946905,3909531336394428570,265991427100934532141830299,265991426992848141084938396,285334240503047353600987293,285334240394947768404562078,3333017803774775455,2900529273776132256,2900379739120750755,2900529272702128294,194651372802360575288463531,3909478559836295340,3044734649991188653,3296967015181078703,3296967002833047729,2468265085220180146,2468130931916427445,3333066177722994871,3909456565845643448,3693384924576108730,3693384937729446075,393660597948604,3224940212033048765,402469310058686,3333057393710485695,402469307437248,402469307633857,309520136673969680592425154,287759176700890805498826947,309519841453954130643538116,4089701713528901829,508035310178502,3765460118316273864,3765460118314438858,302267467199971058545217739,37783183744840985628876,3188911412866339021,2972668238117621966,3080825021809447119,3044796200899727568,2972668251002786002,3044796213784891604,2972595670350188758,4215751927169208535,3333066159469383897,3333035373143806170,3044734620731461852,3188920201173815518,3188920201174733024,3188920182920204514,3765464516362784996,3765464505623531750,3765464516363571432,3765446946993754345,3765464516360949995,4630226039601647852,4017688111767113965,4017666091201024239,4017648513778929904,4017666099254087922,4017666099254415604,4522139652303311093,4450082058265383158,4630226043360202999,3585298547746296056,3188933377059737849,3188924613448323322,3441152570391613692,3729418120178454782,4161763684406022400,35274102256442300453121,4305931677227503874,3441126189897175299,3441134978205569285,4233768524702372102,4305949251964784904,4305826106662473993,3729365358919307530,4305896475406651660,2436561007091750084027724615952,33945288105411482243346,34979170574622059417876,309521021829217316309979415,2139411874859382312565744095513,2535586537648440792181857603868,227302258882196275537269023,279293744088092273029697825,34388009956585591951651,253896560878381844193497381,253896560878381844193497384,295012731402221048802201899,261147016238585115716931885,309521022027578026697707823,295011993460532464421458225,297429992673582371053261108,170155463524823686767427400600671015224,223668986674087209810547002,24352170440183073263932,2792522055609635134,17931472532025100451799034669977924,2060181287704068120257170526534,261158971134057100184604999,261158970233207414619787594,1328608592659095868902732495505557891371341,2416724939404651450613618495823,227305210361248067991785810,261149820359863701973782870,261156904197888751336837465,33945288105393228632411,2535596211121753634608466645342,733358141779447279242596565996347131935784632408232288,164177588377520222639748260990042165603,32470161141624292921701,170159033932141251440337205470414131560,28041321078955369517420,287757109908769475543454063,2535603468218824695829374128496,20771663611648611601989458031825266,4610297361858627797380068920776298488408437480847472480633,20771623995127216659456479262953855,170161468177813165923924059079623659907,288967954964510066754933124,15165900695090572202071140444275536405828620679,93541725257612976406976576250338732173952587583881,295010370146974803480039819,20771544684763355480449786313724307,3723985993964836054261940638101,137396855158333875298977178384598654006226886218157,93547256490386307483084763831596517290683688341935,34536322565486465274289,297429992673586770173776308,34977260795473318564278,34977260769088261116344,1214212565989171578701220453029909023642042,4522067079435604411,2535552680641041085551484883391,2179035627816958242905461051843,1465838286044301806773513769422,2535567196014765604528758215122,4449939106989625811,265990098719082874792464856,2047284944861694322636779961655707525075418,309521021757291681923486171,2535603467923100116571523142110,35124870803259837338082,163513948826649093879038051512514007525,2265089585632799408617872792207075098546663,284125609867331494414275050,309521907543375366842175979,309517479982480116350472684,4269801719767421421,35273453658931121902063,309516888839801699788673522,421292557091222127177468385275668139329285094634549659750210097653,5296591966495459681277078048044332243618888802387840094712,295002104780459360952930809,24351954225629182448122,297430878225388682912551419,281707020430324315832635902,2069015164136825735363048723402710308246015]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 43904564725573931111656915658568240025227472229779417220607576116626597513030192716019707826576430253319232154954784230114127805351284503583306758922296964896121953476873949778304172647681229690178869830473377279897791426020624098946036542978316487646665559484683799796891370543541692300169310214544465032094755559927625762248629024880410275906668232739947131139269422358630712835411499015346595667331155095251712458342532976233130732267772887588555739561509111596708901583676158706008129071493327407154137656621675960880378854059131213597056393666821395090309159010610684479207689657164332837410803309872000195644671203634144974973609453437592695525277771018580612376074643565137892641259201445856453062431207360104809515621687248072939792704264319730815162702642834275695998235003640491107174077633004411281119457111642500839043975191876351824173365545990263373294228391377451668954415411344461203000625007741552943659596775420738272057884477779322699308218854766394127329393512359357002997498901786812562959580491114719145152727319144449929424958449649977649030675658075348532662721638780076158547824388014544615542800020049981624648570440406111855557472618568316984109767442267676013853855627517581066232502330278920863274196719327200781170656328076123483323004367151194794271744528910279850961247067582539173538977277418407710928303506621597306810714977741263429360949556634442451500139780622479569839690011686359732484970925236950670820857375293335406103058679961380215469813847893155474625052314244249295320852430794055600422182411427258054689595285492745302472282744605950584264715234638695503271812534033897439140577918542760096897517737157354500591811875303165122881645274333922425527230435850522764835452060471100508659561693041623612967703384663743533053790345837581741738517649138076515820171743648422488694042076852107078410964173942773470287861300894513319241870370212414322161394506802026154705981968863157578991116814720994001684828098791862142754134131494854186276325742140813946059794920761783626227736711138211916599059042614791081472633340368475772370701838062573097670863679251481374959502321223740585668397158672434905167932795402978532713726862062295961044713271283566068643956688839743553872708658673821154717515597321558191932620234919051152521012750571840253783460872401832675887546504206025941297400109715999083099110321516609231055802443800536138018213377396244182646248672017094501535149015418735204822475893424345103643051668007782694333949841047537503158428402885167791496952245448417814116083633749800664592061036839339053160739891724443830915867589949778772317326449756633371641114824755884037208764348906231823922381209619704987461626905255044225965630164605217167266750142395591345460039728954903604347858129049962432254675750729711264689819351040108768194466691373756429724581600397969414640200060287839531892862154207344086150645660798315646455008525040263291176049530570557450126336892769528256335235566097078037376666479601301675104813240203900306524918923169986647956180136242665666171148343444291070227561232890384722343357744370823879161243138868946665478848026663961758301406032325708454629225683621982165555050034905924339194892258217296000277933512155671546380033422519926417991385241471974268975439454633933770619508483133314586103536257445110849689519902710636464898114247520586398351386297691376006017032003445672516350630344485962396550360032436314189981634614414843424425977175631040526446486405766540335142967195302433549541054618129963093719670297542167583634005947035584629207686035686639778436839027019434204645983208517533468506182490771965188932331725943091008266464886172750973965357791967850968374800408511975633860122061903158119567788375011951526287712)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [32617572777710674956802,19797969277208054009418049148834309,43390416993380385796274540986410053704713032353214732966187528,355454296009772122270582518182218450216261989402575570309212164661,77098404366694463614020271565557130043425751716406,287123064924724094276169424281807770185,35274372424055123104388,696981374021534866810227271243581487501965,85080734133488141592428278340436251285,3723878399419406515654096606097,25732689792307539703647275554166797557172080175844614587041981753593058194,2297877871589615669211180848019,10151956932135388810852774296193578437441442315921503474626,27747554584446157073186385884926915,28558900509164714133691718383457220,24106424858421094901039856714195000786322408544600070744593350,2831203461259431916328742691614181440281704293958584945808156565623619874775127002,159158371667374323639360995569841980931507332987206598063055639599757100537672750162793468,11419342834627121019811447640145114338828473343]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 11787112294569929029896757976530883592057625089897498365650904592442138284183487512385862675795773336819613465560613766970026821449272259006296515817800151987824447420551979009558010871602073196490155490626185632669228198352814441426542027015514150863953640498526218362950056010028866896357912385769948305784706955910304188135311860195592527240768857027360677393239226282047067100525798294584466126794987229978187707425129437984199885385874351627837740044654683285652144421681277222685540334492574452497636555784782240013698182132941125189376145632291188406662004661815719335257847665551424239180831653639689002768958707099973607223925406146061287777381036184285687847452144672699964019118317835979032309742037930331068318089889846915224828908536451507108929836657780580977617658950341720350546029854415324733469414988472855590217529543826694637336932389884144735212212999001879550554091937501456028642049494563467901128728468775784045368342066626701843748516679165144049662703938118163135427525390933639523737574105789415762536947169805250074896021349527267740152645435144688827743741460590904678449709739437285370036258232328374386422615326451228395201323373503868189087922055976874772251488710652691338686300386880165152368971210923271378495742741311103859530534203743064612641380965855642713695708291528666012243423203393943214702870185612458651615815221818798609569402016061987777493488492195179309332613451234272702392099791359260644352131133556565628402237843348702311065735686663705578432324247468869348152068694192453952380150284385974400436487257454297392655587807876507375679628654250087088118111175316560865387634743068950180188552827719232944081068781746490663294642090850696991591798555647212067515528492712600226816087492110581872921723160031216181675366940659029046602538866183902144009694481567554018296146864522413091305420757074871688652149093528162335570249378188369919092587819248180630368686014192891706057372696410875847716790325469393118893941038517297913039776335623462879766827641489110955927277626736336269687375940551379152840571121300379327884193559135505418713555483214716787157247859260905768548587837045888354919286058739621043975736090887225231499254318998968874169592689075604663949513407218393064057134136099464544609645602574872562821958445559442058099080718000358714477381705942974920114902727429121808860320390975628391041263320015719715852083851305387231591291166520710380487046332585028356622661793204437084066091164820980294656283203234092020766470152465071929131453475554530896297044725459709368583307154174247335284828859607795077970491493512355009272775198419364625165411139729864922555075285682267058573904338760940231343800259247936350229939321839537848602224549845372129881318623508732011137578132455539174626577832128221506496776057910596989882708868819932982867327519864253285627149768835063139760280643570)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [1637948778871414236089163567546712397629614517840957724362262702183999710280438853,3367337155829680722555200918599,2069153403604909313644324564816467725276232,696981374021505145368362236227499430138989,766323777662349509022188151624091960906973532580762864,127328105911149186389818590449029995235259059391481810822593588270817616504095138994345337,28558900489821163078004112544552315,85080409416855611595542364773040051580,3723878398829110705291095987581,309521022117588448206280062,20771663611646397596335467165930879,253228318989209752806616308317693302149,229723652836768020453741958,14578213926720745341793700462005499167318444937378605406235441751665038841,37767409069340942789431061688365694658806776759158221807572479]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1252731101631297706130524633022204078793670264595681908605834122072579713256583588331420433426378560067494111982594487774553347730620976664586816393571864172464760755319435422302683464461427096640770878288758077504184625466891857557303871448431933484700840658271718050820931853011891969235566268691344504864236235764787744065768985395941338923446914257620535848659787343459142658229506604098876143543724773320346359157613652608113441305515994900967513298615897574747640594740810778469115380523805474697166721225323830500063555519628087653061423518972823663615217895799196105082404145834982792658596010586244255126272073740374268633298464054984080142709852879215607359881600777112689710641701909690455518654198904625252546729467460350509911248560489756906191681040980614191698023929278032555134286494833522054361991479524323798888889317580078048207256937009421530742877912757725201472915280591812935612922583359138731368428138520644062379260152869446665814657832817741952825236671707522646954451999907456777578387726156955378349448910205841811669586086081414284420120956316193101071732992734695623091083505388234156640401307809428451293304480416682031673332909103233827611947114231160150267360965565018838443795739589403999914916404295113544363323804364721966304855750068776217038767939668666889093546655688852995477191069933509890465089019031480587848700876905219860844592165615409743007772600517039714955485079901580029733844732653562684578346134128848127230361720620047448882945749494810773821629010313131627590999333032212093892732120953746265114416134919369372564759895284279213659452812656576286716716544300440682352913421018448054969290892500083255712696729684166076070748454070079159198066613141597096045602720525266439538364003341514688543112159795720064796095985470345226454770054670303539887217139139407429004364267350888606901189632495100015850624846158396948905926764192970765166895898679532311239406043480944785429839673879270444703256097831356099399390736469841658518264786054376748618029112160313329720208317204045583692034863562631516710202877289897015037787508591493401444992795388702637833807781586709514718455467360685701090667944511327924152575375287768606018817293931994998394581302815389359934264030200965085997934351830091048872704076134702329358747985778380743347568892791138683549205319273311393917271585564268321517567098274193433855954048186131049326516514888442826921904132299482989528516050725579824695840426565548359998481539939783111992059314613054988036726126093359976356180743933271157633644841762083370728770036502592920228754497884689105003404040946473385781519505516545578937568887466421804248559651550385094327472156497214617337997834976660916664417864705946471352225189219127682942164381514069085776460090757868528269738927684505739961911663637858154159105633906868448)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [85080734153315734698410127704976283152,11419184925000570179506708031067646754269451881,285334240286808576361911930,122302606976210525231227183333777135361,215211524946524076824614677,227304324917462142935258932,2750158121240803327994916244939293059732996880969361969125995634120525,20771663611646398244932978344482644,205706953124439740178791730185931344852824600397129478893734090607,696978714916476474264982386881187235289013,11463280014083619186708474530286310331066668983,93547078084425386124579238983620977641053162788855,114633660408,297427631382437072156186618,2079918205322091903617055217660,30505962323187913631267886192154621,204061448567118534136636761003373994347841864531495899030385481727]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 62398988622661945135492790371328587789447309465738042895131769084167093517921656920158904301105327742628486937274467961611417404472599293091254780057900811301545698484396593693489958579821083976775167518975406128689566410633358978136910313317063829871027994327124431909202913089237853475438800913625641322937655724463755144615584809529511468068199508214213372267715047981805528873865451772229876068506021544152451874723613232651668093320077391387718621264891735669059530543336726392481680215726840074886542438916359578984724389350642038397902342480922582878767962559396955976524600110005265220658459077073702116920697294663910624767065994364606555693588680347670337692539696103864683050000003538591756491007817582973350060760818368316321819913788257273541694977584325496256687630369575747050514849769886706449632664395936356793819273720113773742306142327219295214015792178190696298662415692516176544659274269963115150901180672992419737984279270122313596612106678157392459021557464339891658543689261002089096063581526785134579470740775853537901037015086921143999015302985328190052691951318734707179824842756476746108272011243552905712004400438268520409068835138105001272032030448579393470820453083906070705553135005786113941836456766880195816222395133832443279981135855520371882607432911016798932990147727488161783312589313012871752788186435220811151683997280718566139653569073038181627075298394373324781679176480770992953196494532466881905932784118289009191946609550585451026370420418008182986245883997306662640011061135335718270658905001995306820934995106044376564287991707793572399227409723397770577302536711859240567510420244881904846223076406318221854661497225753255106551631203534810294083358683299469697083604981908475472404806676523793565312176542538611009930362912486627242964388369713715324467651379564648036929492270661151511907111255196654970788694666792498347600931529721044042249356369902022993234030026801309393666705469145366616870083579686037172010788883935170130463150656228725215963505399014023483659120692157354305256371612798961982168152226525401787543728213655882895126439209715541988947597952801208711572215953740930145988034742713187019030068636972893196353254866461619886134717613433176710781917675890272964468256005884040104143114425189339605557295426947841454938904624428953814776078848276153333036733051993412299188300646124681653496747428100847833058596763925347229812620911216257983452782394045806588270270107692097598487382298380953674652503196958847716074068165470248592272227220991335433080205317684932952710629635670357416135160372931315599973066315696396485473999575752400145706434140579121762570050145432145935054014236660187107134646730582425510789881919322482256339784847837067290041564992631084809918327313712624756463620616093083943395269966479623900851376637593909731639843651349103370241038629525022577143245450582026764068)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [18883459288984909420582366262531729982617192931995975157962752,85080409446566175342656931329540642817,696978713942881193163225410263440180172803,143571390723706983691033610798794299398,2535598632218290407782499506186,99064272953,261155131941134673973368893,696982703249649489134464017534816590256235,5709682305021128614989529231645237304041134189,250273620558495683493517510,309521906696472113339324689,302263924560206647998699835,204061448567118534136636728334937298454010382139111491297515559281,19482031767178800028023,9813471342456739109941762838562727475481958782,1465890275757773586184419432833,9367031741499138129255449019603270866247113107,16771336503528364846031643914741271408909506968,449007652023486006160704125883464204236180615057267099,1631236406188133153548352865325093544589866714077471639941755523193340,2354194538068269388846876367779471626456237038977228626429,2911873364987164252740047801218907377999750659808924038710897376647679]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 80934903445948452672554858180777529360468571097435087537517326489694413636615357759682202297450525609805750479888186998724000590862013982406208514809521766216218154948582280836145351331070448356963512927949732640703090635692084254884707237301424374405493377676382109027538326703528615000642070247036433924796649397360497960347818759564372403129251129482277577357578939081149613752773758651654688848865067917079404479059562464137812993150805311434412411291293140356426095296408821108088779573118256120162519715457658104496793109580302835780083346546881137944765194486393215430029096132123899047018698907251779063686378607788064631762848366381395628206695472688534529503696451763829067373618777576519758199495560806334824219862748601769347259297302247960327326983169780123470055656257955879724955034712076861624454159918384445839817834933788464095273459282088642617597661726382779849342900478447275157112278967591976184933548395503295004663526621543002614468460006500756717671909454145843736181072807066750864152228619159815105452595249466201109098893935219543506542637734312697505144481609277342259816009794728415202230346824940913718442206110673566326132906558399073103588611490718542236634011496810927346226660121485678485810158337832858622919951855156911939523122360423517139896551817793458879921154165847199987440184293917700644447243844960301900510032125792924878169820590811441300314909448240471203756738606073616834330167720012848335752835829884154326500574516873216895193976737151908796389664694257814876915159085020281332772123871005722865856410104588301983134735290057637501117537398386291721240728738459994825439699832680471803605021074765053534532931916323142737660802717413503611165432928997735525785624760333361258119780713843765886816691023855763134037479862213970850176293953158269671613479260137776646674217708618756561659031298487297556967729492659614924115879519774051808869048635717621658933816284675896525802043841580122209693057916798456313827265820765131948736271914466359399580627317600849729694943574320122963040986716197167149465118149989460385570297335906810448081212530320986997216994189880002195656561301618211995132251630416888686863236453795185212353348875396771244919376484098227745980269845104314786237222068957118306612981256516377423840673550447417211832985535826162002264621148763900669572415044009517671148552364751280342157272262798753586862488465694678658863233359410501128619864733571305247667081732822650554311623331498150883504269242731151246935915239449111261218190633780432250493019182905068160077253530380633581611774908360726056727550356439160125667605044015690430027457222860249457795211950185966474679981478613112109542529573937973288111670561258512474740940011300535528278467980380359193860482161967910171535874873494606285276597694641252687441041113050214786838849212895257958559950811313875912572847679806283016956545255016063393212)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [207357680647330382406427156858940358628611041478375662852669332008,1862077030608663110708699847236,295009779274655323624331845,261155132914114527249062474,297427630913871382464191052,2069039090078490595482028491952406785710672,212295199244049950094315599742525381795904551961743339606740458283,233954512812617386377197049921122851629,28558900489821458297999880411405102,27155877354625513446194,18883459288984909420549697825835836151134800547588242288040757,115805894037721885818212017326716157165498520989295422052716383284837816097600,33913100087572523981766689873877826,85080733846266708632088552369308719947,28558900489821458297999871284403020,80427056746302973590760540080161872723,227316080436576925349198844478668725076,27747218061667197410133,30506011840789780536712614140762967,236621487644028318372981568469512674139,227305210901653616742783837,11419310128965631002182651070636398657365924703,11419342833296431888251991396031907685049621344,20771663597138697861373962836728678,20771663597139435731136911218793319,20771663611641675229852597520718696,2535598632220308038011507202921,696978715322273232442685178436080498793323,866419994680173,9679155044045136116434819746128889754409294711,284130922385447976535481210,34388009956583444470652,10142403245063541571758180453604222,1197937505223938101509312914254782700903314,5709671412660775662653551809643870231494187923,1257898213499503969488221264789,2535569614457565370476894116758,2942678815725454394838657014341457337580505510713827154839,3451278010907339414056824547292446687547525999663973180553306375871388,277816521605200270749173371189756320669,2535598632220019807639113587614,4129840511328094432420354743200,2416681425307079708164027472801,19960169128078940508553665413700514,23041728506159402168703226862951331,1072658424582349537143467203701044407622568,696981374021416008849682349984063517514666,1267796893830737765706001865643,5709671415983845652111005345344592256787340216,19797771170528532677318195191372730,2139382853850444941256790137793,85080734133473633892297085828121549766,11151712112845340789462122867077162191831751625,78926798087284741428571858972036197441888242818011,19797771156017880778713777266514908,1053669613641259913170790741251963410240296709375417312,261155132445660990427257827,295005647204031174551428068,261158970233154638063098854,309521021180690184077532136,83085918346450797260202215567088704492,3763491271455481050865130691565,3763488851832612105955277462511,84416119897899106855437551504955595768,34977260815278487690234,295010370038888412423052283,2535603466890064579184571407359]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 7802554000140381363864903954539288169713646595788373723003793364883710176424929883760712795526931075109649867108798638887626393683492598158453859552007364549962951622987442898961628623064530367527491373265135846207949717737228993233705769658727754506953356332784439668117263247015629612607262524530736762813480218055555496037321482613198559217375909838232312688110409722835721952566627324625000175117559220453422811558328060213736963777818751941007862992441053787751986326547754682986534204470482877502675474060399194191246350482650017237821235454987544737014594007641378458845113239000152117428059142457827977867610688922116600464815497738449349362335034205552176791987751377126659982992761237304150791528154474045542495460229251916409114580406039421311357963040488425570497175018810796533477745591816898370293163908322742400197059416363928478721405726867516433482950707648872236975001443117786980516837313143629542327591994389525406437938321353914834277530577617616581916432303172389365271058644801248373433111194411113434489035605367847855725774207261555765653972569228413591148468078430081691661684026970321515810539467242265374987000559542143206274985688079886550431004379381074701130175601161885624399621402680653185268304678323067692932728618556122932251223699970260829926825922672682193500735039010360359431674589198266023016332317393872878714951158084030568530765288213394005071438171658893578451818207722447185837948795476602124496037268936063867941570243282493118336228653106556262240400257342065635601025131910384311067596864839973046949169990184838208793493446328998160988516436022854176656977153254478039769828447161698275793862764050519996376095852032557220303728546434323138911307254751801099800537687841879039887412777843913757129250765422264873273592207276958233407310617327678709680331301032870731075200445658975225283496716072728856003557780198462252975219441588866536454613462376777975521438101905436199811524313109929219612629023686671131324811286558383930876033317706114484943202613852082231560932272297223258012681691910089974826868066384162684822536995990219984196492402629280413718031526440609838373717766584693884773371198952152909796776964971875116652089521699970473369320427776674535543688073655965332632949355311572500890870456602991832215740952126599677686939044310401408877329422268625485681560631992281468650022881377708955535698572878957534018460863707819264585316548475183062946444943753908678243756364930728045057186452187256332023872173049109506196603390749741990535396137795813275547374224741385752790586572291023175973170492766750252403578491806595685064833861595847171420606136496315644234169332727815475296084499491687406692929748413216567355173925236097790604237357549365505945140152455084772276646029081069657430197728459106310544833583261354708975761989662719828244558078447602916093569296217950354315969238841730675085849976679835824398772476855901781278757940620456554259489728603852205251738354384770709727684221318098593357747316847785978680673852599608900953264295575244036754344300071001418)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2476107382896074436482007129088,85080409585220295445897991634620668932,295012730663685696769383432,3733749273570877078898041576457,500954136062493837708127184733071045352459,20771366446794585816978292242799635,85080409535697858466352200908467624983,15254035992299359008612283017780248,287123064924724095604334960205500668955,28884498559839123862979032716598304,2476162995254988474420257283107,1198462580962195445604309556261,2416720115655601801582084774950,19797969265108021131307258585832494,658865095573719212306296994030896693795888,20771534832029731627527569276623922,170161468306633891232992272972762733619,2139382853850444941243904973878,2030448966096610019133438319672,766339125169064921934856523704126838155473483633548349,170158709324407545182366215014141844545,143572607945603528713495913032230296645,646566867046551609445070742205490664813521476390116425,20771604159091850724716283287854156,303476393019532904718556237,2060182498991701489093278456910,262354613243984933541960783,20771663611645807696890254180506704,113022131281,284130480582260752565328979,144231379945907225497163188143976668262,5709649618637826517262840260381927740719914117,20771524945436446331783037396212877,454574999820965605759802510,144231055348125401604530853029755149464,213351479155282400882130539420792577239,3733781915305984538622387313881,1268657744615392071470867879789900086566128,309521022117447692461956472,20771376264471721525814174469315966,85078462028196404099857231562077166983,280501931785632422989290897,10142403232970003028302093670473135,309521022117658816411426224,2812770241374834219821772201424,696978713618273499355357021874203723980241,357098796328895379231730682151854925835346694114081163257527295487]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 884353875117817776701766326885022432552271567294139957480470765793582906837640613364290314365351301636687182602485658644440942660735073796332222086508098142042241040324856647810003846220874157687315326361401339410639231892576388774303179382998051649507393158097687046812034707268679826032200773681195712702556539636677344735693536581441936045409616931532282682017773922473746419062055148188971667010762165293773654350555155945649573313881426537037654926803945909628860582719936232948489243252296061450110004470688720596459809751934721099825746521566667235499409828078187087837226892280520446986956210897769584970104814161101379722892917746184450394819700981196332273934430936069929857155961637685388761691508129618906478488025281384079725025245624641924193281521594238928869555778028671566567753867028543479457549186195781282004593583781836829173176868532234850544418244443232215487582243252937799397298869228460115694806656713769949053135650733202459882999828148414203388335248746837304509709841796057869042403121950185454006090224656388171738253545120804546643766380895617672710191998501928601746765419780692019762406135872180589647373631252738293592854039145315533180793366667002315471672112475083516646826369859150393839225333685481150674188554771412363092990224202291604461851987446650574168174219670285509997072778481852343997422444138306582913975228016144026286395305857215090072582516195422631803592594653404543576138020939993338214936570494045018870934911770901008624069460707111245983145406968317885164780015452885974425895386791192030941967879464026097573493061171180064510193744489712140480260704502295328950502790681831957285602384288201300436335286147009590153544889510890147587050451608889830193835196913561936570893069045205611159156417277582357119874641508707277021866950279298334588608171056673741437203366356836963546542913821505467921080323885955906347984385277070344590650724974385106727094027006058614241749090780119582614097275772674985160672217583386468327822418285360054316340355049164262356586491197291403706137420356696525836412218707112858465894995045051486008561756789402601016433919195951668501630169193629981232900762248193352326938865902266079231939687880892567463008501977347390315438212601908853206236452996413063672418214713062092069739328021251429249034207476852753015556594176372885704131149967871973291607744829277053858370250489264590324586744127532757950927387880163056712608548197360735465933325811802041522879496893138551392300502391463785374539832390915546279931170612209026720304383105447453028214856629412225263333625181743452593518798598682962412458956123747437454351969343627914765409025566849178734851896984135600939089703925707313322539532054535715349119674320001682157641575352845631424840555684588061033433385319774244665346669286392437706720971578265970380906588177957791724239852264914587004703667040883098939449388420549366622826410732260881714995730723085608700073081942083304697256430578830241879114354723556294)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [144231379936024258692700992731521801866,5983239774426843619267855810236646056799546014670645026460,28559781922472685360485037524311722,28041825482103433354925,3496053900972332122110742388400,43590646724775967408873082017960205323277707519726424902754070,137752238989854250041523192881001567216660839554848,1348155320678494114498307051942205529780169608571792284842862091329314,265995560090341356329393956,309521021829217316310245166,2535562346144171509243148295986,36452928160424635916105,1339494962966751908276563427338598570975062,2297877862733449157974850953048,1685161236036106396755813360406681142602653844797011975176110613880738,2139339323665582931502223384520,1348152026656027354111324165095404858227872714838389932711422017560546,17525230079161642781551471453069283,390844465636573908840208632856498904584193490781676777464885737559412928307199]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 110942489966671296891257327819894578261314118963959794227291921881455540955552896553644302502693096817008953605693530027812685534976371352572916768810896510829339197970273755624419614682985151714730238106011574795289107835239986921246152867985705518915967610444271100627696961942355612196003233618207530876913064874503702394451872586399249513556667023179607355709394323997431749746852116797847068614581498709991320955045049764121435189765950235071936348660038924866970767518594320174669915052897594437585406306630469878553925612888260834752479638566144607665200326352628816218877365202244922485639605880036835999426952034040845533774384885878786550683451149513993612159449980720488504658385353245257239388068981464053074521695328217292693391585177258526109634522597096919923056652819625261877470422189864398051914359932707923181603921888165271166230398803221128637854090097243954654662749515014938935036089978725853503082543491362517328474212891587272083862889838641469151595020723158466285869740074709072810945127347510424899011852033482528371109296736271859764815427570593137007224075056924822017595398846107416578452255283773469743908169624559081470472825862722866749904806010744811863711679828987629234883272404863594501061037818748222243860768302379883448156550169023470103165256529283585625260957955420575392193658305134234752083210518704351115930225263655872234669589065985207991847136354742956859358480205922319805155297530663678268219474097100531804224107424799266269282180161904383039405374282871074235757719147065058474121618519519128046081537093639153186372532855434861149220165148345888584709394758290159565989181144506415732888054834546419551860000296888152544918662763034557931238598129963988288712724874708766038643587438473825879164240018679032978570646894872868025651715237836939203308874746233380557225930827414459643788140955690137532926653907398591496768223016615650186365327000165422356936534126778446438171823736267776629512249672175760262720310712422198509091815209518844326229225937971868651233138231040193159955488904040727040860263964863564900472032959732458221302870955079048010657285885527698853283486404810281075455113846510852342551305258172837103267583763541828900601751240991073535584879193540664272856405738118727081035061970416971184328841374670412205075023826596481054411885933248959879445801118189849574237647380424321864843403387649440918840929733202553081797183333523512703003787384155069808799305130069514565142660901709682074356209057908003551834827342931664453808024265697871296936381575565997374248672417853857755345222429159982984013874103730360870203056739634637702993984556175396210978168653960992534769108671159080131428027462347435091764683800219145772800590177770278113182117139796442147762964068856344778912427933029132158674016243234842410302441556115083046124885260421077584505274050749498992428659442154270969323638)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [164569339191409589124917467954225500332318388226195107134973304892,85080409565402373894641550811883790516,199124934895154916010171820787929860936955841404500284265294094667,2075108232572898854458690780730125268560858309808068632541080083858569361438695759,157987320962124764956297591223996098312387444763660787681578869135,27586226269960476249261733025833362,27747594198527414205355182656905619,196317691715684450596830676117967910692550280636621896650814976047063731692019,5122595573711746000726911658231247987254014327067575806013404635881976,573441920101692673948982241053784187603602328552092027993510604384673090622804301562672151631021429907967]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 1271673925012728128975292422068526616102862849632330278208401739378794772829916973126198113966191527930151527102105702277511396877155728517194659704946608720080727084820173237703039768508170849649259819864536229612354131080292777198952150708394117390497487795486678488730554713907170133086954446408614602892998203054405349828772234725955903894151952519544697497013073729131397107694279366978805654605603935944035197682169022985538886424064860843388558443075792648169781433117404713156190405744258188787867908333220757892595632894910157820335924577190022871602706743923952689137813614472812766248567832458392790442605801867857811938529360273725158856748932050149823309620162700533034343167487507069312485027277200962991063785115623241863910922170977962892579033570759118013562477835900462002917206855347738389977926044024311757815810033368336525961296863996137210640615795894860699380327914813127003942946781800840331773968565123866425386114574277368982696934492155624117758447471201675851368518075038450296164866045573389142678912376300173604473874573279705200412645813114039224953469434879420568545446865467463156690862343668185345612359161376779341390027328804224960479951195135967324613398331071674621161224990481727309543625534987651384825592091600138615087053027044465801084111390505325586650908709725328209416844232392997180459632297459444307128354917803183767743840614371107464028790218871208126095187976421725915552586530614299634781570970723911955137065453536795315337021799541627039191203976648532889888838132931258137556902869829893154886548016815730096408455635439970744613016778730803350402364718775143301199452285488822739293993963193499485208873695019161465958797211213956367657760529914957326408880179255178978504940599078989473612138402209135678432751519730476325854051254545100770106093583122357559308497274272956840049207339351007166019161911676501551938262657320954320619295267941913341110709073271082026365092880008898708905495938719347377067891818615676815287651679043629375665657438651947683930376644846209365355326080495065324492290460006856570700359380983121866449280216303056068662183972758889721134265284664226832540330348117826702932673010868160300559674496545830873709135370194172932483066962460407673984946464949158754518399731668963944943348540379795254880873366882645588262295951062279451677163771486942504040552068336958385772286762404377093500340353690230752087859130599246304113057448024934092094281959451276694622916129976198090754526825241895574482591413356470149846823599567874302410446779103151155527456400681865866590521978882544581684823484745608998458651488906734224602488967989052077315132635233345654533717699246803082244010148019736135417289550892811312577225037387599298321292387732633810826058583236950034179816455101409201620092043393965381558446567397531004)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [16714448743360997212434284463809126,4305953665045815911,25914941236143420733454842341099406457621086007558405875720808,2972677039846908521,31879288692395890238059,37783165745836175876716,28927161102461859160685,32469494366986883981934,31879504871771583701615,34241048387993196061296,14758908595999746712182,36012007788691680158327,34682941583427567247992,37783183533699854131833,37782895303323702420090,454573966497074688226550395,295006827147074182463677052,3763492480381030438514298643069,454573966370951908428538494,454574557099107831360840319,413470488450011326329348737,273246162682239038474314370,265981981647278481251656328,302267466641313578116735625,411049685295701477432812170,261150114426746624975331979,3763488851832612105956619641484,222465965307826231103480461,3723985993964926137249604330126,3723985993964836027870440350351,28558900489821458207910286550950544,3723985993964836091648558129809,27747505070472248560534815502557842,3763488853161210035821708501651,2535598632217677814875058528916,3723878398533908750318340203157,3525783811222792113375952396950,421298585315753519543786206011262671920636787474653621086641611415,3367459261469784698387616653976,30506893262560675132521545144656537,80427705743798627776626941007800296090,23123214749892437849155330336514715,28558890586301144014957681218347676,148219307371725043276661224443210326685,1862173330936408461899694138998003751248542,10385831803404314159293547470021279,30911660032861337989466492813599392,20771386279225018552927245278470819,28884458940920835214720812751184548,83085918346450797260202226562204983973,26043852017422370636793523790078630,10385831803402543199727897004532391,80427462463834197409725178481660715688,85080734133484514815455886989712057001,236627572248052661368698637317915697834,80427462394501091991190860925938229931,249922448552422044208484159472370606764,1197937505223938101509312914265777817182893,696981373615817341632513630564387830686382,2047282288028295518681825068084712668160687,1181524187789909565274829165110598243508912,15879306736797751089067906475286580788673012401,11419310151569972006240404144317350303599649458,128621779008942860494481291656733814726587444912819,32025709624509879083700,3065272467202540340705596913758359991219786019963001791159,2354194538068269426959831096736928458304271111982697046712,207352859784133802885066057991784381099694357412600619765504041657,401540878193847363051038365648269425167033351040774323226116514526,5122595577528763381084500423483941401089510438609880891484478631994080,34536322565486464951010,855424878404324,81484336727838340336649520395043401317149887849212,873017064448765,32468593693245193642751,32765308862096431932161,40979396928775554250501931074217734127661936750278787312280323,37780733498543997510405,21842746636452204700423,193450859274640665521840907,285339111073832814094213901,286547592640418585009414927,1743171918268436964593495237393,1238086335987229891461845377811,24407338781228270946985738553051855477748179207835557704957810729667420949,2535582907033158461037272195863,1267796893830773849479407362841,1198462580962231474401328522011,144231379945913269978687299910523872029,85080734143388031144683692537586279199,83086567452893637236165295312737854243,41964613030250766945122727131126891817305220971309796379433433151020622629,30507794482909274384905731513836327,1630538078644937001708136964963731431471653659921838157158155254820003092612932393,10385792185696870026214208710009643,10385792160306032874743317551571757,2816230075295414344008071905792564346410759926864486413299463149723147629297296174,1203382021391119100291639982768276772774708,11419097784793466888600653375239019559299605302,2535598632218290407786259178295,207352457681760946220946666700716613461869520732668183582037140437,1685151361602691680792943939492368967701106671174890554136986791338972,309520136601859292814435293,10393154580743228766398422330470437777610138610,1725630779538556865851159372698710702957347184124057039564079178081279]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 8824662423542782315884207711245400640389992440369225840771416724539882922975076089904921425625310292629221930346787793504082440312228360935195996979566858061350229843258500378412211457037005591029327881522986629224832572972245394679369037249589075061423958958287902580952600258435914821082396861225768725914918300481799174953928505543228222638656713875223373557768321372290115251890340114269149882687643375760658110204885450707031239630447018876910777868110351398669463705011080590417154298342254477253676794497895294704619636640824096348132407617854137902488899782912650066629726376343193054266001698906687353720851004013100805528935892623101761578045332138037617513749399918272099638265108988209391501322417456257131958617604030410782469161129794071578259102397690711993437779683010037700321173341046544611170071201752627280227934139858656152044569939698405949048218950745686490551533006404860480334257140648477611404799371202606115432689539091129409583488957889260411591027495767157901290878292877473530781058443660002723197823444941675065771303422542646868702412973287837242860102336358006048120923712941513089239598366297812283380912250973708709488363049438346020866483417504956598607032226091758263463633439691675613661766842752580773830519745792355909094119336571728818044964906286274688689234668092547286525225693668495634219325914463254829441568968359793263268925170868158023933713585578848381961004771721138824869674450217249462645947727216861130876000022403816894817372464384865465178736765126298174412152062343019836015299303422202885179298273764359815242473694182814235490955580928183150718849426294300632040981030279205577818839186852354828665310049519329064357772240318532022895800377752898941782842730607085197877918793510056431690977540896745274287073566672789425966827324636251083082013876958350767439019890124286573143257869622844054110214547068055800428282518967710533072679423001002929708653791996691981979102988227443970030330961479122256045258309862468193898485336133095062946874422553816602374183446534405145155180681474383528201563283764197227983039538100660173096533973670763694230119505199323397345696262584658184676072962519754766075472645613370468334047222644560240108735115028898530299522431403025063675863973422210987845118482367996642621166182650461234668033221647740567187373457598131637633083058492578682882274616409437933842154734338818485294954524992024712873729381157648870807013572440418849537074425897137027413002829007479878063080755805982683777977846191122003308435869039285301636611105779749527783778409919813840431245068011170714933870992519905406429447137476495620311777497751107496805929762840654702264501631407442082067361519188830021210644804068682108218452975911154446350437166578855083037654208301660098796048403147598130567507013677739223675586600413191078650221077717099303600164972896116584384399326894928000397092631766344745145326490496313553788084825156801481005592196216032403565941758564780888168904353224565872188292793272892410667896529476123029825056487808242053197467315602645090351026758766228371345362812650420783371678377239314062211371382775303617800152327371302699012510193586866999734649188)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [295005056259649692946293826,28558900509164714133658722028545275,295005055827169988300137778,18883459288984909420549698490449834044801662837120800112403773,265991426019929860462765375,295005647204031172940555586,1509915000681520594814484333016092768148367358699437202958028976055688,151133585647605209122006488,28271238217436240190225536506297284894524877438531123131007062236702336492,941271190245829443887960649038340148837898615313864336996950005762607510683018734,310711646533026045555107311,1034542146620925431102450772753627457840639]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2002249183734970308237010209897310042742993044306058201454305545630267760847146667056997535753648797617960065872201689519883936805735537045501389124749686183885357336856380440489604212965920690746912057970860959338236081911664460228259853595304481802965093405876361145485923768187770204691722185633073747400184689961122206844224800548236157642017657477531772151298743839617358908443846861269060322404798833615010239851597675009202583132853429224097364442617194189050866923409600541142939595276012687788273602512205556818458923881976687785922613946722512689104858451308107084872500862721965739718436500722488375369142459615740113170768696962253502933254506340900220154577765510890769620321408704404896496601798898548788918874943887283449578157748544717753347696800166644214567882434303512555426044990600488398162145196234100797075691302502664009531682402891259755730132729926017744438450397284907583253168985827184234348592896757194417140231818082460121415100023437582651009763632004097295733119708932618907445315307660419740749450422707593173576255633649349408627653567251195336945192794241791371534657733251353689919317827344790688592112928063219257008633013542633073661465252899998066834372554668973235096468812121484654538986687867837125569974411252683524242754903247919084976475037451704409264192917811726489196377809186440931662996095339958626895575978781391544220004717782940073383295118477019909286718170869511821323711711786374413033934207339012055011565624488389149292144942901186802777151710317059040709444237077561251816737286641136301389827098084463296661095615027241607843243065493460612903950516572900981993854715738996878636630059163803648282154040594335965739160783830880293642933174993313892532612578123109598073469049860405938936110756445499883352227214306654834668154202366875797983839833487041610047358547879312902229850182620481839737180627667349235708383391607784054919922850947334155226531039030044059140047652768875981943917883837433900236253937090793326772453903886352903206279600914088467627841270304943755103976504207513010686718828137187079046901697347367084595223368869012147436505491442024076820291813747643917840389446913561368840686420137423627363076178190712411412035915022465873227556099553273234901245696786577663123315117805662620639279220377597545804674042294010640784952980956749941971940092226615775125762371310123172818564991497263316472819747343701280180003748483337826195285510474712913090287841883704556151375234214013164427580928364152279538344794699245166915223482816142417159359828179597041777368435422191562324667794183164808022333376268915773098506550842622379717796526820957722977529135656620373020861739460985431274851931166918910342464982565017614865976420810258766796714472446623983122034097672220095449518305791988808891303994173517018623681759652157483798394077990562929666422748013726588125184172389176624818428080)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [11419310086427900960708397233456391291155572244,295010370146974807775405627,1119215073272769220422869870146,1624356272192570948028753012364,1197938168783646907933009994968733811631924,525619979151222,18599235318813125455797792127129466559501854620,18883581930533084611101467944776208928394064320349345335633821,3763491271455138766296455210913,5709606068477116854269821020122026542386276260,28640030157249989430477396732700584,23123214749892438353622262155470769,1725642293650765386598867757321220365697082176439540062486962798487492,295010369642523277441132486,115802691586967179356779992284762733822244931756346320144947322837923916834811,309521022099574049157310461,766336932470757415638998591308469726417028223238629375]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 18452797007533580099872812006061096476071610590424700702163483362161838596586137181572736496043003591040081951419650742533557808951863534839629636676058320314708482561561842176910018540273584753973840198970982894189855998340636135261956836295452931704646237203062311130175440698546480263451631923072533534921590223875290812125868380104937315581370485388760891515285277800973645807277335897052859903658040295708083122576029085583599228666215217230175335206236877516145393975157447842696252832986689340823340684478466274607265289476276421766673164899427632893332265643575575974207282017747865081178193078278032738915637980543507714023351195336826176893955646341461609963338050614058414403852324978864694014384595085882618698878590997618641374021680103351551969022876033160136459867194709021373955882958218089681610300323825303519659434224951435120509077823820382933667168561829673045684676566241974188118360566787803296293507627927900552008057921662935330124640924406123138610251616200673041446872293826475623259685529530135757374710154537801342832481688734374464159717586923307556255899427852968739514439354932470159266731332575831713380252539078417277180675016148694652069067834513156144138094877266380401368843392892218026138847597850361981531153235294689194322197486598540474172182988500689940624282295444542248689149314476253714110041593628406322029132048117990664176942675177623508973311335728988305522907403879192663503586873903681279354111005154449299411693569926626954159035544076658359669334807676915079638342642649707802655229445867724163901093172387802739034834394198981643792074488271007819603443877522652686264375685438373970298801936062016453206827988061511973163113580881137360554377011778363418655039940234621148659329822857971687427561777360229301158051579660427378172559821569342401503132935505279727237403822538317177041662353498199222938568236878922313503538157634996696511910461193439392475306747601326401344808593572068449772269779209029422604016802057588040030540946432766460086435530866065705314435501679588640190685815097775768005288775576977130844017116632947890646950246216404217522500851447425451098732167514538846463572309566548224642951550020803707118927064438438591217717979896622060221974279252765101594001285924507469981657205965246942304263905511658429838035259635778855587436341149053413814090536518421284729235724659322451499724522757399269480166261678674901944152427856325888838074888538824432344321939636793241130651579568226851317351710678185328022343662897583715608918745804069697843694186408046291893000223110316024076329016960516803238848901458698929227269701863539343203052960016269859510560643090192098454391236708594615908845110696872849225505174899014356403791407704531199405423989522221769909642290993281409539547553483333241534061628809547533065907535084127051813806707268451863981119470173882860829915346042018481893005691578)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [1023752678069262953091712638919869113761934693846804821,2305109776487415700750695291892398227558141661078897191392,207352859784127816574359550613431418806619551517352109065808013793,227305209928726561501768163,233954513050305500992686888150098700772,766339124901466868588392775318193963512992051969944038,295005056475738919154772456,36012007784290412423658,19285561655855262833433611205255178794832890278932849931479532,196317581409062662151051428075278331040762697845904081913449438419158548244986,19797771156016109693227671639190012,10142403245063541481637808589171199]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 128030249276789425670045192162399361138656009292963876354036846480267234429674344887749002102671218193850412311718808325793753512991662309338844837340172485748935196249824988997518773991665626675164375554344029526316630849687850090378557170031126387468707201167651088468093479152101577023306049334442252825712177598367694490258190938849885263428526913744355922048144783573610258669021750119669597268754981648488594774905925184195648144952315291082618677762688248168955514951654244743013716201845876699757676591667600617222813249246841400332582154614193748280053266218539809072904698962692215498742977632094113750287538894139893139794412790129016449695395281616770540588752163940360924840507401383316204253437184204298390063205604538201991724746698096497639524823686083159132599642885278660307711624482973124071895046742218982928043847407664153647609186237662942764454605485641107455160538848537306910163399242155215864417717249922377185395912834448403151068819666326087538931276096904769287569721070186922153444654403752925706611872258300153794319166378884843925002317200170315530434205548800360216918724814229711842057679425108073592199647624572791340029815527233488118812159624359170666269340454907832540507537904371151153607850577916282356887921639152367550943518968713812333188061175957395442871863582964091697161613872768333292472582058387341267711085833151675068905314648194338797652797193176886147698714372450417073950721142580692379673323422849408223224912366616920173630137123230030094595488577381773774802961632817899158486871433761987893536975506274128704622647313194628170073803643048893897610155543628740509551887057560881013963586111178134950195110496741754441817129894050324897198827530071975164792742279542861258355395503025525190940714706100573234697636890828745633648499392855266211447126626599094694214645937644253207253210885814663480345667707867932560712940618528454300254107751767495515208519150700670478691996813222159287112250424374540256081689161161725196094857219700077837520510859587532317203141573193724606630794380935357310938611271931401745306783463171159134882649534282990096101805792091305027166886114613964449372167316512807292955170868685479004201600603502555573097710918061822877079846149136174559176083408790890327423967926998243463476256232735078042452440691323219531254136695125049969858107393290678760194413886400601646502350376214012686830819254786684604744533698334049553960397561712911869475916996964839083009852814887996458818864930965961743505645564733946364595065581019218263164272549644551947494135433322861897537214294329820992347046882298030309904135504895072467249251393738647439532634404892822973624280823426752913689999442485423107746363773282027699582004769659367582134439052570653683465287525593404584174440858343483180836113757147216720871341484935428928975751767095272908336158597789579489149996422000098644)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [101557443125555262396721696,2297877871588480788506247719458,2297877869817215028660267412004,29856974723799454220604462452894362,295012731402225464567687836,2416724952244666249195367852705,2270526135761755632660531070170253995207340,295010368489570968790264510,80753585925523058083158306996005424134010661006048,17525943133832163980566098675788557,302797145790146076363958831833296314228751114051213198933685857078,2198847497065253061516075756343,1267796895159029499184875367316,1608234531528765464694085431783492415843774723047976918599884331347567638734859199,302797145839215865225199812192528230562935037403255404342041275349,10225780077765292870773821928246253177446303264330259524571,22728766788543378648029,7359970121472647527230670983669873502926072802,998211293367605774202518326798960135603866362209836428157316649817803701804808272093967969256,85080734133484514815473901388221541355,14814406715371320237307802399883265398596718655164386959191814585085426055059465595903]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 66169233073672441312960848313923260975773810358470924157546710642096355434233843656614919426736979085274666379684836178670389310208036178339534348263761437975243663825690763870635359708360708413293054132399552781156935723596604144088905778843183510589513334068484116272661423382790625022112028968286281569215668223602429472005878716035506394186135242550305295339283873500314426377590449862721904125182891928640061668751805206321660229816570385331084373841117445837029684571356187625346025131446916362004328997062430810529487435339474827346688264191080055034004534698489659904914128057416235018081517754054165137566372441924821355784542188909772580405717743863603379096260456227992512257283022889823299215395362177173493777596873964678829755825790161752235105551092109561406770695689415594668039697823950669758848393438023297119409123938822433313940320001450851427839130296677977567565065439471715458964513877272069941107108270130612432717347809606731502512631115590476391216914487430529107659288804764806574970588193982935899038099227453433036459861217770085310769027892467544928477220950347984596130672662441181970765739599566128813008708139233060987688448198604940649441808557932218331752966660253926185728865619113184805535951735629484946947602861265273249375576902103321634659526203978699066543334240386099516744432789985717678187157157761081035547738170665923076625601470431609390246897484337918470415414312183730939130675655708613599587567953368816922283435363740075222620679098671618023402077401321932364420702585086124432081373461144237166452738030513155852389876595042467103983064632043908672338216655544919714980548455878669223532170773901804245102873350307828702270759169833004144912675367451019000920360118380702309768148120548691283809765622606854128276598373788613170760286846655091057674107172604400104721954442643273434455142668197222527357306774738877617490923606377004045528020493602913560779417172057006883101574363464616574160032429833878385548637478795746901330068762260810968587643434620501629479968266640345807028291811247366936792719025988481181169064126133657255486953006886104255699817759789574014030330975804085621041310601920875302078882802852772414966282996025944876764526876486186089273557844803295705965549921902299125562815155035588329779309262596070922657634734758175255585407588567139708252112530638741170970041242885311124705039130897208920891815929337811785127873665085980418650265683368952423198871897416239852588680871704024229460179672521798173931223206301885971132491473277334425477823887494907447563190871785194486449688625072675292648439576826866852659571972555828386504915789833915542481428651505312851260936288374968762077476937895458571687817435988878115823377325533814990212004137125447693899061792511098959519493105103002742312209630909583938328409919508274410294851742887638961429161512035246704728254429922926835576585809082)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [302791722006390896666068749099101279042379300242757659798613945388,36962542210709363460918896791735161730173922748397852916083839,3289273126218240842783636989460868306762461758990213179113281746529411,2416686261009979848927722761348,3289273126218240821828991888819714991287579548712326314041434928475271,1802643815333760995982571465928,24307243029193715333272931330041711345817967752049364215950814,207357881514585914780211599604201901273936357196507772267821952483,24307292113953468685482601975737646111638126676709485897215460,205712376908179951907796925620175851396555434166286180762979036652,1808323262172573096553543992563235985601486706852426894549572436495602011798138359,205712376908206892498228664819118559020919309769329008395509984766,2357321966607877864017047743999]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 40346302541664744078913496613214936249084558946975816106130685076525639467945865834879710800615257830468813881868281680621331560020481771883675641401210432473123395602788027130999225787300476438767243170440106361511016039439703953377120040510034103979445199382723166768261096849717482511393896564982019309348308857213449583739185816431106758969229861355287046737798715549196050175265235569606511181680753328615117944595689145509262612053604254531459741101392933306433856049681961817769532459502637754382446791772748611745712406233991240876736971711317111000209318882074817785638906845659408510564992215781266647774739858852941214535670251684680301206160004751768448850371328648417668009334498714508713959772413500862755185013704086436053291223796962213440607097872704451299522613667417756131540775787615960632581666837800354344717584816673977687485649311949671855192568227414548029047619130142923390888892134967278474818076318914356442302045514577637156207218735424757741515617195668032777540785369539562970882372828197264389790351800328538814065503013431197926401257077033114317617595314395883089652831443873711698209747364488148499572952977914158592101485255936489696791803994668513340426546639187344508232941078640080048516702618697124091858161110071799356362615404089910330916781458918595741851492130460335911875146755507780924392178276999375291214034971801243557106285795295654480119515458491803203981459379439628910783184830165782433230758066983304859047006504895723079898631254895615721280702617207303406860107037665759823708501553354280483505615153102687534537925472613854376700262010708849777750734225529556238192125311443214079255677981873433757583471791925896884098750986999331254225554656885454259505097230736836345178755871737365799397466044046920010533383477810293328148586708649526503998876321874833599830246970570748944682067293847149775258778257504641507905570271066006805858317994103836422633386425791871626230504148622152838165572891619568385681192884575838531140086330847736199722555719242569185672322319014462473178221821958911637828483190022026721552484999271999430581741261252289313084532182759405628498976851718924816635953313670292812255072734810804359755278938445417737770353815889346076250683858043870838489697648195851756120317648412248801326605780103901430716315596948368650698312097695592034906395005855355160233832897469629987446111595106247454220241262950014181413713163097074498452630177404834247878788038941688686614789476879928226132431096361905606858178228583256607128248039126234075919734426232739121295754110764483541666004190725295455520636651917024640585021178055919584626739063219290124132911481781731571958399768918749130300137195574715330178145828632308259251016445504277042615750552328070227835626486291796646665249568165731388480394641081309643714290466647280214432)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [20771544752475597644929734483832566,2967192752587123453768667888421872163253891393617704152823,20771604043019327310904456864001787,766336932425644076751192572701981812299770163114962700,2354194536240767910425329077561748489806395744744263282447,2305109776487415717092224677819383663508163662528297201427,37546767388855499855572437362976069746799029457543081178679790489173126934,2979432863877149266184247612646043679334535370386391101496680700342042,13738620298053406123488049383899975463304064798,1904769032765925304130715772879804785708079585771275843212597802563346414363111213,421286128554371450947536505928902737243002958725406988588363706162,2354194538799243291188892957215294139743095137783762808627,199936415535504599737436162150652369354731488448235038271762908426312664379190,43390417065222691700856882714944188851723200246154651878190904,5709606065818417434152527358129750628193300284,162180744597126237475716571027415822145,115805893997278674004902393093136186825627566567492962720546121308770415046468,294996496465969952686632774,113090691810923703699577723415620432417243290634440212315535234161301484891978,250566617455508897958688523288610402129,249912469606897050685832703600873992020,14136461674526597218260994521883620763278544611142945529110998826226970453,128620351630573748646313157450943194881916740071254,279811905220483191107787495941193789275,696962762638974782829834663941941425139550,1922069673816751654424236044040560577015652,25962752060549764262578405214056294,16414524613588091734369472552072554695304441707,25962752021863400093065536189558636,5709649619966973383409341969397971971543658354,115805893997270444673820040805440675398316829591139438674931440759181018296265,295005056259504555800031178,17709919260231445802957,1185826799684142083048847039747254861100173848029297676791309430954711378053722106,2157001440928145254695733255746814119756763463102535832408500482502655]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 5415730108978203435360072118919812306910011545286534023881270329502813468040934987450456830856150178305620515667823023596643118253616253890570724100706257035831922280455354117302115940827656477690131021921815398489020222268512996274068176452453394580891430232014216978268396842583086082926728079497418757840284789217912816899493949225574962793613482570656130783207272610833201924648968445996570317515679434020055013614577882462439445673893860338087638264402768332940011720062528139007639515187958427693671324337315493159170095102146423937649427147963558810479081907201850499663849723169545129281640098595096679047781464482003482190415124030000065298599338691742761659750750468782623379061346739477774789276131246191304209007920939546381705597917376737417730734606117275263553176969609134419794034929538865937635431907299954794746399808825024387355656539067177246989408396464631274431366703019743499689013665059716538181186952518584116969427512888306809401467027383372205545522490599557810332057837578391277346998066537342939862786374093143588550208717356220110752286073656115427534305188996074434151463003694450845542958385986868913928725776929096404792231206152246345265995040176448628037550905923917904776188625959211538488542237732283757874701949647732030070515925782816013992716804441110214608793883510796372166276619698991468940441961451699490592715508690172165986360425459730766921970780945755509876527910085179690301171425974902199939315202781823894045684806837922983271161028286516420576140225335458931412331621363321098013221669646858032999035707071510525900160000265004065454932474644545520294172007306481333680925718413527502806110565883909367361402693415798850271229558964290712247790335305387432189515191811794281138344292095895177554153210376886017455918667955074705402033905817195063830206759772523071334182027249393677242539961296316664564678564516519312831016805124077037084365013262023535349079200109259061935556238623979547614056883571276203200246184653974540451483710586198878594960118897128619451888689415113803956264491523678698485321661712616711932442448665809298397437221528615849649863351480477649131131249811567094391699148277274383335479627900698723264526480050682967896536963085957847070235570507638682196882764785477009189129245041640533645323499590568387629227834600928321900181879128775723661105075334649592181796118001740924229042056351649915329832544477717101859076462362745403484372971603041097054246086234509415734931416623479141401498095551177910759714618729186764413723265053418928456914920379972102987366339757303463871796176940950916270054286723343777952963985184958299315197844657396470786017241510775608706774683654115327195024111639616054699538595813354316554635138847400928976800322719968198710657968673579467468584366840450846407219007114242836947013923191846595584539843169162686300285460040144031405006411805)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [27156273680174317989991,426765720950691656703996109,18883655490319046173766669145433512142025952182198182464352524,1248264169649083602389382559600371226459350505971937629,213351479155282403686107757792408138082,210649694049165696606307099275728987195851618855180110697886544281,19285561640884370722204295803385843627285068229425565236621723,19959119231592906590105282896884130,210648689712888034737384885549421273969225042478308996452364480933,14136043775604188196210253680686941883247071519028147770450652702798148084,50222797404247860454018508307640110341693499631978520364249593,27609964820027136708938452942901136857562486228108795620285778147175625215]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 66971027300714300073537409093601891699534286771346994793824784229813155075849699391478880514440340406532544349991834514168274102572048747445637622897374747160371557808527339800080497229724238213976354015228169659639567011715077785011989744826102885468459055337852071318740168017782572543429725614348204744827294202428670151125539567756514870440246727264528999785020429649042587320673170512523596312107019450375049980836532098268538177207887561039968328334728666462737954034845889170340703450146829004737400842116965714765359463925646558397158369396784998804151899126206205460916294701386872354958681457776878418084787630758602099789519174400392008907307092386057540254306060958342644804460802165923253083269898631160506047999969006216964702286515902704311512309654404565771859680363824272464802223405676565272816878734721341751691999922406736535162135004821615954540947541648667887532077481176060705136177949448251332771821727647771725242953044751777961587108694679509578054513605484914235530312127561798302303467470266460960374734779147302175318565560007796650852919562985621838495971920335392977825427682506366290100293516617968638930020110096138110041723698082821089154237545684228948569672496116571447558505506622660628189670133164871439595519926162697747116980890726530310701196270767176102421883375483056308652547668122780820985606133186100447074827261538098356554944310812930979142515505491238225073033725606138481885049017978805105256063335992767279565487009575633057258759500049187876438391576600899020073735135350667075352951299770905934466695247736340005942132535084275895200109979391075279821378773160875975179185351543358834334671560590657585948801103796266841773342338560797237596606833123059553665609684407973092781270592139518120490867120859997723794751752655635890806622615499627124200287662143961025167343451116744896011912981695661709319952168793598241548430417678323310868002082851244675495992294944549187096682247936881694380643762517650218081240919987399762805998013254282535603462082023607031760829125695121242323783940972254830590098617175568634106988027812603326885338964329542036957427563338038824862875924727198770251833393193254277042152752331498197896104817701993469729594943379186760599692217224899784603810067163457289793017161918068350478487095601285771936043905816366046949120101196897588661659318012842505127223196213653324283782835296141414341117286927790651591894419408493728947301506679909322515815652276609056154041333004946516303448147801862409427354501338707127490056935578047106776191945113049058216602619263556752886711611378461212081966297980792165292157102695467709080587672557464294337532941538750759806009224028004849453286894190971294238017798478036451420131401721814764230181938678540381551635309974902753373245763055265335738221210008797190445067684410769220504101965179121205799093615236888038736266993639627899953570496489)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [2159119771468162565584593777171,2305109776487415700750695291892397018632304032051213005442,17606716251562299090001936396481191,36011359208764097852072,166171350073457306536847184107223806783,25713313835884379288855148751100975742324502304366781444289452,210649694686728744052160630559968031290921816391293693719763645424,210649694098250456359659308950362772865203089881697870801260409854,1951144635499695254387732280319]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 8657572156097314620249967733945281977587902375843903230332091015949651654024186823924200296912392809529295848885244123178558777763242418490717520922718177806683589996819580010764756225097047313384724622685315128831379800145235057895403985217040577800357651506526649554300596460027784860989373762351538265142617971533126906293877320679588935475130476732040099123587894430130491244464165002650069903753948021259224657209760754386190529878210334688231069457815374006783949138622767661013205216989788674285757479591870727319847169978279950786050879728760503008015434587385841269257149363360599586362816133559609201458497658992032241763024194407932805206683896891534638150095149130871543554978841611871875671720537503084011375043218128574783757112728730465805160236709471012082046760439970088614530448184920893010251869580028964270563869999688114146810199640980974411695502886165245454212319894717624739833858982612445954664994708690836034415681425120718318538040566317283915513876721169156427834113141440929751172123302383493918373443156955738087405419456764868198976279268423274408277853971156373526288310193935575471124317413321199012282804142031683451788370721014965075942326970619581226964366647602566393121933183749656659031568301069480096355523897262974143045198492352319836702809394677844078466383274652145406023644364816488792220212017032642678149648916863961982234822814962048944897595072567279251737209748191147513388552078848004942210089262898045593483853666022016079038602688260569565667314454912280018814171192118100277142061531258437789842447924853470791635785201432478563028266289498875976997389943913478562214569630896379252876580449850070202727125187348875586878154191676750210341333680832087338841054852895600460046387950654675397244369421888009859779797252633746680027712466739201031982989142828759377836378375599740574966441315643976649477712444890115771894694175707583560541712964057436250315042535767285300916049058091233278112358386595431534417945829548977746375887941019045806698916375745304264082522526823294438078130272000291836021773837134669306452248674450626691957335162986291934717284656245204299493301000087256805853753647521965566085259658489725142223607962873801142340445534893732434551440741609132079796628546147665855957715922010504056199463971260612569286286471009975352723646459194250366271924922544801614886840374045427649515789759564679116108657625257041550045420409006832148962253188594076865483117595617174391550368134921020875369223490038188019471679488656450640801877862018346791715728317262765351167904241962165199904012428042796508395270803034527987148871749672827182033030903195156711748074529848347356242705644378623239963301982721063577336213862540413161681357266568103276939726791375924466087587902970133449259469163616151396583616631543244954728736315556494460965472976676)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [281385470762623986908043858873583620438500480573928926,281385470762623986908043858873583325272580902711621087,362206146556045343477620591848373066749392750471443936,287377262724703114065591928413299376143009004271072737,281385470762623988902859457741623982307775595797444066,281385470762623986908043858876001914799587507952580068,579242714889139802600068074305779832904938245523269524430690350569,205706953320659038363009397493393165073687553297584576725684221423,25110712069287257935526912967040996764972195286783813908329978,295005056259504555800557051,91515064939146477669919389584115123159239859096703319257825044413712902935683807022577151]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 512 s50 29696 (Replay.Compact.unpack 512 29696 1334675826648580484637563751884934388894002166077441846749374792105728652429355843819442648136647465530060623494605418027229240313505840887224761839280935125827327595602034503036325211004030283499510098446529736238353068905229318721524724744046320031798461685297775672881407107999665904413624484202541409486348850008519924479136270845847043698646983552752925419735348661011996294912504472356310497171826467129695737978371440445248243731132844412489403619686883615197261934067698846716805092422069780514247925592974610386623850020611087843045722861973949800287037119252590532403838905690322836038349748046956622695928557925026059832852371929819313732926103348433509134920169215996556607606713003066583732375596386665918914145338181203392176456345441696040461017381566020560981490644440815349489317187695363784828839324305286996230209321694444318093221036739358893480238386392327975319953527793268080488342796201088229586102481432898793945269749254325314019509170649883452224909301998659862381258182899228497255176047682660563128867820672593988923906931982685680845723816751223965148983058605126756210113255481164886755749094105380528045996802893760063710334258935278708484121392055057513898215060403455845332925459346122049962014168059901989439819820673531672506014560135827459324020381354838917215033279274078968059426070789088649096044047671873879269002849255677370116503555575196493913518369108320045338304864662254841423650983090349226826803075811638153741422872697934432735215793003576364600693484423942330763789721936552269630113329299761097345618921630422563368511925090888797856772102873159971840148662191680972248568526071152436438601865979543034796375519849600663683673051413479637036061015990256442987291042568214610152818783949287774498192606107325048021810921988436086983946674193841628479945706948325019252842207366650633164898019525723423687185412924533628546832603810088573430388287815115600134548675106788335580075816426566738315167928562008845775172463182828738550739110433952950786919633217995884227198507307951918731633392566013045578393797991369643665395521178739074669689766838357388928460296039934493125018139637648564569807466995233549855884187668636643109645955685062414513623838589586391890215370464532930886401809206474042463227542154160605788880643970186645755357672050618186690518017718824956748387362784503127448459292878968920116992995454054339144203410322353642993663774795322253699215164888398136534985356659664670021060106374735997804435997599858132008747720575644842082555177591995975099847709821316213723512818606768421960211461029127612162893649003220611904429659946306843409518727779509086105902201267635571476429812701082417958038655887640854480517421475661814266882087138328979877352465896628959882967990538791629787403549053952684270296300843974675868895652514839337777707605)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
def a51 : List Nat := [374178767969060100183545177997984857246414149863503720,733357410359502801361282762486338572157056131625285482,2305133726845586691133627172624175368668757438375552776181,70908446330668480788472832598764130936854980609593409714419711]
def s52 := carry s51 a51
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok51 : fits (run 512 s51 30208 (Replay.Compact.unpack 512 30208 34405616368367942653154969827476523335901022000232537652085075541069861671411138736112093325599674224271552528773640182529896735432676524106853766894588687615068156795842331055425937295850448344198598436554655891673733624120633859384473539500399721671267329119502883746526027071681218573376667643186039565582406491526536617269515285150278826262624664828820140625923884419957520432945458121664098403624391746814063497252962037866566587180252630717645244648279259376795715157471000187120091219091374597769223065721007588841586099166290349706181402326148796926539875328503754560269601607253132060649447512081308535566048052903913849821582338369869925835037271455998967310594130188663459797168284136275412742779779504170227771739160742660217510891299478360298597817219803822731638022249071439947209874440237394633054586102902587982022446913912227611978240783025559264026507248573813511491174156848104553380637684381711731680325106087251537881963490565005002060673831361435797777134911702743987094346647893561324073338920720579876020158140123929220613816379381087790579426168815671583956169203065802425324364195713658497135643160573619506016441083887685250363873823670771251003261047257948830712693215952759128691956455215835122459117573452954125343035726618648739657175270360606617742800085971184026375272284899788604861665793696276253930252810643799473696959089410586002928071816227509530779948130890902348233452697386276206426309304180853849869570535458804985262165875558050995818111605793649266487550194255358768864032283299568538349514547919676366872769606903257295529467618657681316284296619310063414558488322374811076295863135189979419700884492064132565013512474903456214760727111603874848966875033480018889480547376587013688021300185625485565998735385600192066493635713686166852323071442603422757370886137069731166122250444304045871425742425581426826901761531981033534282894509817861169561355874024530195863643756658902084665977744602718381395361562935239309980485190729793876538605035147493514411443537022562523849882701215221256146344669176722121371464138788970274813592664741554122071332309431948601570714964634906617488755603656428579901580473885328930683381419772510259718592233973193772482344727867846690365816754866068757547629303983327433642077660680711742334300199547632628892256868532759434975635808585291495246477914055835023001064627827656990840296623445900692529416000426432853224583863584271610505517170983138318583169595812198851755005559502387137567932867064944792670084084565642936283125764915246028749064915794651561523101346861689389060858375897222021413957477675926550123232926046931698456263185913314408661931776795685381442351981030282150628169635067197608268998595933389459220485814959844708969304801536784415364)) a51 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step51 {f : Nat → Bool} (h : Good f s51) : Good f s52 := splice h ok51
def a52 : List Nat := [34348812348953123401860822616404214495418861647954]
def s53 := carry s52 a52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok52 : fits (run 83 s52 30720 (Replay.Compact.unpack 83 30720 65930331394169298694586209594112704258746890110473460164851018596262138648032639170518953801913185585504457147048556538182459675443662264401868807002609201120883431808845874878517232994663520579277412696492433968403407348051022682537188828382960999464243717241915024316348487969853843263373377457890066414509427780753989378467530202307205716380847881828824923731302110058656280026822318596539319131404797982617352376521302688305885318643739721280076862)) a52 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step52 {f : Nat → Bool} (h : Good f s52) : Good f s53 := splice h ok52
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 19807645137881054843381235728 := by
  have h := step52 (step51 (step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))))) 30802
  rw [show get s53 30802 = 19807645137881054843381235728 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  have choices : ∀ i : Nat, (19807645137881054843381235728 : Nat).testBit i → i=4 ∨ i=14 ∨ i=18 ∨ i=26 ∨ i=31 ∨ i=41 ∨ i=46 ∨ i=58 ∨ i=63 ∨ i=65 ∨ i=79 ∨ i=94 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (19807645137881054843381235728 : Nat) < 2^k := lt_of_lt_of_le (show (19807645137881054843381235728 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (19807645137881054843381235728 : Nat).testBit i.val → i.val=4 ∨ i.val=14 ∨ i.val=18 ∨ i.val=26 ∨ i.val=31 ∨ i.val=41 ∨ i.val=46 ∨ i.val=58 ∨ i.val=63 ∨ i.val=65 ∨ i.val=79 ∨ i.val=94 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7,bit8,bit9,bit10,bit11] at ok
