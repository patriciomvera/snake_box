import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
def a0 : List Nat := [39464374272,28589718409218,46181904453635,81366276542468,151735020720133,81367350284294,151736094461959,81369497767944,151738241945609,151742536912906,310099059052555,327691245096972,362875617185805,433244361363470,327692318838799,362876690927632,433245435105297,362878838411282,433247582588947,433251877556244,332092513292309,340888606314518,393665164447767,464033908625432,340889143185433,393665701318682,464034445496347,393666775060508,464035519238173,46981746718,62014132255,49129426976,62014328865,389272487235619,406864673280036,371679226531877,512417789546534,406866820894759,389272486318120,512419937161257,406864672362538,512422084644907,512417788629036,389274098044973,420060960624686,389274097127471,525614076891184,420060423622705,384874976874546,525613539889203,420060422705204,525617834987573,525613538971702,138553767727159,420063108370488,406868430917689,402469310664762,420062570451003,543207872761916,55572860990,63089053759,58794152000,63089119297,63089512514,459650896138308,486040249208901,521224621297734,459650894303303,486039175204936,521223547293769,450852653797450,521227842523211,486039173369932,521223545458765,208928418009166,459651433074767,490438295785552,525622667874385,459651431239762,490437758652499,525622130741332,455251237245013,525626425970774,490437756817495,525622128906328,208931637792857,490441517404250,552014168559707,486042931925084,490440978436189,230925093015646,525629111111775,512434433658976,525628573192289,543220759236706,525630184984675,521231601340516,521231599505509,525629647851622,31947657319,33021399144,31409672297,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,22281818227,3664450022650534889795930886260,66311590005,67385331830,65774129271,65773604984,65772556409,67385397370,66311000187,66310475900,66309427325,67384742014,67384217727,67383169152,60941766785,60940718210,56645750915,302267762492004626020765828,274910391472261,266113224183942,266113223659655,266113222611080,274909317206153,274909316681866,274909315633291,257312835670156,257312834621581,257308539654286,556419732115599,547622564827280,547622564302993,547622563254418,556418657849491,556418657325204,556418656276629,538822176313494,538822175264919,538817880297624,279308438048921,266113760596122,266113759547547,279307900129436,560817778692253,547623101763742,547623101239455,547623100190880,560817241297057,560817240772770,560817239724195,543220759761060,543216463745189,279309511921830,274910928015527,274910926442664,279308974002345,279308972953770,560818852565163,556420268658860,556420268134573,556420267085998,560818315169967,560818314645680,560818313597105,3723878398533908750322635641011,295011697808224143180173500,398064284766402,398065358508232,468440545136846,468433028944084,130083280804198016664320581103066182614669075943652,3763492480381300689685440237797,16950504684325989337030410764894259761806741736,27585315141255268490995351576252649,36011917996005155180781,28883389355891336869634975299932398,345287726633204,30830778016307463190435649757548794,111413072123,102286266620,3773396000105323967916475683069,36750057930947762262273,113023029506,102285611267,99063206150,468434102685964,111950074125,102285480206,3496097431895766654288593293583,111412810001,3773395998924552176819246731538,696981374102783361978077160749058582122771,101212262677,3733781917667420008022474756374,236619865813851644096680911161841193242,32470161148251430588700,295005647095979992025796893,39191744802,297431763849446150641553699,2416739461273719718727813075236,101210689829,2828570663971066150,101211738408,3733781915305948501027127824681,3477198968457204010,20284875877634163164006128634532144,3763492480381300689685441286449,110875087154,94768959795,3763492480381300689674971222324,409051883999541,30506011840789485334709264214954295,30506972598331164416485742591906108,3909597323735077181,111412285758,3773395996563080669823899799871,696982703574168056091517481936670884892995,159525534553754731898718516881628860742,1911606726309908463647973577032,3458977827935523145,4179440331810156906986159477071,309521907741522755330183504,2466237714718169757560147808593,2972668251002507603,257530126738967899341623638,2468265072334999896,114097164633,2828570663970148698,379621450422038109478523231,295012731510465797989470560,295011255230437562432754017,2179001770368223919152820293987,295005647204097169408266596,30506011840789780536686226666983781,30506893365324092436534248543588715,30992789678531565498054730271527278,39195906418,24795162540335207420275,29517817253581004345716,29517817271173190390133,30107896891158669955446,30108185121534821667191,30108185147923100733816,3134852824983638394,3711348761659150716,3711348765417247102,31584104822205959606655,340930363831959589640278400,32173968282603196322177,32174472690159777059202,32174472690159508328835,26566410312165588341124,33650104160455031427461,33649960036470056161670,33650104151658132017543,33650104160454225039752,4143711926126645642,3351060798986621324,4215751927441756558,4215778316257694096,120960507810193,129756600832402,402469848453523,411265941475732,398071264022933,411266478346646,402469310534039,411265403556248,27452034198080779260313,33650680691584670011802,31289353326164871090587,33650536567599693697436,33650680691583862575517,48110946184425621393823,48110946202019418050977,3855534333513404835,4143764709665116581,4143782303461773735,48701314078768254816681,4215848693592887723,191337842971052,472847183614381,481643276636590,468448598135215,472846644646320,481642737668529,32174977212080062009778,508035851194803,516831944217012,516832481087925,4215875087778288055,4576127838426468793,20771713134087215073809799312282044,2047375332365407694500056957029581749096894,4486062474086584767,30992789678531565876379095108882880,2436561010782828160068721873350,3763488852275532137509664199111,128627398491811972173559147576616383868773358834121,295012731618618168333963722,2416739460830457272853517996492,2535609505025602480425011155406,2386981745581888718978416480723,27747505066844585657975389919941076,27747505070471363116819277444059605,4060585995976298829747195679190,19798018802064361204413032713818585,37635699906033354150363,20203696715578226576055978371224030,2416692306082340262381890441695,2466271564641497293737410826721,2466271564641623431916009689570,2466271564641497324523736404451,301058098604371898172445156,27747505070472248560534801005351397,301058541002038669656855015,2466271562427293443953771581932,3763492480381030438512956445166,459410703171527897864081904,393640733708786,3224852227480261108,2416744296976998177242364416501,547623098323446,4060598090105047969224826229239,3981650504696467960,2476113429001218344078231376378,251482546378110312668205563,113023685116,19797771191082042209908220989575679]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 69300443690457110952424781376285512895237844898348613443531924488128510390679960912946672875307014650827060242609560236377237108536502194382402279891214027466218843684909217964966129933661803351194846644232709710783431865376991085144629129413814257633306029122301482258672501532677914643933009110411734036816988249323868114399116325274564779845355643944306657057834792182723789097354744359668535593945783871957247065144338758237692211148038661193584844988304969997698613516549876152568639954718602756324427538027079173679394051766480693550548336595969605972513604191953500767767668696129416615545834106802577535056150916248279262049595737435308361709224635653754273699019871520860666409913626255154005342345473290886157183491533816087030207945399513049057629161420632944610305173406961927535294283945649316478050791813796084625036841461923575918766513789783208604647714431099525264208275112523448165669061233689553185420152472390414416868864558168505044737177610522104057830678672797406494831164864103337001599166884805995881698696675858989676685448629077542276118588906953450208824077967404225877767299279769207841447075062557930802292287526812453844457654195989988188789571545868735388166871028231169595014328633415111099827487588084939427908766142242345546709489089316261331989787536534845035688147191210758028362652380153361979153987915745619003561907646774419406200609670555066509116422076848861857526451912376045894337810362442704977727485175823278131514110270818739064056259946521992316337663705435875357379609226781413044565247911705664785447624466234151682671787844460544504005063140117606712449031210507902311947906558742894622271243879280530370495705502028641571414530665911542626220334776904879125567829395050360306615089005417044809513215151672892077174960811747624882787970383098237299961810647446735742578973207038918120118816726391227072570388574472047411471035621914606772262404264194744750502632932747416966535274680582462594175257662653791818395473062516461142925392936204441030063974994865110937292365617371669759881869035597656100182298183098703449417470511368350307308984077430846755631533837514126168107807737485052505178535404299202561032725168115652812760584860413592877220133043613036274884104621118128290829890776025769159744893906639737673610776437887295993263502696256496406521105299142247275382564241804160120278417666406352320590542493348885593288833391794553718660229004864391678465097339049747460123143604963647583018175821261616574271278494853567950248380937424994804150978493249048171000320475606136384151197545796872516597444343383638697046298443796080347403737187700869434244463988807365841775397979191831660747919449245969049662273306947939140679375819160512961253631695400434297066614764118947385765117805994026974498889497574240394952331925417270301476639550954727397949517683277099360745386230227426827020912301700928186217114201265296652731231332375519463166369594853882859957015531643693798036851221539635750881806100377589636061317908358749458536747775136987589394907657321245111614583431561750189086801725433445776239544043601284964817729244312254634091524460503921645979052252670700618144479528605410802585386836893610462714278019226684377432407552827486241376834681083749717130680171294878001021625082786980354160398090286248588304365342251248448912650157661883358158734068290721109718246545533708947941893514252238526960241360557600742241879334185804600851038868030059799793222726324101815435735613240847134673797319394578503284822834583550538549256034283649266540634502450445908731439069060280977034940772834381085077033744598052946775752448810675510335408238317157910560995624990899806787459568415944374438705936287455939651957697508682013515467402034936528747360469644774390122039974792306198319809563766263235106840619063207874432696383235961279803264805496705744683792502220867154000926484414874358158014586312215819942377525104702863641854202058948348582593728334696126965170039306630454388046044610544681033471720144460480105941744830186615670467497156786953841487103364449791181012349340937939213627762902292977924629751179535681330565833822210)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [2416716486811801317281138250240,36750256177291491480065,309522645467146318597034501,9087618921352024811394728581337609,23762234893601007637005,696982703574227489305465317472948042207761,1334067067910812081908337646999737256546868,3405101791461773877,4630230433353634358,297428516934245611226206775,295010370129103360006689337,309521907705489559727772219,110874169916,2535609509748563508814213517885,2337513710559841927693408277056,301054999245190919690523201,309522350427347328759075394,112487010883,114632462916,309517775202462680950510149,2535609512109710710468713058887,37783526058004213338697,114095854154,112486945355,3733781919438559667069225144909,169494257635361510844028435956245074511,2069153403604909313643881680776333404279376,33588908374265346747397268000870995,413467241823056553006797397,3773381491076774974126438879830,26612432974071876165585884099514973,101211869790,3535711512562530955135843832415,2416692303573204730794384953953,2535592584787088904005767172706,261155133526665655663465059,15879486429818457948230325112082577981896266342,95841587816,2535592583753909079911220318825,113021457002,309522350427347328489656939,3783299521305122741461758972524,3783298311640982981925326918253,111949288046,2047375332365407694500056957029581750145647,275167477691614204853775309866681635447,8609116764865172951459556796577227566078399102,167502200840368185860295686196086313601,2900663432448316035,37339615071783410504327,3477194569871135379,30992789678531565876407676505526946,28558900526089675608296530588996262,298635670749404501880967847,684580520377540029534235308286472778378109998415167842719939859275,20771653708129330552812377542398796,301055294393100497089925973,268413411711560619584590679,1916613864160979947011366254238134029816669,17525992690126003298043480203367265,302259202013680962824377187,10200951885170353466655925169245285144556356892646403380195,2525666087502454565111929017317,308312096280054001072411624,93181613401333134115239829275640202555552254432237,147559967137095173201442305608042386415,5983515176145553587961698303743831407216922363413180421113,1911588588438081488895001269243,33650194232446772450300,1328613909733387830807173509676222512239615]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 1460712519267008980906827824445832273209291078098404996630755081847747930052996632853071799248227749959405322314097998022539048475712099556666858834720082562899136267599309294336741566685151459225122976514578174155420406274566674033000979801607708690522469895151269933722988405180041920066152655549036742994446890639631227724013926263864270331058976468092537308921686264585397981137633863657065932064624870883594317154985846934897174282516406755307846711278896630575500096478655886373630886092127940914574240459595519514160729736467014465509474097737813797998305932372602638818162244590290160335805943549677339870469794525960505672519444748974745136515749720639325330300481759383243999262897988422482033205493801383569199536732932792124889591911362869195765814002935699698247387268038391124539932522473405247240973439418572715147733055712513980861489869962568719143515336259407687502816284712316067049512696260125963441128573447800745506176806396689710143625127273699755495520928796112943282240000232110639956881231790823284997578513801430662212545835927849390588306053490898595037346558365857230977114297389222701803550962575655588844615448599175179838727852092783840844544411081748001848459205931528371260705428065244268694950379382264879911772501186292189572746296661830809938883104296479653842749251706753487268609019490634235292121834836063836051401482456481929043684585286395733078680824323841282928071449556774737635584482036812490309025924531827969619735332853042576378615641553937247569364145345540174117494115633139811536026603880341933588714032728451971774780139873554790859190388552201730961478674264543782020553999397471746055930007259829770985778495696372940952051959690706305753814611539808902250868763634902762989234538248760267812170904345671759813867088722671112555819196970752038621112092401784997395513357133491590681887545360992821954720380091076809596346992415033998066199171006139590370993225150890558033398015764074910856363663564542174188829081253407612109503143265134095212916218602059076565270454444997034517879615058013746900256271345115326401921729135611528825420079197090063313680883258687957721235055230011809156253142401807019625395487303991768776931484030303233701220326475855243645746312983488364154781741284386360839115589190863505155311760744566202917023370162244981899274264198217027481663196775023974972932861563697135915532307274638661270900487929999724756091476674669797817551303272825770302692182328593581343949739701237812404195411310822900464829077242426843672796446087027528722800850956488150931369145010918459820816858167307844423527751043254985926189154353257503212415710277464583181565917629537046654171706890404164103701517329836709587393965413506054851382968700475647604148505460414201398085354657667930474653359620986315224704144080021827444074155251422077871782615491875243464515692899760524647777784892708110359197402845532977774179797042742892762007876925445802030984567094291725629973967500609472975892397542352862859261333234405982020551455562826713041709163987877700)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [2828579462211572738,2139403405146746744934171710580,1245244711414775735298701984378889509604022393795417304,301051014243997462827767001,3621230590160049377,8656304126262166553413382093269658752972187888434712122617,36750112053307322602747,295011697808224134318658812,70912443402339668405856461310510870569794592598032196348646685,2179001774795568617424694121758,1862087911827564296596084659493,308312834257920928134239527,3763488853161065929439659824426,301051014243997454774670635,1393962083753917242428111509763975620498739,110876398900,1911591006289756746950906418490,113022506299,91545834812,1911605513251928095719755814206,2525631026440058426626016744767,3909566521305732417,79295429557859628966097119335723319337217660687689,3441099793833661770,3909566521306518859,2535607095586705494845100037452,3458898668467164493,94768895310,309522350517476503427224911,3333000191993845073,4558164037853517138,2535607095586705378292838962515,111948764500,101211346261,309521021829358088429114710,2900667845796959575,261157642067684695001961822,111946929503,301056917958749768822232416,20528264756611389824956225522439525,1176144145753431295097907438469287382357355,279293744178296237845058925,2505885650621626557101383456111,111947715952,116243076465,680641835962463888170527536750125757371763,3441099793833465205,543216461878646,268413411711560621195203960,305890702523649436389348729,413470488450011326327756156,3783299521305050677269577536893,538817878431102,2139417920077911419181570364801,2139414284149948771611616122242,1377628527707426860614413902442561497011590,680629206267975747251247172039073990055304,309522645665377284733539721,308312834311913546127775114,538809288496523,1822466579672259847426824639886,680641836124752875560683749268301346641295,301056917436268435808064913,114634429842,102283253139,2822658050524519784743469716884,696981374102783336583550101968687838139797,3367343204000553657863777162647,2179007815440115920856705537433,4053725690921358746,2139419128709628192471013135774,1355828522015276652745439192563917984011692,3367337156567550485514051786158,2505891693922505007149987009968,2466237717226872897385677886900,642530211840993306454961979872010243282359,78930054121324919837621354413115837227751898224058,309522350517476507723240891,2828601454055200188,2079929089491877701312470160831,278081423725371495029708226,12901137835038651030234585723999686,393664624465351,833110269578391778974583257748692143576533,528174731168527041710248818772874065483223,103776251332241759998686127121452082000767243130333,411048357058066173695497695,3477168178373072352,3477168178370844129,20771099036025932394994484458198500,4630195248981480933,18256080245173125262425025298732519,409032554288616,101698030954393527706858301231164954089,1916638458125018507984374061391177277511149,94767060462,27585225974511820179247453560247791,18255753396360871402765121683363313,115170383346,3981650504697386483,1050917573835961764136852264755159160722940,116241896957,4053699299419362814,305885979580635437106599423]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 2338116064835880347018547424030996472700815592026558406063423675290864507708181815219359434963498497540454453833770229840384746147367457114646936935683469041119337130329467032589297272898327006400537490818565491907000614951777949569781774664753482983035016805390948471741688766988094891391211826454807419402753390305797172568918729195390052155483105141611375455925815650260235228817669584417786809268908565337748191480756692886043810360480791425626118895814216069827790684554061366697914268383347955280793504841752136616031366449396994386934335388659759068245921838025588566622700779852172806964501509193549854289151513529358930344157396448313524789604871562061969626380890543519399376871252391667851331265107042830821631709608420081910107313479176364985729994889739048783290612114679891174758283841640026836038331685800695533621013827621314749018183834730684533602543193921860049794095984380872615179523164793393142256467455869165382899550871726677445630579982400593755374388867349755405635307770836763072767669148108890769812278731687000251485810648390097279177236451794183887819487852298111339611553590484559409441324656253088696763855805269741165063399960513632783141238255770955873995826020143033784822742427741238449805552612928909806119270409052166058634132801458299835191451943537150432837964747838119485443969194551877591147821033673507086891959866288975856240434180081817610817784848159424213089312183390349237176976547264189059951008401885107949186013468757750513808634550916267424031769882200667898792517059822408036981817956621811824084354990862987981927017122991776531838589251583090984852078740642279721884489780305558523911988849727371311416607505782560849461707916285500764595137241590570585387961966703656045414330812613313550580444765701528302798992220378107909518872117750804925730334500686829176816360600213437317091450280656683694947317088039064716276992030244361881716288633655282082874412363599084096827569865843522996730208190743577729904642201269105807069641409524733316434275499165716240570344272405002582502634916256584715852768402823272616761932718874463145740070090149407249032916742593705943304145738872712528416904725765412561641324528537191906137451540715029022212207800348022988427500147334836814575753841439282468327816094318904114621917978127408820154310079722035440335733817816178385111404027447745896380839440391011459593923839959184892233099621831433618570443335384951034943328486465355634602855777356932015452274438332099728434154261674176908940731998591910325170611705908403823874776208831790433171305123551060624691222814521064033289942776779408880281377840775480971091759955218666820036147265254284707672636048882653632078602884087541561377891368864432264034009997494451686325462097336450473671719345361329141615444908618972485648118185042357522587557921407468814664924612210670352014542534213611789202078222083843923299817275852820864464648089725381654419645314898546948678546325035707220415099142160617036362959780942408473726487372532585694998934730579319323322683977570718448508971551318255713849166821254597877694044164251147708168028160)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [305885389230775280165590528,3733781915305984538622387295745,309521760131528172884661762,2466271568035752169513573979652,85078462236196931347891602451451221513,11285532906956231637428958987756595660571416078,673538885160910845210970912489533541127965465553016350,2386991418316611182935186609696,3367337155239348846021986358836,547622561388085,305894982708713084797326905,85078462236202976420017857306657691194,4053730104537192001,9635081746327066922024047902713458559727834698,61151628056168053934245693527026964044,64474698045630343616505211177727825485,2525703575124884535462131930703,261159709220025824889738832,295009779743183624014009937,102285088339,3377255188124370147898277369428,85080734143383198393100473984323556952,309521021829358072054552155,1881896164038803480619021932125,4269795122701571679,308309292032646041167402593,393664624662114,253897151210256208181925475,1393962083753946938481796895512651570550373,17526111601279579430322238547596905,23855333899553465824723707632284527455801732248992859537001903647556507340,268405146561409287078221517,327668424644303,2525699940082239386080355620560,7870416807654798029927691596469969,4053730089504806622,5517624555811862370764076325980261889365177047970667075347,3387157494937428491864644458260,15255065550300759433314986623613685945437198105,3387273555357886358417650161436,83083808856980755362601536536185280285,83083808856980756100471299484567344926,1225160094902656701037130306925262658475812,305885979526554850129712933,3033349472029350013978876376095181701429816964753178728643460984084280,41525516543451018953058961357320377112271802092231504508501226328856762183,2535602258555117275268959967048,3763492480381246631094869956425,3763488851832684163550658041674,370281917825189249674232514794345130741090875355251781204401854301,2535602259293131199588933605214,24849198853464037762976280355316317930958475269015750246843123173698181042,2228519375481486008107172140985,9220166707252735801035119442904544923966622921579581708226,301054408372735064688072644,193450860229511541347522501,128619281162138442315882222126124879366926661097415,309522350427347330101254088,4486097655238760393,2466271568036058535243105212364,116242683853,301054408678979835053250511,4305947080325699537,2822658046391908618701372397522,90988111940250847388995137968129378494418309388264,478959669166098776241184054326944175797856012494837740,15117993220180543106798523756122177551031388398732325886482714044420658759906353354751]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 1061675651062680122543264668897338115475377205445125977939335381573770302804081488562305823515240723871766913633764522392600317907979070043817502394795943180561799483440965969262229066514023204351078159252247695156879290320113192761444967289564239056219223751060280560313210161072435432132274145947346576387245950454732547760085235596337826311544461230325098859759776272082204708273691754983346350662958203718388108093337161361208316892413445616086906224239224619812852349855098195122430220977406299487036189957766522337425182749865970413371104419187857135166877915433316098326878302895989083089081615292230152725426480466374704889996789387700008146654067222733685185670549648242197801073290980091880785428530961046461259156747560139637874463290984029141517149508310988600924357627419292088893643083227019866226503989746038249283979572764362871771700329731907708221006261389931612663654771509332532438258578745050537559511950911911430884891520516705307323211381940072972361891935211150398075867354618266894358852471121649212338873958314610508932648413292373758486245185914063312585794250281555880651283310772033052314025262629457712201045056922323426454066655743166543497800733166357056029322102920417234001019161259190319260196097390489553996251610571636975832007203210540139353939495381274451691395964053772937214749674259253678386658560523768885362537323410709268947364536995562903370534371066233059641549576061507358490094834365373382253530966693658558179718357810834177014614226171013643053337834712115734094803258363176485886784065282410617582065072655460392241536634128834558905427639362044912950417843305935238224988506385958005467217157552211784291664741816504037915780761824916516911549010679759110050549045025386811527570931312113479998421480179118493295439446728524795441912000479977227114745401774744087887683958371894253088658373337879898643129100776868613132267828338070696006486183244691482835966029551565132047355155318628894135049131717367923565425571615056110052237088842051629865872284900882316317735584760239253976120196697655545100402473337736363683723190773979831957791976547695815553593121380477750499699982384596903219820216068433473739709651879322235540922729705963980995724949747795595268167290689619486002353972046777055847264662216602555416443990333319892236407308239843443425583785746076181653085895886845939942008960248994764185004025933133150997568716789689629511389699514625337379108096582615549380277212777963375526595969592435598191789045468670337614406358825719172642264664220366472909277506542719363023198883687779659444633011495412523184639344887313876886843349479724509805053279171237890077809130956882948227335827981378653496589121423149039779805025087326357451495653797775673710078995012208315608360526225508713187934475973384303317623801367633606183943167909180149315162989032462121153794469093951296745383575945717777137903591688429835475663553072916660362703378459165169150119681025140261991756494853431074585611078533528590570227736)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [24738770911922620110702049047851727273026773471860869129820971858517170215,19797543371422103634332423969347645,3343402023340961601643939028066976685303932509872918000874726753704033,20528274693979708235415436524558435,301054407381907957998196836,15659604967093457588579049094682757,301058836167914263832041606,301051014117890070554482844,301051014117843888650164381,301051013685478532941748382,15117993209324150831972244581701264656445901263475186537237087353762858657487912081596,229719520333741153487624381,1050898300030359705318177883607021543954625,1845437344184687016982621710387844056501855291093103403465547763198029389631887559,225273997212611167592285184911149658453848988215771809854135845554105211984126,35274264416836689205505,165506411576917374084186690055894604037,115168155910,2466273990020489103136084236554,167501226145666956591578086739691313421,308313423688925805147920656,36159455717450356398354,2466273985887697764501454625045,11107099720120176975757126215014334220005677341,15659604969511309119721916924139806,3459030610936109343,23965748380883072349023613806891774449529356642496577011301260334253611320,123848300406178207365992810127786623723344963956121307745217980759951245291539877461367124,20203399551929437460196598840465759,370278904448449578474281539943292059967143990493278515311504136572,6081615839557789602119418549542374916779564515756633364870,17282524576943847496705151156918667,295010370147111160102132121,11106996258989318128175276982759496348070189499,225275653739633423566429160289975891867896693742563426897805808993009850817007,61873220743949962313673022915920154160371664461879177814612475,11749183635571631403643109113941485705518411631324982351280641843366269201484648463691197414939135]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 713128138620452672891285949574255434707469351477555547395190882343785241127571962551083085049615675742026430350709888878565709858496111513028960871794330243718441170990862923936603019750551986063912106642804880104895248953249944749124112968618697819140241541408979512731325790043346685209819491456320974861203652098847527338983608554009064552199827879710971455026438284733259984689411351582283460869225056162960603102210706297998879679059431848227861107891882002296544668551360152662818404958068895437233057673286761027121612622755164899709685210690798954844813760450590322184336451560443263862853086310701863270352270149980548240941906353251193415390957333492837336807581220724890307420699721873289474730059363252058504999309043738979049724771982829581733415382556560516686694733217430883785079180930452787794621041429453205740468106377940616585582939725533595787211009109314358457247865309862366044168693521120867210255648807721182501798250213188341202335188182707272544200815808717050935279579786399546531279721649532727066866136442519086000444829252420025991845092948086422518818161530918975014094886927941321497145495157276881102720898527246294618384898596412652470255136308184530752891951113563527680975315405854814256750815910423673131189764427118254222364484532523902008364871501460693257011980810576446991221312306411050356538144078986107987850863439277848545768968374002850944131834830696972957648063402379685144072637284839988660275579374153811625842543636509763326763355296323011650081829647523846450670821454895200787879194244159222054040251547135478858253871903073043146454506041041996853174341990289223817637477168143220969287611442468224243146950951961261471441296147919896377902358589034020946777741509901450753309696151123804223424764677473685484082417865464818457056501877674750574447128698984305443342662367332844915736544324784835715708603665782781945272667270690753208525278725143763164437969400065659178509302132436413875403899352738577248500032919921842599113933759958897777539154258358818472442875317284764275131624745410024071148280099036666185311169860351390898225642426290977572206018905398774464079191930062422021242828147988161038990245977242589176564776234291422391348552885018476237923954559327159221702926548051613674396314504975883064970956255038941611226962175217346973616216882801768328983753450455244587936610031197917953165285477363715453238517585781234013381316634058273697658304170001853269507837412659496404122759494744095195848625330529555024907590194440876983394369577119643476186939479042620869530102040293997857603137139425653662599636444835738204958895406409809431863410970717378182148960577173960863750597893189825601416039532999443782322022989194458289401572323031315991035221146719869279352276870526720812350382893396496792793743489576644613294188490786988173887737154704951271879235228520657343780701022899451060203484038042621)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [27499267237867574193494066357799794982332463938266281940252826168128084503,1355848462382493110697730643467762588064284,11107110603837383503385668898249786633925466655,745374613014338933183828141887995082884604813229300271,6179683585938082478562044472495928548445784907526602660408,3773371812585659403318149388861,225275653739574184197014935124633990018954774220567846107671534381403161664087,123628589439771563470205092697047964248,2456345078130338049196224715367,1050894312021853799330722224496501861554798,84415795379336984914649524455013489284,2525631025554398333770639776393,37783417958417406106253,261151148903849342881536655,301054408534926234663262865,233345855052712871863294612,2756535063923333781,21251676059601557691131,229722176664692030702525180,2228553221272238479611954764542,2228553221272238479611954764545,2466248598445738116050577988355,4630248034129550084,2466248599036051936410014194437,3855518929074494216,101209512713,17525913461963341441844470649494284,78927913255230380716032310205893644699322022238996,4125695326173928213,261150558553991390600928022,3367302095947641991225313729303,2466237713389445674113899207449,3242734684593888026,222468621638926662837902107,2466248598445702087253022087965,15659842680596105442085650321677093,18256308055159443653868521228507944,4540037459090512684,3724034349964639044084047813421,1225160094415799631510333176904188744735536,4017683700299799411,1911594632919551361721002007414,3260977809439726455,78433863750121253229365445259921333112,455778612383807453159627641,355469362427217700754945247254257046770904087068612739369468730326,50021464258103194895143492619056441343453663513544074547469302,165508845783009060923389862553092299767,309521760131561166825888761,1911591006289756746950906518522,2505891698054629703074910247935]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 13476905151334046108979711145323299044339277079600664684818937287807542944978165181092042818927825710207431023379904481193548887439338197732639128857164388613555230438226638680706300557036936878182563615392868687992203320760672944090782600040318292071598709879334050919785036017793191485086249176112250918528596532336050041369187145633982368022576149908592194807382794974910613455602189066492258999124860515771773837009935100688162051014279213496852617745033018043257967703170281418744445002970407955502528646160370176960033150459870134224492326970731834628254262455133913448170213076724079452688527592851730429530583351516820037908185710007838160110234224308349930423746358892100765058547839513722089379844868725733464932256611201720520221797403461010742269600989356938350603689705073884141174282255581169598965164878356403819465358469401638904709512025636218202380952224093778424310826367537850702861351392124824012293599953899312142219461188771894433906000202174664261167047187035708669126189003637090308428500070496253152219966050720316288528110387642420451249908302522339055298457194401182437749111332028288964095163183836963487657912182431305399059707657115696501314718969756192248951161733525708334119729569216422959908034000397912370391799957220530286097769197898142344220657162107717879027949068029362259121695295207593422302866179158858771585280281463605763271261912732141403368773629643693856323281384086153348831938671228949090594642218460797820190993550512138435906824216718138642904591764461075512861762612642715066433749005500423595055233663932874976276551465967777871422132941460534341318413770352759101269422849250069386849153811710402900910536338066752855523944043338075403968903941190747147125426346746759253327203446459757120757073408052809107952419880077449876081440485709667441885364574990651654889357377564478782016555728060257539878053942525794188786965633122225688365391830288873690338455837585098256906322841721801706938691480908376256042973792588282007488893895436608433286471534363907659971630909761117770260687466497303683414795537460079635491412470569253692852587391824079934844635418752369025332589771521481718430108685569143268005108441475388769644113457016324094210958879595842364395324851159295311892343212911749309019275337719338774535320332795281057375526050347688551256180293876158398777147788812567846296874840698782109633694135369067666448701581108464352066542242368168153251823978976917789930508858558317628775074865207769417346685730726798513664614232920329133868907375440643577763098704503280614856876356527988065625167561381942948488180662259969781192554066503472629277874206613443973471172491446509159127090487385527134036937584252388120640152760180161933560392827814707830776957860395781113831477706338784129660139570722298170777969593971126825872578919286573052382044878487463828279060979243500322495452859845242500938277874072283346775970589243111315218964473619985968249531606291104086561858667155330761152932380049975805276)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [115708173312,2822658050524411645567264463873,90989360896332129837959536401819945035682081053702,170161387157154585189711884206973066303,16949922185389086792063238585050590917808757835,4610657745507829485746144518462246731017576941681878560570047659121755,43392256155666223236687617027282590501808967639854510516772101,3763492480381354750471275683080,305894982168248144163708170,229723652836803212342009140,2228553230421985696149980945721,111947455802,1355848462382493078051862744572649542556989,2228553230421949647557453880639,15165862569506312342908983744811828898358238531,2466248598445701970702373592388,1862055270388235373560259288389,370281917653438999425643996447314259450530615062904609905295269363,27389162853534374105332362170021725551801515747813892597987382049689181684,10036511493451553055647944550140666915102268923,93546854973523572941189677390506194850536156012031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 73727102691542471599038682145097762167483308006649161355093193866979678293843781375664460028787116615812721064204846912039775629346938188342129999162418164228082164666504645694953239826781596531148535607748811779628137164259978765192439819997097262771588729842651591837573682172705549095972365238297837152043402178710838981147130736338292389988307076693083170851739332331289543341289955871250477882651462321149801983251790326155086312577582003908881910896885163836299902340206724270508784569603216380123368101988704692456158796417496118049797649029825768610468818330659163440407190470670170869206888447399824084653436810031917164051499321712520341087699472925214139266971002176854647659017700250912985327686376497748415693371807520659732041107759167767170206500330199300843947978383569559037616859420947090589389311448221889787476132270710825147622579931605901563604006812962519336990178708599397398069367004583982528521632443033928781445983269789080828924724284580601304217896074402282156298454118233259803027764738080532988466198691679464637717105701361779838482705758418162225235043216801161762876245642885394171104429267564945957880498900568490898178683581435484482859234546598954405976195583609840090156659392324274309382311462166228515528739957299637188690683409398826199122084953776616158053951468383869089229978453137458458049053661548162932732094478953607298678830311144293502806777264433954560169211433076061575153334780430733731122220147814055307572784351799157714648049706533922851391805382715831024272411779133888003901995184628509575828643819719046366585298451901373205890153650143340581055054581707021794066624275862008917102042506701027712662959672244393681553032136083265506908590069897029845492820714261259357624407002308972985111726733648595010944644290405350045324013983369463192579684365574479498511135921428190651931837285408169144655857600062349057252531378005187275533335763926302999223302052972222397311593558727654278020581030162828766847087337087727363613613789316142469304070170938774353273715848560806214969987696985907670266991937689276713680890278079727689998089037702015119018021307947867118160529838371898286921275332686721192260461062104026497335207419055403424760470871482341037476331380337525870458228857655315463444412029791983838339570893671097970563910358812089476416040182118800799115557232593439010216053369776736718573084494390391806371741072726577007156661009555270035010501162031359818677808068086104655629623147542593650275811343663692683450746405702482095885330452529603818608298651141480578767034555504647145803458999085876174738586390973165381235275204593492799014381568275331994906518892209197882168698533311808323082194090667486521264325859001192770289332283057912755033314497927299783554537685188714661041458885330880169016129384793330809795819460801093532395154651014393862666099319245054)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [45200429401053103545657098209217747600219485306026361023143501,2812828269813671312264406638158,9367129759438270677432274766334736958012923490,1388477017370140831454962389445131918679666,76513320563,165504545258454903142846656840391892598,3441161375345221239,2505848169197843091267099696761,538817876074106,17444427290770282246794436575796866,25070296340731645169339422460747401,6179740458813511414964546282912112128685015941594568892042,1867720094186283116998916010596685346385886792717767928603654129902190111282601618,139581840724958139176262557380878573206,4630261234711535256,3405119383649787545,3050432971794649077610860650138,43392256167639940775930371910395829415045295349140651858239410,24738770933315786318447902281587237187983792386883921716162261417715736538,1014551351026793229166273901777920997948544339108711444319632533881788385484405385948148441070,123846600467137845357224657851682498129903070174731342647270493473946641922899737120514047]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 419940468778583018835446506245206620898658925709094385312090743039569588787839767106039233541084010752060258163734105143098874020206764135761117172288156068930354469615502495035753864055105563356058020928286037472488432121072767365811753003118791052325414910493843547202110046940760994109347342207889992996011942978965662067917394652926876926312979569474212968480675634612112002285057456221466643140915239486574105548243233791348241377491861900842185327342394631464611384021037417982530064703380358159332464884994966295745756778341698004208561319705643301336130873878403576348612554671037179084298446069312110406296050131165078737754810898808499432392690816819533288724038646444553500588968866014468008930063830961516685086680385846099110339039820950917298914873663595166041231012197525406809676218330258079078322403498348941883483739526431052605352877722960887249089256608883819965875524530884330743859900614935641746591552047249360871738278660187812988980616229031871747515881047652118005508270245492826711882301512095505542143279246480440783766433953983494505358434771982680014694639671835601497857806989572791355298908055744636166843934138850843779339918435552118793194387158920205005717627548322993672159982460342064359163096801516044991324188591476366489975802700837878470929932898923817647535850536160893479452194391545124047681755022004530923515855354782603625936933261915585564284534089613688028062529022502432754275669133094372621951342701265802227845702457958507614235263910128729788592031001078099890014498411677900697093005212118459160615378051305397228077964167301961601285853310628908441280728982757138938726620946387170946512452804293829088044933353927616469936046270767464095570047286819585087945659999892390578882663474430788412310014533558598669214557515794683375532641450348922767074617066286518837562761804508446395812520730556911910297865595095999705456993543763812041434171454483569410424368625877072662470375119496956140934486132323538715385402117835719288799855656380395968884769043205738824134862102909225718817353162096632283430712709970278964030984164168037088602277971001852416069561769539907500836689464789834400672689749277544971013896862530822988093311505865728167461132006814284249932549177423935143497836501122231413899041929645688240289844671003058558823289478592218960620608289771378889247099817169962744741684637289667912329343533823309969818318963381236620227746523886767335407329710037218049125965939617509173157194794619134910057578192148059544215156201236295240445818869825041112044172613807264173416010853521010073839661212942561015721166258104512509474451851792182327948699567471927590765776964725970766336876209086124842075351192348870606231015515913248840548948805641709624617403633022387400335347333474600053084724143571379380517865555182204419613268291227500)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [2139229304773963021657059795072,2505823989944013423082502365327,2198814856068718034052647428240,15659604969511309263837104999997586,133600071275670167586176346954106314962,26418385896230087336153,730400431587772539529383268996108705009345498093854949,1377625205854659306967130057753559646216426,1911569244591769803108526268679,673539249911855732306095655723282565349547341613670720,33208048899174875046212,2756535063923335493,4486062470865822022,551988664082760,649588160677662028566441534811422657844431005122175352,8965950465445935041950927236159281072946979320,49016931812032629079514605646476468983290420597035587374293498,50825399197794345129707878034000296022931365383083869636010495]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 8519331566472690829348271476844609134829252917880030874014020229527194738680954861757322822401425715864549091946911837192091757325432319638272440826100397352693467217747215395419899598670606242724739367900798858086136030354479518921766039070048526175473433044174832950537478223649790964403578092254511306403776981868833799531245396000274110753156228492110464494144087069026952332672158065911328101196727972752130564671594938559798033915947166429775665853182865984253539529548935865299030775897029316003883031049494272035758869565630605884824366702407453773042791817753819434385296110664653146932449773445930228001115660686401125238765007399394597872421418358312348234146693903337746804911373595649207802206342252003136473228629510010991216409003266487504575000241366368799981802509010299608259583960697506801033452086009655881212770931262825046463476884580083406654316537121197297651343304190920265838990732352638207631650800263767412251740189000784158687987518602058703637671254569807405454003774411842488333113489049229391351432286385805300611935287554620343925625184302805328195067092058547747184878484102440674348016190811838199752105248327091380533425958091927735107096926790085106373626232508752480655907822358774151535520705208812479413387313323987600613946906290721442837518097706563245710720458833742178948810302454220093319942175643935412919314091092417675622597471262974567191137120534841836622931396998870842027722921832521648493737235388306837804106064893343870744537898141907267818956226615440018583759483902717637622009061175303133961109134124286817835863577318291264591937875058850978334695173929280156125242255115234414343743918856158356056671521484577763399632063343561626185212760024864088610793746195542966627586662676582834769933720859866228416921555302144364819583538909416061731340749020292105985371228849250467474211772610708336106562682930502314196888051355311067330737543761352627682088118030101121242307072095981961195038510468078422807091994408545966532498172069957007074635309221041149694145407267876105393715246710348751116039218221348526438182241153509372883813378929059310449162045020301292176946965129766000670703991836177523733874905331934900546817355727059766034861682323039659696539176395831050600551732274673330159701366749812618945088201149844509142192211894167441679857081043251203179389661344697408531191595775382830634100224552432817287641516489710471361400268751663859273123424180582187098222553798010620073633843880285140444656513780431873515499823493393761036138529457665123003124253860778711021736936785399167405221220076408422869692601485928948385128318880452040013666117734537665428824373528648642445039477066550190200130070055169810385319720332700121308471553880548128732774078909808795038224043430046114575769957516579075656496477764346365444059101114561742333)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [305886717450398385488667461,3405132584231773060,564567153261827144000945169362,34399838300349620723728113476445142,2505862676308110854167966262232,1911601888983568734815933768667,370277297289713987150893815208335442790110154189191780387250152442,1393962083753758771595825517708664390755327]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 9470299486056992210018157289822487184798822772508643997321680955291125918350437324020917071987191428028589001348050953499678822083216389397239310752242782215605709837473517785037982559915096097812732172020999433767303379851272868551252043674754040574048651739660787337498805683835281034392848973864680896721218235896224906533552459719423967830030599437297971300187128499211693323758618648785653266322116422632881128778119930326019757118832002831734894034398738758423946023211784951026619158435427570983248529772102614420165967849674271191737039269945390500054397807333671086477083234766626840541239973352243214594147239748610277518838927959402007729976887044956426373515889336429666924444496944284611763413654449637029680174322597982923003823690548715120365626064569384568385885038363363204299632485233153748722625622234015725934874099686836002667079914356355635043188751499223765589721150704785594887140530126248751656850042993198956469946114980462077526713280958238397630435411811872195205320059290794959444095737891143598698512911131765014247706410239464775407842836877083323646181077004909965667610768909431664151314274685480672237107060013770224205873549873104303618821924349680436757036315300162456982077738098703483094682696485437082979437349179749235719708580948064367325491114603410350889559275037523466523893384378193380434428687769025131167459092912075266376232974191478743483129868465276608657747050756084511698347598620565932014673203101857330534652819041875570184229732925872994253928387264842688401124575540192940544597143696264587331514446189978465445250669578706682104255528721705766330645492197660047423383758860768523530027453702542975966709135333375225907271060172589780113675902004393739258761451573761368762359749604046017634538571392433294021538074830171546618895846257735190359909314921610986756202108600908126934373268145851956289962178902624206954140974536791823740377208730609464982629346249456802360218707871319086464510286647414794248530363138106760074483705388579433712502593389666533866458895189153980867696848886580726413272600226180728868011978938942586332619680742456961498255486538115127907353862351773889265307148570753274169772882026739726473183296076248723139120220956419848080678003279405804073652703728634807870379534013310560889505996715664965145748340385144744039936048543058843227403439847963589097701324200751433279262470694336470446373043105230643125835840622942027536448238080060092035941445924640718841462430366108521240585398980794155407812076217556789200682473633710997984862587174032621011526526604063055709552257948466517092049204466758967107718426937094207482054847126475007541313026126891585111247544106345208296494436494266031907463982892370317578774064167398187980801708291717454661578395012616442836226283224)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3525928884092087371734522668071,4630248025539617985,301054408372735060392060100,309522350157060982103778503,2466237714718043650172706366665,35274390528624593085786,111411504475,3773395996563116707419159274844,696981374102783342633197795423546388784477,276875892503038181134443870,31878640050896728401254,272040188053505202720515435,76512666989,261158970233148043407828336,464033369695601,3405119387944756594,32470161110855148250483,3367343204000643734258934490485,3367308140872104142332653872503,2466237714718043645774659855736,2256036992643676794756075396818752353772545266734401234297,301058541290275644221695355,2466237714718043650173511968125,461828554846755164491031934,253902021222753659859346815,253902021312825652406756736,3763492480380868238557358761346,464033369761155,227301668694507496554767752,301058098532389076026008970,252578308395567444243251493329087112588,9634755033373106283035165043894143031485572496,1727529857208608093576414074317521726116773208800441802918453539225057350561983385682290320895]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 4289943204362586236914573653728360731272692330878916561122470332018464790310018250858168789594261803092770910657773427255645191412611634273583941431506017946406750392920485234257252298813665476447031944648260613864084520727242784934632836786912298826500064257263726200251858495870205401713691378065034363435403826909623033014246328948611082737490653090428655714145684261759087058170947681275394428453393690827952316471813877840343777560656857558953757459439372752138820061939867989980851838372271455015439110192061737944219002625371290276952342824170005677593216719184622434633604766610512679070166545826610258337361609720196001447336851215292523910287057743711914663953678060973862155237386734246491646160242193106565996553376364422825287194820925910822119261708878901960221843880314347114292536772222159834024983082083119592279132756347727257567531504800434322442968562815246620217929763057774614340699868921628799897798317026338496191394016732568513282708166433206399436007201793780715838419277408397550549763689136070356497668595778265259025146171569544071111742240182701401135145762583722984470184585166853094040720834530843599020485048836914423222655531484354894391317120775869568795645662406077351241761867516584455108337639092318273480483671158431518408139886011495638331308486699399017409343927435955086696655547127793143691816825936827902569246780114974693830025212148970733325874180431193502410197519352467175023409719343273455575595254096198574373701340353778827231441877142322120246086263262010248873045590619682081493670685415438676822620624780558560895425215085100668707456581945195871419379125750494288961852488962837166077943041802656831878140372497520693797813905982367165348732806030872747112098760813497829442410080915957430033264989612274523376196487550312665484757169095363038066466098219314490374176528344277858402782347228281554220998679091676431826989141820342930614942625325354817793683548820990043124832003271953960393483251912008309967357990854952984484727808886440819779185482512642790191948324086094724884153659386636942343545154543459476509233723926907540374066898758698181840450418074149565455142701157771049503689976634764068588763972469915810123069164302374005143306996033719391254490211751856159222378082754336731051441949821021333397487102950977295120550022070255376863308899121949471525771538282400011276582297298462063667901738308538834462608678584996290592481542555694497267145993384344867548611043245100890641236105054688166520810189535855111130995752209687732598283032142886728220742766517545751088224501867868477110628601589881971297914681644151110846882681453241672023242886665561192652527296179620723726170661727548429095632348914237835669508317767235889209239563733050051513296075823639054470013319082951197090152379858788573453022537998363213874844934715584250857665426331102203186826645545409856124)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [459410703171492704633398804,261151591625707115132003861,2912024771294110830570578313055442496675656224056364314550624191686185,15659604967093457588403105756784172,114093631076,2378696508154888837822447426352210327740597028355368461931,305890112173789270858409595,253902021276796855387793020,2178967920740494672309856380541,1225160094983875471135156084039174276523730,1851340786573205404646491160347910930573043,5174273840196140618331341941049137205503993592,2228553227175755047148752349015,261159413819881673613485917,90622736269552677104900957083135700879350004099067,4540037459091302397,631625224633317973171051116414000811091967]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 89269324466247598263500589555076045344284175458251891786587825579089971297988251203849227186580131132698730833171816493862954879170182867250528244015537605977947660532595080623137246735393362021277620148768700065451442031077361604132010982089652670568064002729880049036889287773047671723826236910159364447425723483561623798142152680332825328469743653559622446413778419914804863019608257653418574500138147844863221949185748839008287818460330435440476431328578944243532381210776858393875554463962915606960220834738772839832545247997894413883404328740116726750005615089783930876307885358606556189536783577443949638052168963928843104792369230187599814786199369093626637733360715488344288061163313427993356138417479239122855076219102642806088318721323137379642331984711558841610445957686520264552435870086139706290041493006282802174821996874830165381052911580998819197942691911821182740966362677826870861854731034462233821738981806896466764257462207307865032797555680611918966264928611200642149910977828486534946928409109854783149873728997408382247591190831523423774244964709319294367106246363730733405397145012977314476281183681600552450048805214569219423099925778562594260282351380344808626103575967754589111812088896417995514104734927071443929149992463739261823135962789899358837155260375183082156084839943705709465630228808679696763409192741769165002308293069450289987209633732280558560214967410555232374143893829076016109714729797718998410982033455339369277430132332449040029759513593701451926629117449399495408746386355180686040830631873862123132055839295583215901102578142000712157031756367271605988009986380238989449038448921630536224573200827174382124363271981162985061047515578935041788097364431284295810349022261642448026845704441444153126867498442818508488416940169990159545330997465982568040820628424221927592137188909113180154533697110014088254210257942279068895420594066359081021724791790788635693432203378042415788383188110158790724347732855251294456877501094649288400702405069611958398723840875386448687578773582946520505924777364701740500205281066932283304246485505062525433538039642232451238667593016357894427046553202227437520660239094171611478822514885682926928793308261820299603637673494141987324309205958584304092449663687313567730386180424243663600375828022606802952985048879711343685551558832238638381519399025613591958599222814032419427370223601385076352273341695976124100379540663158441617659009865990562116176327794354731931258912187989651723794946481594371851085992307850334560973049941683728716012384132198289932396850235525938498864807016994119057853095308393764863430320350100982726579232999271678119189455694194978695794254495727796817530630264083891284044967790578831873759519527576141007175821837995937314907605037099340570010726911777114060297179687356964660837732014325456235079704225377999669302764)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [11062345736021834453204285586563157631346845699,4630248007016654899,9634755036031562274604996789701757152046262473,3377240671420984715371491240261,4485992089236023640,301058098586432271553440098,165506411458017094789034281427580103134,78927912770608467658316128829469710665802259278315,2139382852817427407259005037038,1014565276805958001938286400395658162954672890516299164571263216983147572059689996929441376767]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 93218082826773004023510366925393454904659643162385269644147079512258273892295317901668294588181671682736496442000771061128761223839459922139314750275436144153635479925576386320840012561243659933149387795684547712803343050611333192509858904301074266373936931983456343392734192832704975662718074877875069474557550749796269606012772750570004769080858370963942554868831782528380406191087196463302616897982494710177301901743919763743898632017695223785424494120534350178121164066532835343964106265628280777405692404576496223429801261851711247085252582836761203465965720730246735605885556858215992951191043326958641624459936279835215293630588583617924009133982078014176844191943998437236929341861029096180789898801210579783601851582698436679178540122980999182708424592262726186814287231555193398363790742899581150790334636709785929549412475320831687544786238006705681469977959715433237891325767618608353015571572093316361253408587420839736771357828817444090022736191638970078823704510621780257242933497941405095993736099218478419073043995523511472365760628991061300805023241769990383465217976061939545243224197788228643983399353823465549008968228628862298273651526516795176519039749299159653592146102998778675730955365481005120186359591324285269119250839692903760499034001711619093567429586897485721769574677414031054747667845952074574281620413149241069327157511181762951968187939435656610080687073951698917099247909062254134836717613402826400551130379161762537826273369183985965436881311625909744259893796930852966391411964134531101786029108810786876149983765793712474521255703752125531753830141604774215288239053021547489881959031541223706607746371167867802580071376873908074860591196857635724484188430267138717692952260956605675348175089700527476107080328336915442332654090422302461453111927889545069287774838747573995685750484010993462434589080180629164069675717766899675810914198965226519461292041680383117658959202336101208553629758452697397560697599054730335033006704388748402435758148709041169564915634475909026616284464316160695592784239817219290918378089951981720692673100269484494844411059397051065282957685415807049556344569984814774032234403083080617928746629365406599962050636474427606077035114503690096526119912669680638716331261731384948159214857448225894254807398935092313036794239679173012055422395906636345515535734827418128287471962622937132662966678365002736566954964243931325572499825199141279307357588273828390860032751233650558555310315585597339179408051177117661548768420689607143817161439006869309759158157736538155407570928296291727491471169277956088223982365721675575836169425937338070865485865094310884894058122943836764286867285100645417465966625045483899240510998662294840100319811762969280804138787788619257426426789461285197468353593495997570479877058125119230)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [29517763210385475906149,36749247195020614609527,301050276302176912354683513,4630230441943575363,15745023091536398202709564798879574753651927883,3981527350535793507,94768245604,143569036944015503243325601753652702062,90989360890887612697430911022711485025384006822776,85080734143377154207030551772196121467,1377619885859215059415203963987053088025473,295012731600610368238529411,305894244658814945802496901,20771455583313855962950521874852749,2416744296976547823874281352079,2416744296976998188235064912785,2069045075823688235250570858543370926173088,241813648884704646470445986,276875892503018377040210852,2900654636356610982,105505991591,308313424697861878548540328,309522645521213707139394474,2535607095586705494855033203628,309521317409670403855231917,2069142770024421090913625362110526580730798,275160580959274943605189786606227827632,85080734133502650473727616095751121843,27666474501114692461457323891502011,3369037809536084924,295011108088938316237155262,20528235079903912113953252200721346,309518217924320462598319044,2828601454054288325,3909592909584804806,4125765703511387079,32470161148255189773257,37783490024808610933707,4486128434318420941,3763492480381300687475947514831,30830500685096632955806379701873617,295011108088938300935810007,1393966071924207005490235333394304406006746,4594096082678393819,16771407327461332594139393022149968706108173281,16771407327461332594139391546356399613815598056,33798488866542830005230,49017226087098724207968814897112278910689428187481987090361343]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 215357185680020172657330962806377288207540487883684727476056402554958157017978309726551789866678321852465177010272563975421036581915580177374847750441178808439977679186939076040966827797904438107339922737901269501762321305851342322275048050188515001444694277269417706846451737041970355862659838435797836744469705691194038503167312605216747625143128529607544510904215501965612393126402411004143052202278830226840505875029536367020633264316477405033738747248147983005750764454660190881705157944733897240168860409460350874767978007368312005543110196146759249213609242944050901842888285429915412553916604545692304451932796935814639572666755102996390696744527063216072748501862001150831702565072132355191210982359030327633503364893986020888384566736686340258616497570849061365895012327494717530834533354863840646115578457373976661870753055969510950512360412991704908611356919349726581050423274410565685472524214752830248571216207912178790822579468252013331962728424218632277627175271501634658231308671028162720064515141307189554346642024460361331496878581565239873776355948512115445330970519549784947044465775687244325445502593909799477844183775090512713012561392816976666627861801279739304946297188070705274570925470551730596222277365350386070640499672297465053233204268781662921516455306903277486004322119224036877072320420167222742596665377436289629876642105606952415756172307952444907021850477200956009320255790506490188265843197885928737147565818839106479011516061618808491127513839811207928628358779464348116629134289797694726687187579530916699658005984306230660161314785476190836535181065339745865923216547961453721869072549990697467871423430940791864123120899631852127973247034667014356873283756249657324975430346875331579756932173284670003548331180257969572778056413544547233065340566863492105461056186650947218516535125611038759344803469105186641079105509031508599952469286147189199531655042417874090322781832252461903117719009261129423626955239523059870076126522833215769197734301670489805227012535534544732507247666056373294137476389653469123814125858632579139737826108670210101697161233384179855207102636167368235789662655858313024173856190273403681020946439904416213269329498362109154419813000624222267290646622278945407021094185782318945060548393339146019401396546873105647024307644621394748122486443369745664184720971583446654538125482319331556113443362120088260921534094066733551239732110526809470666271487421470312122360411144417067303134173173758371561342980965817853827838222480302727580935882807856648955532098630982860786331149895597644186481972900886318534411272013987045877842278712745182512288253917778919103934475826661150888508821483724396355034603788204494902340873955186120461969666355239686448494477115307180721501009243942704391870645845110561097227009973048874626883853692850986039256663798359627560074875328516934305299752367524148897720963452037751593944816727662387214808649292489090760982525)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [10214966459026624975600966478395274782433782790,2387020436816935488611519835144,257530865419563517665389589,291385068013400438760287254,199393368086580535796344335724540636185,18256278336130116406695217073171492,10304702164991478401066422056660007,308304272806542645945904169,126951416000700902330648004648747576366,2535609509748473419240485956656,3367337155829698741366789123121,37635573774458804382771,162184477164676966329528653120705014837,4594096082678393910,251480184870609704674929719,37635663831053085715512,20771713134087215055784415351221307,3387273555357886358417650166844,302259497341747723753040957,2900667843649481801,37340551996411657497677,301058541002001273374518355,51428270743479997838819843187676236007865879743506146632543327,35274444571820121533537,37340191303813672119397,170161143768255052534732516515558239376,170161873984538946456008863840242543762,20690563672912253272605957026688155,102822358180,15165884363526664913933218418854405305583414470,3367308141019678125708655865031,114096778474,5174360963117194696409208404110017364249685228,3729330174547209569,472846642589038,4269801720039976307,1916598574063458242582298936233043015183735,4558164054496521595,20771653705711036570010122649644415,23041728506159402222755218484407680,170161387157184811581522937942889999745,4486062439458418050,23041728497696921485452814261464451,4209277832177764939280869240278,168166571379957880202727583245828009468,20771653708129330787032541903138303]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 8080426401320706274294713855260773303447382933824022122417677710310316144777484663132052875537351128291697704607776836407883354324166748014218261824948246861309689262349994797904478528343676382381121796142496066864611835350683208822553556298938678932180567007996832734767411079627835692769574889362537253007732604081495507021869546614555611038802874360185107910767384292652531570495059945068089149822206117216830040753212047503386712756445872775045404131075353977506694033108826980315089186865633111310219296819877586504158225432769872066715134165599036413427286993429064561335933679995927979900189130582904797177083617999549913272346773769546094336464821154123635527368795276337040361066248535546303486507547952277574334018292889773579399398889943736026450544576727919609781441160575077181960996053919602182003717468083654397605107552399576355454339272161258896035527844869454519268774868897620658218810408371130844715392420824778337439726815208814530257057065923928485038057090236093610582627909610256298101608532973701422836281248505200155291020313434057725482496951306611269034617862673732619993991524658193434688188082303272024077468812083755814911671754461254304642643221742692271692482286295084776766715793845215824936987499351109099973353139838293576305594898323782453176211626263152612854492865242647678541422033768554911881628895978284679524514130427028273752782468033398948573628465245293723426731308760875575228019675691377242299857949508743449634482242384045817468049354589377428624512644002553703898252202779296154986973526462314098176075537666714546637548246735306265037143745393265671100382664517209654970921528592765342418797648421403934113676152935881831782080467998322209099340713674923073354486401357530927731348787330339418653526179393416530757413748491195637302944303896848888608419330360153150872572536453467088670379500827757327505617726137827791948451724339545092897933288707660860303250652613813647106681129118761545287086441663185847467393994605500332445128906336646360842325540070949176802505792988191838813256437333094247227231644949999067113379033718274294242738466155303988276193395611619295300595860964462997789579536877837031594229714881130171706354165027141990131658160802343317798847974029972812595469429934895197164090663709646669221898883891232805791500424438088002221542589607988796002231392835314500245407923571681427460092579034624203899470379665845390458559886633042200843683000753269296650213748274121494175224239865923776611466227640991005124885715308046064178874063673749743107985390824163161196797965462476586936093372007240857299288324896612881976367243342869746164990636702391402549272283517202611664436278558767477317867941464270315286203724414149777039533333754480779937270894103852140158427956796116390287753580660661380770553602958460573841606376541962206332981995416183196293146111339398164014385188706930179854193892441728907818829939698193271096447058167307141752245856656762626960904706534381846773879382462918162827879914759657623293)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [27666325922917665504982516741221961,301058983327531287866420811,3050424506805154581182138691162,3152895787706756700,302259497341747719458074322,20528145920405013952599776792063701,3603101826064494294,512428528086745,163513948826715592325604758328233832158,2535609513438380744113234325218,35274372424054317788899,1377623212498373719080254356883194757394155,18466410986466946747482953167751814855688597233,28558900526089675608296530587430642,233954513109726622583165178580992700147,4594223630059450101,4269832506096922358,11419359170842272301159325582224107149717581559,27747218134252147846905,3387150244924393752633693908731,265991427100954327112658685,308311653612226236653711102,19797890041791246993900453969014529,2228558057861086761056303722242,143561248478897689897192241727338098435,2079954478262363281442927652612,261155133526670056931208965,2139353838155034741221621411591,2535609513438380717723344645896,3477168185889271561,4413996042079153933,2179007819424666690570567659278,2864621454982065935,2535609509748563508813944893200,265995560126508718927523611,272036794086725628999675682,308313424697795897379827516,295012731618618159744036669,19797969284462345950088678071250750,24340010744287881665600222415859579,309513495017317664118583174,20690563658404403856090797879504783,2535607095586705459666366148497,5709649635920062280537047598425715604206923667,20771713134086034446171294494175125,3377255186353266526451082473367,19473341764272217500552294321598360,2535609513881156660471224086431,305891440393341992135471015,170159439827955186681187678479588306858,70000534797267178604899930401708309867618799968169341246663662359465822348686388760057066230651203569,51428270755454080307391684635765180227928657721544687992614911]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 115823358369112446804038878255772934623481046848825144254028206878219369019210614809718845846011082265556063321215456492295617793478339452155284051329266769045749573532694542823100130817149249556936555694185160953252775526866865650153493574227691000611345680782142681725721269668313827107139387831718824655312600234686835667289898420079530165692374878491653140637579275954324798887430613147775819969279428347673344974481204814057189238177222160594823144245980119623972856226240235991100026771078852716579128672049795552916260405054847523272825494240907117493029679269143277821902474537051873944787553338401639510435727057478489722551220534827105849935027772745155679993291125093913077247022442272374076573322254100437258298647318196371604588735646529685879563654981696468105933794733196804825030992135837763460714952556227139083736433320342190634657450778624005360745481148801311118470101410577600060121470225382967964905691749137958031387578374737347936737744733370427686941597660360322605775083646356316322667172251778566672691884668247885772746585313574363712031163114705496614761102915957497838276341923157512083495574178651349219904540771711563316618848944675234564428196286258897607193542813910239342983016799078490941992725645102304511826733871496958109070438329759714060943853794437120775426534869489029267175000298631427337791881895293723758683614412735007219665490922739510241945861688874608268271395451088524580213687115879938470814392790466273429510654073444445580529909488299725427809361771804667927600452567638814694144444246263046640733490538553168594802966766625149827491356464285787831526640740260111909908932325503444349795127336057275718298019472526540291979859745974378574622675802947538042600596174152722426318052754703811612592463248466497049361336737492209699906344062121168576175412345000690242946109058175716046580556908195235714105251034763801213765839570064867830265904799707109024281050498753432459163275269573191515643461275466225005966819549855463513622629763527776480385075602975366895919685232971572021096662722563410689255223986440602181519580845766646324882046975745914883755728633096926640818216760186250043245931443799914760248038067981184532895506228268729709634105430593607643558327535225635037151735949723369421999400034550360156674552195765857221277912901121079524082658786783327842291923242173984483471121058257654498728875627188575748131776750215911099075135048729845755679339605258654263544387866994981006562446777358403219992456676461110155461430900017524660066228998918887875920530102992087492335062220810086737861880832598113681384090984188816999161856961989279037577773355100201740036884624657685294353569265884612257647007659909919154405347216742573880244748837794188806195895601031544083584574564408223595708389518576361463797309892411332227507986552462198384697075050175964165805739367466202111497884618041889672866622069506027957831978664545104702904182487663602887489943342544810047412164692171401960954310361583637373492433083547920341325736548632139154044)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [35274444560822589337804,309520579431803472500273393,37635916048028336599284,3260969004756775159,295005056854177621121872127,37635663806857926160668,37635807867068273144093,1393966071762452872272037522319671197086052,20771713134083672740419935598293350,2525703571582568830083033903505,2228553225847157128276899803538,261158970827684766871892373,2228553225847193157073919127959,1043089250969532920060562932722954733489464017464837219115793704424282482236493231401736516011,261154690570570116933530053,16772022499487229543104469770582475816322150856,2535592584787088904004961874377,2416730996874286759706403975632,766340952046313091216270727684312393893452691835892192,20771713129248412454085742837117410,2525686645587860659281306333669,2525686645587860679074663117286,3693384937730355687,308311358410295443220345320,27585225991437814779633172836823529,27585225991437814761618774327341546,170161873994446093104884662605880504815,35569538438201992589809,37635880019229707383283,5709671415985387214280922161650049456648630772,3333000207026237942,295011697790203145453449721,3763492480381300689676313407994,4594197233455870459,309522645683371894986715645,4120019209924458653791001522686,3837517735173632511]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 386555692563313054920821957430628298559640119458405028951977904545430776382560884711803656246329469663427310812850040500261380555561091466152677820895795774100824682864547659495446585505114685584100761992893371682719330593640739349432687135964234439602008431968407370369430972045979645576015092085069800664005503200855121629850670502267145935010375151550530456187865714890284219302594413935263057579940671941636513562392072800856174108986609518280149650169892672011762085382773709089490499868740308628504418298214508802704766020503874331591512749589771616167445645961273186624971903607206356703636869040598150047754165240494766730839965761081712269922697227857684244356479802661689073226218242340368216927296725203910353084517110972456630758363541193704806901605813328701433947383807185813487048578509459044524615986251673827251351389648779905405895606603304903564696722521499611314099723317987913959350052028253950494821472995523244962569956787319504605512923553356552353076024092289514614774246482134542624803655938064152969182447710718960427000549660868815482728510750372689538507030605859332213860368959960517387459526384650341084521544672833320082240419772069531432527693648269564475691036652332569209459591438957780087049856789092071589468820393870312007737872973619023202754473024975864257377408025211838524188253401214442583308378252661559442501565991271859542878225831323143584703160216683647134859004947097283991541976792230177141706204974212840330151583767219392225214874860820390967341912765597427731880358989364386191480919414698695312165754994241725893620987712556466860833871121496552014731876017190192858054276427040476721242127452255824138244776143507064109517580459703871093414618281017568536163908254467724119662624045029061031786454205766228884714677318476331546629333460525453436783765507496968138350065469171770357663746081559221673197013928903447672347133890859087657498687748826838449273316021643580223141325262202216996389781564239228957168607047509465772815783325629370838496838803837354876763212684463119196507402111200213725342905825069326651700497194145912490154886996199447890124552045597077695542206873990499385630605453735946186314737604867002712975377478029798134276896405908467747794120509468983878602368050656540834369753949705648326163925059087383411860263766409967906282039998826008493914468521936603719086199835679257659495634227566031195950618485714541898491717845949518644655595682099897797390329422040179673451073735640151362226097724528158454735295904079204430648015706152135678920230839750295977232165915781198723803372554398522008560492972331172884195351173440939707804296818468990096691747951072860536283893475241595741159946878563902074466140703747299292624957038548424017037517616582612564570846746898822878068633776510258196970372237134480936466587872886939241354306057872307143926190521364040353743142537711317573053203116)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [295011108016880720856887811,295010370147117771401081348,2535609512847940792173610349063,93547479497840953517611019279151725929556324037128,3405132584229155342,37635699906023689302544,4090296556919147956344774668894,93547479394389130500444433590840303975400279815113,3242857830970864586,28883300214535773545686455465161675,3367337157157936372267916506060,3525801946881099906468215403469,206902009587558509639128881497052406080999654445780125974806874940846560264437224848929777,207399332823968296281284271973324762431261953819967541625746483796654719198670544990548991]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 1978323825749674754409355917724552975135415955997600212870679680931554436130533762201602855661450061071183198496034640620477618926354995725038318800710226213748648663642249280750928411250903086254421707807804271340117702301385039953791401974807076300366097632071004202497592384233309709364454118736343271164184229924509541475191819673303337734552469191943818192980877983112344119807654441836282462832409333154541132237803919244654339549846434294700824886926502020855443363827152336584649115321831553921777296095960063416280578086903591161485567479291629124783827016630485468890983379409373590743598508232918432960251486039303112552703787134741380963251146967990866112949493953854065996832517867257084518388298006708699511975228850556229379858237980778749801121756160129406073748691711877311222329142693986592757517308339314249568242457834342821133757291081065468871469947260239513338803781965029437228880704311555359048112422884988126620144214106045160154764136830809506260986239093004497168738328720424443073889278998594964734712951934648263048956467448259568715052324701068040230409238724064423681331729841586252344755229717127220912320271667781013876052633790274344002684526292152814570799763588553967142404577334705516500736439846858169965773287041187186180193984067453815587987996259604454498541409317338176851615955371217653393861437451332674061223919065596007373479468143213444227042788631606709085807746184383221442906203846005528126250289448570162974306995681871250619657352580435915264968309784968721830432300209360221503369364297722762170791223974664034068827018739732625306847134782490674305946731384200444254077013076740276460882227351108475812967619886587059211566145865877708944498091149269393276410081170940443563297698269158432373564422375322983729974735197573803824701286620206870649369586695556061977805424726869120419710094207291775250725148692245775906215230297751224339551555197730529144627879185020231697931361952239732455731225238032394169686315223783366262642935204579043155913241854007950124725305571777735496482029152392340435641642716731171520348149192994095330673352730753238732837995248881971032469257228806880133292376436953271154534775360044691376857015869871738922460831791461603318109745685420623623963610188111007900389381860105925887378761410728179616821011625127713013611570533105442675729618753463952980846826601539951352417901801785057680833136448299297631590717533842971754684967209417722834594015372417722051620590081676318853209382212421320861507094882851938610998038731439051390560856148855085455978855743359666739692631335964945394395470276466629661785385924895554868651954022913180392481849829560160235739062597722210911933520011390798378489486485135569042774908439447893252181206430136381640526427463416593165272576921504785556834775279788508860)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [3763488852275532122107911189537,309521760077484973330576419,11419370043260391906642626300088876290858464313,2228553230126801542246314456123,696981374021653712680776631060793294468156,295012141214655439283827773,252568654493521373645191966818897376322,26713858069393739002949,28883389355891336869634971273409611,130939343416618824950044408346765571148,3621195402294604877,327668424520783,261151591571659518334743632,1388501612712858176338544492915199796491348,29856974738309073029393002677154904,538787542873178,36602664210315654476892,3387150242710658358597712032865,265987294813891301225673826,85080734133488141592878647091749598308,15254164748946138554231537517638766,34831632655246777529456,3405101791461586033,332092512810098,433248119993459,19797969280835569518417393873237115,3723878398533872701730648798450,4594096082678396162,6253303239392330488076480917829993223214878755970535830896,6253303239392330488082462118965655515844878712012408010129,35569466310229545760146,93180765891341833062005134373344964075582986040782,93180765913121897818397576788302620956097482241491,309522645467170516438562261,28162522418468885448159830100171547952274105527219521619000644823750456831]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 189783287712683807814270388974298156463948026677136553356847377641307426971439634354327831025260581941056952322670788558433919701429657797413527767509764072889397580166251195199091319941657933811616951759424845789311768196371050959869767186456875284517097154508398955130726412921162235854727846846288067938330695391298108105591561882703141908194527973485694612513387914880504403012518793932421512916581132826322726533557316681199024779000849144587939776175480893679525958288272165261314322883811889049326404958781518986410047213144586045563468667128709824071544519544747188320009838928683476468075357776380981306021685470773362983521921527188351550248268135704597628094458504854524738263328679344985363879932729758281276073619549444763249546884324030273203347897613393849677023231648069272366553254389165160857328156324916781891411021216695235053295048716990248756795842924545077878827339884846689766708333894530316468481946675569683535985690663949873848028854123853209051025163521007540824544224225425604233151755317861193995056190974781381405181683472806758669774845545942053599257239678683565140659745762744140589550709891895298493520495450952406184203889936268314414342446150751503469626824022257994640873900377335008977145891710734392298950088351750650285270441071511382278929451291044022229085123338859980435210023548704727463416296906627226751538294890893533643857278365553618783118167253969132554779920569565790714837015558096323902825318058460833764356944970553312339006639230105662727845077010895757108008743433923433908487198292194613876642308366570898064685458097532834919109852031793945409710131835046341469769864275397726969070934365210835674712455658165928547983314976588873644282279701045882799665235950222387243620840789524925712260478702302654694332369136211224922175967687799347153978085404779236209117226207401339036355258022133022559741309307126967502835221827523615664989279596540267099274653914810128078923161566930425070629111747184853852059273402871870617323875740793396562241261754188465636650621863026588487511158556498779376845619770822401099925873951633878210165528286445188877486783867426236745907597005646819921000420894045322406462724607490370114716543863521975250477391363090422080753559783280606999626451446848853178195467434085416072570583094358782263456152008076985032335674382258894912591583987724286879033629484689510587821576522395557128972470939299250314389294253681895893650110963053830892920921726629303753996502924348831400265309181569445986811928985032137590017735742278019705855619264353081411080309309589003871477224052906801139166215980825224375376805279548160449685219326013693234247545423567609898267812854835694859976044280745687243811741016808894827510473665461762509505792212706871231717528632124712897288411348298901679969720736490468222772106842959467450472715200387738549575941155356516063948185245891450189444647725816170409555716106932165)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [11374605211345438536799784881523797038125463067,236971303337042981392004636,464029343233565,464016995137054,36011575443127452579361,295006827147071980487456291,3909313615108519462,3909335605877945897,3909313611885721132,295010368921859365391840815,3909388382436472370,3909388382434506293,3909388385120892472,3909335605878339131,4017487970317317693,4017421996933461568,2720464469087761987,543190959208005,3909313615106946631,3909335605876373066,3549128999011890764,3549129003306858062,30108635455094245340752,30108635386924524418643,3549129003307251285,1245233383706187819396825768264724512138079155718895192,3693384928871462490,327677014586972,35702093405,538792912631391,538787543922273,464029343168098,309521022117658833593448035,538793987552868,4197618765568030311,4197618765567112810,3332927621004277355,3909388381899208300,3909388382436079214,3909388378676409968,295010370038993982719669873,295010370147111172987041394,2436561007091605847881825433203,309521317409705596817258100,538793986897526,3549056431244457593,4269685152475919996,538792913155710,4269863279803905664,4269929250501572226,4269685155698980485,4197601170159842952,4197618762345887371,253900693057180352771143308,3404994012745971343,3404994012746495634,551988125054612,309521021829358071515526805,393660598138518,2792522055609628312,3404848873453008538,3404862071351162525,3404848875600492192,3404994012746757794,26861179837989486638758,340889142703783,2792563859868563112,2720464469087958698,2720363298985621165,297428516934245598341314222,3188794843964257968,1822441184408178196353467168435,3404994014356584118,4629973125887440569,3404994014357370556,4629964329794418367,4629973128034924225,2900529283439933124,2900529283439539911,2900529283439998666,2900458905568949965,2900458905568556751,1584749446703605406305039693523,2900458905031947990,3332927624225502936,3332804475701966553,3404862067592541915,3188689285478364893,3404862069740025568,3333066162691520226,2416674169685748197033971168997,3333066177724298983,3333066162690602729,3332927624226420460,26612115992504192394536138495112942,3441027209422124783,4629977526081435378,3404862071350638325,3404994014357567224,3404862071351424763,2900384138241259262,2900458905568818944,2900529274312996611,2900659049165960964,4017487970315482887,2792522048093435658,3441091004450420491,4017551756753843980,2720464454055376655,3296967015181268753,2792359320372524820,1862040760768021310176846821144,3441027207811512089,3440890868369667868,4629977527156750111,4629977527157012257,4629977526083008292,4629977527155177255,4629977523933951785,4629977523935000363,4017487967631128365,543192569820974,543192570935087,551988661925681,543220756854578,3441027209423042357,222465965343991384744146742,261155133346521670568654647,261155133526670053709985592,295005647204031185825707833,295005647204097173703243578,27747218096864454391611,295005056800169633320154940,130083280787847178787715108692435880935307416844095,37783111678449780799296,309521317409705588227323713,229723652944902799149250370,309517479982482315373721411,309521907705524752689805124,309521907705524744099870533,309517775202445088764475206,309517775130387494726547271,37783219778036588033864,309521317301597208548685641,309521907741557939702282058,20771663611648759644268030440978252,309521907741557948292216653,309513052187373504032683854,309513052259448690256656207,309513052259448694551623504,309513052259431098070611793,309512757039468324679858002,3404994008987875157,4269898481625085782,3981597723841148759,3405062204747036504,4630186451814725465,3404994011135358811,3404994011135883101,27893711073366799955807,3405128185109559136,3405128180814591841,3404835679313475428,3404848875601016678,265987294922175630145369959,265991427100947726281357160,212794558642941571084334953,265991427100947728428840810,251482546378114711788468075,268409573888082164520531820,268409573888073368427509613,262354761052225871796811634,17525487604537522976166258582239092,34831632582670418065269,267204780931709796950390648,267204780931648221076174715,30108635455098540308349,552017923553150,552013628585855,4630252431102326656,4522135253719857025,4522100060757833602,552017923618691,285334240503034159461447556,4269929250501965701,4269929250499737479,4269929247280347017,516831403194250,4305958048057800588,295012584026615990945003405,4269658764196853648,4630221644776748945,4269863279804299155,4269685155697145749,4269924872050849686,4269863276582680472,4269863279802070938,4269863276580845468,4269911669321381789,286545526587043738820196257,4269924866682533794,286549955228785302863787941,4269788517574784934,4269775323435251623,286549955228785302861952938,286549955228758911361660845,4305962459794519982,3188794838594631601,2540322667446679474,3188794843963340724,2179001769039697793960267757495,2468265085219911609,3765255598414247868,3765220414042159038,3765255604856698817,2139341748600321390945778546629,3693261764239570887,2900458905031686090,24794892297952102758348,24794892297939217594318,24794892297952102496208,24795396701117885102034,24795396701105000200148,24795396632935279278039,280502669871779273676961752,309520136601859309996357593,2540322671742040026,3693261792425687003,3693261792426211292,3693261768534931422,30107626648766975490016,3981522957050460129,2540126954376935396,30107626648766975096806,135596509685301224903184765609305323498,280502669871783687829600235,280501489100014571170838508,268413411711666180753930221,297427631382417280946878446,297428516934219210062247919,297428516826132819005356016,481642737186801,3981663682461054963,3981663689977640949,3981663682459219959,3981663689977247737,3981663689975412731,3945494130235160573,3945494157615642623]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 443211056552912608191840265705808382386086680035122533126207986681465576624370366590818030667846193056387396636014583587584359614261631137207436621130705677411729154781462925437695681419878485963000149630039698403816320802654319655437582558131001612937038046450530011098265222009450606590281399022212544473518630403381295141098013984548962212418574657900459179914693389740853565350290887772091254076020173489844872133999362670568086919796892309716040530582675232890592246500433902367084892217327193152202152805022698356257194169639160870691172639859888680047494214001754613912314686590696944125805799302213781761348394423996376089605837951561443483795140520625169145985889492058777148726788189636013303809147865223412268485298588637970102892279367665312278022122797699184775848690487159218744387021107535290408461611310556051820742132155781495803613774108214850102997957741469449102382033160475944736344152346291084936679820198019704844837358049700227601243644634276544117141954998524347866694935153345542729394459306183687949877263849974977242557639083551728545686761522057661268694795212763168285574074228640039902164245559337382789982003766760454728105345254988934458284328986609679609028298069373535400267574548399048169570946291286896476888246115295008216740031961400274408948098411622992369379687135929575804195961421429633650386285158614896338297619451489843091022915075477847119293585011766719894976592009515935335743346234754676137035017387274948380065435854151901082941668590449154513508985766806685928416804162770514611413023645587833660385605808353462048177854357918753698364491309545259155343031874740275427151442222645395007340364848986948185755424472364830480874167564227980665631318920068853176426602211529711786927747512493571815997348344657691486654286120306038286438817877294457689328037812443661351712071059518464978721493961910290494835221948525471153113028436971004099186735899634349438112084365923001980896419178321881290633253762414096133499580930522169035300226744033038184917125589955786914417197112837386393811537095111640707483536116433277666732016524539145717815327902294676000874679637513883138165760848335556008138306673614929940394962644572106580627620424237939872141489485995929844668669118874656885701921108474468464994164278954820662605156998642338387824737641129540686969502140587652689339467933772419777370798417727940657899527052944648759367968529277026013700438332202547718079245426068593683181611642430881090136272138659822794210129732714525142941092626258446750886953250296661908064494485367668759389811343880804354218456999975670300225131481358947550428038529728574884964951793600763548122836485356865711859479062126552582284850363462072343069657772250922328833759463873159430634750430340571411005471650540536345620256187166227891819062742746580983340182458628661268765073667100601218641168868508155336574739281065854211114626365427177243883149811931410405199919807145321820674705572278584159314363082339432535708713572293885454091584753630157324413094853614963562053986670071445140625018862197799323200871703160031208743388659463643614389944978604987684923695197468357593700956718680508902761865488998730417936875959830872116833282063321672304189619164308251016414627018079853592878130147347324523891059807179674194661136407958662887724778039468276607111424709406779881120815758073312263723504727388276021472235907208241591168141096589134444778045782482356670060355186381345368391198017314501873514876605211037542995108348659171952749655289126224004107823163528946337084827872387057388483203203201368586574916112103904182012805234003054033426840545109379720926549719816457978059640073204405669516081304194890423738710229194219107341688853895412310870450784182504217794007781020435958548367216070496364)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [3945494157615577089,481642735613954,4017692487531313156,4017692479478249478,4017692487533148168,2535564777426914143719394916361,268409573888082166668015626,302259497161586142177212427,285332469507516692287600652,227304030166014491901704205,281713661005971689616750608,4143764709392562193,34386910944130993797141,214005550966207418919860248,33945342142012089972762,3134881389465745436,4215751927169660957,3711403721937434655,269622632606972250365343778,309520136673969689182353443,309520136673916904034285604,302267762383909433500448805,3711348761386596390,2576369085911152679,4017551754606360616,3441091002302937129,3729294959841916970,3441082206209914923,4017542958513338412,3188924607005866029,2416695927988831702742238640174,23761586234516103378991,267204780931709796948555826,228496573277049315358849079,228505427714204695943624764,32173914188804359370816,19797870205722967851824703669188674,30506893262559937046592414670403652,262354761052225875018037321,262351219097215336421570638,538793986373711,3981454772028717137,3981632903649835091,4629973128036497494,3981454775249942615,3981454775251777626,538793985325147,262354761052225875019610208,32174922995128408389731,262354761052221473750300776,262354760872077488655480941,180149575989614603318114418,538792911583348,538783247906933,4630239227298986102,4413934498418931831,327677015373945,327677014456443,327661982070909,393665163966590,340888605833343,3981659298641623168,464033908144257,3981632903651670147,3981393199377561733,267204779508510738827098249,3981632892912416907,3981659301863241868,4630186459330001037,3981632903652063375,3981632896133642385,4017696910007613586,3981632896135477396,3909584125302159509,3909309213839210648,30506893262559937262784987995093146,3909335605341075613,3909557720916965534,3909388385120827553,3909388385120434340,3909388381897636007,464035518757032,3981659314748143785,4629946733313407148,4629973121592473774,4629977519638984881,4629964329795467444,4629964325499451575,4629973125888489658,4629973128035973307,3909335605339502781,3909335602118277311,3909388385118861506,3765255604858534085,3765464512067811527,3765460114021300425,4017688098882205898,3765460118317054156,3765460114019465422,26861684241140236859601,4197792511221315794,4197726519855429844,4197862859297274070,4269924863460915415,4630212847609854168,4197862857149397210,4197862859296880860,4197862853927254238,4197726517707552992,4197726519855036642,4197726514485410020,4197832090420263141,4197792495115188454,4197814485347743975,4197862859295963369,4197726519854119147,4630212839019919596,4269924875272468717,4305962474826905838,4197788097068677359,4197788104585787632,4305953663701498097,4450068862515034354,543207871756531,543207871953140,4450046872281364725,543220755544310,543207870642423,4630243625345497336,543220756658425,393666774579450,310712679785004512639498495,310712679785004508343482628,310712679784986916157438217,3909531332636326154,4630177654647830795,3441165780369029388,3333035391397411086,3333035376365025552,3333035391398721810,3333035376365943060,265991427100934532141824277,265991426992848141084932374,285334240503047353600981271,2476107382894164710101504375067,2900529273776126236,2900529283439802653,2900379739120744736,2900384137167255843,2900458903957944614,3441156977833556263,4017564951967119656,4017564950893377833,3441104198589954346,3044734649991182635,3296967015181072685,3296966987800656175,2468265085220174128,2468130931916421427,3333066177722988853,3909456565845637430,3693384924576102712,3693384928871070010,3693384937729440059,393660597942588,3224940212033042749,402469310052670,3333057393710479679,402469307431232,402469307627841,309520136673969680592419138,287759176700890805498820931,309519841453954130643532100,508035310172485,3765460118316267847,302267467199971058545211720,37783183744840985622857,3188911412866333002,2972668238117615947,3080825021809441100,3044796200899721549,2972668251002779983,3044796222643255632,3044796222644828497,3044796213784885587,2972595670350182741,2337513710559445538330243381591,288967806904151114130176345,4215751927169202522,288967807336567059718388059,252695900208876776013216094,3044734633616619872,3188920201175382370,3044734620731455844,3188920188288907622,3188920188289825128,3765464516363565418,3765464512065976684,3765398552374163821,4305900887143364974,4017688111767107951,3765398553447905648,4017666091199183218,4017666091201018228,4017688109082425717,4017630921591044470,4017666099254081912,4017666088514828666,4017666099252246908,4017630922664786301,3585298547746290046,3188858635233540479,144901349133823219849134191889670355331,3188933395314915717,4630120477893867910,3441156982128523655,3188933382428440969,3188924613448317322,3188933382429358476,3441165778221545869,3441152570391804303,3441152553748609425,3441152570390690195,3441152553747691925,3729418120178448791,4161781306925267352,4161763684406016410,4161781306925726107,35274102256442300447132,3441134978205759902,3441134978204645792,3441134961561647522,4305931677227497891,3441134961562565029,3441134959951034791,4305949251964778921,4305949273708509610,4305958076243982763,4305826106662468012,4305896475406645678,12982267467400806311717228552010160,278081128469113808173676979,297427630913880183925651893,14442541505098924770530442886298040,288960574339203587943446972,261158970269240612908382655,1862017788374426322114429467074,1916636463795692325614072309806430837291459,309521021829217317921044934,2535586537648440792181857597897,261155132968157723046754762,279293744088092273029691852,34388009956585591945678,19797097653767791632988659221412304,20284826289905448847676945359845842,12982267460147251430062648569313748,222468621639056402794035671,8656304124435110795894499338325936750642453065284766644696,227299897410698060177750492,227304324917506126621850079,15416216021622506637667300021320167,253896560878381844193491434,253896560878381844193556973,295012731402221048802195952,261153657138559822728280564,178940503226575527728790008,215210638998255837792582140,222468621639056406016047615]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 10260688521501972776442115394023428873077668351877205716381403932894530907597012595770484313465684943486547377702294618913788303932397835095008162083551274207408687547570864948400608531977087506527629429800638744134624914421507054327457806466148278637923611315029742445018488420515618155315263300796340331813838108901093066832352104328040752035511480638272346928674912939819777386329115335221264247963688305554405283462123867845405438782788568188560183863307541923969583581998332252714137607973710424431457690528779803980455531244335828629961012434113430934314004019995941253850255017694941137997810146428588918104002015461428646807610693484786150750730044925147975080547688652702488205737820223826000948180073174927373502833824435039202348449111471914785959040518260483756193127164859128178612233398185474591341747713904325446730210445957035602484337741685086666594106937940862216343170145921357000193413915021674787984808144786968441229784328120004983661525841562490447223540665556687353326093775896991445997884146854011262731551862673454793446429115296478756260257248702699097244454362575739435559901573547058441019824159377387625580921648635500032720685607593995284501436371959985482887872228548274816495885744096558606861452289497039709978645898887203237994159354023378435782901947679463786442144404640547738470235510268128989661257416121533040716870957383439621346965328148057777608202574748315131790819956610972273953302274039311661808088356868144466471191750924045030091090165735190070795160945540938058506713013823785758812361454651188093916852516174634800111567583153215766888461909105937140864119410374650974873780811788813901095489494857985199546839783921503525181817175817361713849216742579729640921377989484669595676417314848617905990454619943829052280252136824989079227699658582626399428552523577524755266749340586581924964964925434157338004957417331039369309419423205272221486401646815490923169017074824937365465095099264660415751351701902822500814108513821693510010108945268597328269157241924761311836591610394658397486945799761073939895691537954746334608487369852493598158507052140009636089412797390869621773666432631138908229263689078563744569335118052209877136858284079102891645801663614313010050304788496938925329429299626453420895343749553283641864955189582275478314946881625395980009909985723588359296909563232564938773246717135406598112771407295994467589275530220846137593861048038678313158236181272836270501960395944229176835873956282244301167576837577191963282645177807208237548470741440950925262771883654234873996954348146053409441871211921719117845787333963731662778466309253821662766782966864538449735973259278411394773907881441947021338231989006129745020080131799218864581403443210287790859565935054882048510033046331012965807960805761601692727867948491724822437406046800168482187626984009365066560586210620929042372084829420053763952106393760968602075669526774908749149468562718568740754689040535122853782448048748679945064306289255666271847013166060114466407434071632661278089513996784449206710821196682349053304032560537803704429637501278018457619811910538149991862733230634290046996987195650500070215262308438720820020257026737963652944714832258337769971714579942399260410791256693340982738278954061016166084068943102791523966648946893261520256320122458031238238503357487968280380090891332469911345457995040562642168866287914978646794226074180522330294247213107892386960197860064284178180995540725534802515245847730741224311527123038886181380730719308307095244345850061593666218614434057928168803831645420023967697321456218039645774200371883281199531105922280735238022058922217749767638857201022662975883430231683324291669230607569773079288198925954020970266158254703090625458751994509792107162478052914998745535686011798664934749358062312705661166253719759362055957324749357562203832031767961342)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [2139341748600753815682359769603,261155132806010540784630279,2139339328978659500904604514827,261148049256180663871879695,1584749446704686358186202905107,27303343091059478247957,280502668286327467560155673,1176114897381700121282624325282247919975103,89161457982718273548535276255307956977545301998274,2139339328387931393361793923783,24352170440183073258185,17526062023222714032383129681836747,261158970233207414619781838,295012731600467404611926736,2139414284445511014554293713620,16949764288381195541269676174256161663643826905,227305210361248067991780060,261149820359863701973777120,261156904197888751336831715,14929438187508089520926071361911526,2535596211121753634608466639593,4413712368079190762,4413712368079190763,2535562341126368820440664423154,295009779653006064391699188,2139312730839308187030863919863,19960307770096206695849335431412473,19229913132166454416568743501150971,267204928253599367701543678,230923428044288049797872383,32470161141624292915969,295010370038774063212280580,19797810808792143845019493331155719,261158969818808070590872328,28041321078955369511692,287757109908769475543448335,20771623968550035493797628031810321,2535598631334360073257549314835,2535603468218824695829374122772,20771663611648611601989458031819542,227305209208150616826886941,261146573588835516111665954,20771623995127216659456479262948136,193440528647535644902177581,295010368723722972020095792,32468071220708540955444,170161468177813165923924059079623654200,288967954964510066754927417,170161143768267149908631502665356950333,2367204931050850553443844569918,35273904049691459271487,295005056259511152869817152,3441027209422125890,295010370146974803480034116,18466410983133816078737676939191716969706044230,2139382852079269301783479728970,309517774391616823043767117,2079954477524385385892320918352,11419342833299109800181240124459193064159886162,34536322565486465268564,34536232504485276040022,11419342826653051267887532238575831983011674975,297429992673586770173770594,34977260795473318558564,1290433157317732867077861960576318361451366,2178967919116730649118830902122,261147459050506075830664044,204716446090546360969355296932366564214,4522067079435598711,34684058707055683255163,2535552680641041085551486450559,2139382852079341359376980786050,265991427100947724402310019,106348949735820329192693754849093499786,2436527156282906741717714353039,2792522048093436817,1916577303738099044098046678018667691588498,2535567196014765604528758209430,2178953410826303723212551109530,12981980203655884484860065272216478,1393962748205616195613820747478534190676898,4449939106989620131,298632867258570470497598374,20771623995146403237001125813042089,20771663582629964478425108410547115,309521021757291681923480492,2535603467923100116571523136431,2535603467923172352289665989553,295005055701117575633976249,2198842661361722366229431204797,20771604179638571621174652308569024,163513948826649093879038051512514001859,2535523666421370264075031690183,37044827386399963757514,309521907543375366842170315,309517479982480116350467020,4269801719767415757,35273453658931121896399,309516888839801699788667858,11419157641256910635331256729845535405489961941,2139276457161059078628113038296,24351954225629182442457,15253837913429559394656975781247963,19797969277208054009418049148828638,1176099609231586864968974249574314427988961,3441027209422126051,33945288105411483810789,1176099609231775031854945627376099094871023,464016455678960,332092513106929,233958488471912458624851263858265603061,29856974723800044570442618959870966,281706577618392367849552887,2535598631332954807236491754490,28558900509164714169729300489092091,35274372424055123098621,285332469507463889959435262,15879981800516015475851547305495206696027569151]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 19964634039553391800444110557202863024685991980416180776488285747221684450266431305611946968311220919444014687762455185389380317737463491689685051702264165098321184328351921048427319475096722105165861067116524224983373833171755575896081253638276665659977362175678942786695573119194637744472727035104964651025630706733935171911596973798024269174405703603692824652740312283573535097238654837310191087380197049258095077477298016552339139670601086983601593370732589035584603535947030000459225695609998683141365906220468479905935700380508710516999467645778240809150535056012599708839029355330883532050555056222126769946443731421072506270243768923148660049082661940482864722127451287971254169817521568313045913223777904824379027536730289207377431116326277937494460665580917537341917816921448936713929336237106407362301431517989373742066606541346737762712609208348197622089682183416741701579868251823336105235710951899236884582652224867276758649675354078018887076984216864934586767842726230958196440950950402766735259723135458965628401532634565875165470889959113743552509732897425402991288257175142984984753907976826700307312638208809920579103493444780278866314386644721807738078801572100249111328659098342619859652444266830473875899988551854315459506073183419820288044974983771395761219861289428289103264979723972443739629952202087816222743243936508241932247161088596972687496502950624163594727284973434699051307971397545362841718509921946167583580006190869033838765534346895011156026440635028818529029915288921804299902214352700650357410795849203387055832728693727818089787884660137171546738739971948233988830348440559949866550485502460031546538409102754278651054540165424845247373975336767469701295671393261446551505471107619624986295417722010669260560512048119940514132378973860750965277469576443334877985644552082742377453794741055041664729127015132082441691671574129535963641505808297977757330078870703861361099531012583287911099388884901652081010218699168354101220813609475165236858106218458121522038108894383581780484316721703973050591272446833951455797228513289205784901348165497081548487272940908147133982462875680421090563479960042433019093511898857927676327912721925774487994344985243580987095976560379499004249304877500665759922211826083406351110296305841758751395178349584906649650925003206233353597745385104127172262280493293817557147642563221572841401922575350840850583623665801614738872222937771740755293754719531558327093580664789380877460579065736924969675134694595046000084618833137709292913157833638370845643581004261171266034260944669006874858504611030992136352160149829288912903586750636639035647260915797929749581082714754218962681461395243182409449406679717824618795390308655010525483305670371932945710997912544083114921599684719910267620224876694559390735707345491540979633577143531124583437967887335196081800444518000999573148534598885614590557293629499329238213743133978565750770544200562761134532967027148057431143687932363674868652502765103032758987518869881560142918110448233552949558457865146072775140090179092950283621286251663403266176102856457718044075548552612401465550605201485525338892934333941042591137851167995824984594660414047105787892789592336909801068906836396255138150225406)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [1938474340883302670392034583190332042951681,2297877871589615669211180841986,2079954476638653215677201792003,28558900509164714133691718383451140,3367337155829680722555200912390,93546721076488264604156801840809511795058824625175,2535530923371389792445954538520,2535528505667036074293286878233,3783433712218764044866278079514,227310239112514594129811491924424211486,1143478891396376797341141047287441841197302122817797151,696981374021534855929304634939154931465258,28558900489821163078019504096721967,28558900489821163078004110933933104,227302996751809671010335794,2535530924107241687664913038388,1393962748367885433997987246779476648934511,10304702164991035805320445764058455,1862040760769246302469631130969,124962361220194275154804646030837202268,19148912316904749350100104012774749,295012730825764712262679903,253228318989209752806616308317693295973,1862077027363117149589393522026,227304325025605711818472812,562767287681946225236836034878582276557763715895278970,1143462081718740304880207864825944119778900314371800445,12750157982119837241348612786689399933797164758014403823687111212772128199978773265804,215211524946524076824804771,2535528504486444589916928032164,2535528504485831964019036929445,2179001769039679858728206482879,348487031187566005745747354047017545547208,267203747914057069894876618,2436553755900015486608018259412,178940502614072778361290199,37887460525019159251756036886897016284,122302606976210525231227183333777128927,3763492480381300654491941322209,128623563351684304423847698988058668094094846770661,2416686253778423729694073830887,4209121874843481996410426244584,5002556376946000352811540720803510617968274504895884705264,85080896402660028639841881043818790387,20771663611648758941677901268860404,3525789856442185996880531570166,114633653751,297427631382437072156179961,2476107376105762890976389381626,2476175091301586310109243391483,166173459780890634394043350048433978878,3585247971820223999]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 913278110055495908154033082631396212113701386283439825395570017140145355696043217282912425187586822428632317022549792646133049224688408742051583844342918718982852394486022700818589009559503769934512269763565939077320095329756348013902137564710037939360051624538808020237082040014882503198412115977097938001843172303522607272273164559133342427172984123496820843054657985232598734867515028424235695470329826588982194097555985581321115854011980797081369498242077463056727338882076715169661237210462407675596844654972474839747560892231060440449732344694843131428558689064800405705225245272042977270928221586418751326069266011058001586445512243413629590753613373142119078096578560740938425637074807222759186154943057339157188483829439858242021101545059193020343587557860683132817096616579314475545340464029054869886009668984880686882665297886477506283760409236059263640921125943453936602238428790310830110002490073174996050454184200908893666585599840943356727103510935134039151169350215741648891491173666156664001842327469182198066129774245855244256026889007733348344639808230409434729720156087012627190888764261643527811427280340880182456701830935772117049410137021539867250718185783221522604655634082815117015279565895691200278060597676145630883964397226563175264460445996362442255356510593120424768251604056640566026191295534938235651587486897814861402625736923126528547334919951986538838135238760771938104124004062240799665406130701736668751160815007517278663089728280814492606071176220018112097775446052252261313247544373601649996306262629865055937523557816402357021863102901335987638195892772899413855201886356260987467065964718256344908386239315543744174750062192850845844075741796711844093509288990170101749028532838745694972351291588177472538039391049514562567268844348478080022793032666215127756159270814616410324858113374840535567001305603264562990719578228356283408930531757402864440503280742412475893757185003901695102688672379830288784617658951407358944180889540272596565936043653407786256351329627895815638876021762429252405773978738856769394163698156874289285734196124161104629126691243883217645430903868873405197599938609676606215245077257915940977231478180815218191686680931234370492619005221998340132508009658041097264153488525727931349740150028434542123562305029885070250912135728131004131406248312380710997950886591744392072571016946150421632594370041326991419169794908496420211377560174269285661265728028122218215268075638039686225324157728668088369424514915861309628407808673076704021976705252872709353212774897452678237784273613388298070985126024379391437570060548747741492205409733056227292153851207957036580772011903638168635885319781965549527355369100220467363036560422343997672363709949462972172566786345622427492217296880341154534018904641889846005687496245815957973293690919040594848372559509363489008517963551121128553030853648758856081554850596876354853222234321129282975818086488095616225089905746333565912204158424285477259387143107644100)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [303463109778391991545773569,309521907561303985727094281,288967364398536516628856337,278081128271184132114955794,85080409585234804917150802399112740384,106350248047708567896282029534594481700,2535528505667036210634339335750,80753496706166171644675327202280290749258529947384,661566994008027536322992908409903995159895176674819854,16876549540894263308899413710618405,3397062224620361103849827090230,6735522032657550489215601618445222970928086843,3464754697250837101217389992034615392645255230029840951136918933552963,295012731618618142563155780,5983425363212572354312687818856997450383815916203551768415,766328523929345702350057028039093688451859955304284081,20762610050439776530424116051905067547395576416439387834301552009799221199,1002343061555153700722765955755515923207244389950543665572583042496522229064863556532177223659,575681664843894922593623902941037971424569725427935224135953179112517274033203850495232652528356180541439]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 17771418875044664389823081384253561188869146543734958437185745815945363825152633607791041536915214382473074190684177339685500738967910394212584938170883525678814702475081589610759853835320588827826684249894430718497818266457944932547147598905370315093873115728249169242652954898012293872985071930952941711675708504551130533948535442348042203287641864816230954450061543244675436646097275575590395423681891065473231652010634712116947303337115445829114011110968527768433925708852068577866220627317580691532471567239271042771487858283332358341397001423341170068311802751333933986176734129137457320331839536100828257084109529776702272364717896302858076892633307032518863770029707462082322620349649487571601802670385246084528862032203386540495921765772506826496227508793746142305865391901451083490467978965690718684592494216126842076299341201046102404007412596742922434559199045031359717252355059121416007335373825430908953574271740033398317092380818086606693538523686399104674592193465847038690684020852714678442459284593043738675206930762920222103069043059937027953483077647685954116806778494329684178584155235727111255072745965318644189458406126249737532149778744611267505341139622438069123165283204990312635046722538602686986894410093073688991710400072812339651339378647289864704181670661354611346513369052306688954326883121074385560105322062094136852926515538308670321105145461675145400073411923276016877162122996288095151194332259443487954158020267181840637433434627844518874436923410021352413259994455891726899831866862331946381362366035345665570690334780537207716439310407584547032431470813339087184428012933505425661920683780217141518362073896192681302759044706521873363946605895650857455777398091552459473135558692763841719887684812863395014200940204675757308584857085688533663587098630629075386481078686295642535761503281036250387015251265720542887413181610137073754752728204593729487694042416068772512205790547840854202881142403550985531625421321615567322466994174137681965075570677646558420764542168005025041610449699590362070352364831308892986728635708654503853490387300142892476324082198514095169774108389212158046412886166985252796469397389002360161119653179803659864481348732850894465309218947900822277008051267063305534997589820884668471895033753515538879450803515539232467560831667300943906791793196491932902428913194390831434260670945818559181400245424844783606587902151710612366542204357453123398435406829278973439721009299145925360737143323811872524784673720555642309729356535250135667549469855374779336661156903963823843386068827468961167279582012086311548523719984974829563504524892700511222256375819998998080874849903764622930018719568771211117501140652883012207264517793523332960411148943508567805915002204064189500497437381448124147510592731008392959348795444855123544735915603837423422774076980129090)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [99064266810,3496097430124626995241842917435,261155131941134673973362750,2535528504485741876639500746817,309521906696472113339318338,26122913731888301883460,2416724941175538743136236748882,227297536119247087384543316,282921259344760264836661341,253228318989209753544558128860113289327,309512757039433114537934993,1465880602580131108274844876951,1053649150298885521412652913815288491067893018866237677,15416493375809273989673173392965905,348487031187486760657976395141842164957511,2297853678904484611162687848777,5620441195982423022256915279509802869737046348,295009779274655323624325453,309516889110017677432471886,261155132914114527249056079,297427630913871382464184657,2069039090078490595482028491952406785704277,5754272905713696385602197133959972303593980270,14929160878052609899862038583361914,27155877354625513439614,233955243335930953367348563525986173336,37887460445774071480797131711516426650,43204534797146212899583783303607665052,1862084287411306759111644627358,233957190397717168468999838625325597087,3138925047558015598279780733302402575443030538994158059958,1862084287411919125514053173687,1862084287410189730055487111608,70708609040862057767486445787786121393879226789597386088038887,115391294446683339437690924575263986792080860153669659396113928192025948799680646286282329578943988223]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 188879417012104931133009879017271270320929960266511823067201196938653401879716727062287377304630683897148879629459486244051201523244821520440828054215045461013583399289696513843511550991852626126529562273683565003302538944124473359175369851367385678225046700233078115876427239750014008396983936366483458205394512085595724052139720955106454225026991111142317747309054890705608376750297125409114431531449865307346973600579821931729522791471600545495793315373593496312012643774321452207569345255110724208573103759294726363804866193733552233022194926086045675008688822586600993655271405864278486089346203792321375802538913771200819281644157103077387511713917276189133456571744712597032022920186113963002901604490576716067605884984066254723701379496278901355596172019683278744978725574519000269412870226707297138535813873169487378080162915644781716491673948489199734369494117666859267792563818490554429162569211584906645322934551167736268471770261960971778826354559297992216442313602088424317788542636859391820801204807238708600929881181506047898121142466620154843974684143309526550827328756052974608998848118843282232271952432112435118835315317682733910523700380861253802036209850491594362521880311370499343192780294381225264789189709181646205000243560490124291738830887585536028423944095588438896898376794937551944655765660224911772121816561057167538651150208197864442819021027208264129607097938506615038742361310804410127890821611511988566757706258358394670694108962504148094515222263353020517932600005034072881386754943710829961997491369951449353703689131723628938168430698052749007204504568855637435134054199140123351988239893653463012053390030970528670078197966150513475944017923624822586254665304466022189811105714821997745658794613850628179728050981941999398369004241579868837981942449133697311195760953104824577523997491435566178222871030377904881806266125761397888355471720367564704907241476946248002217444202289088948456524446926830444623652405399529881840093715479135657196976429139111790539698997267216809914189102499929094260072374047566787463096217673626071762022338464267777828026478224916220488723108442248070496698022140822397808823619811582995895142394185272617251008563696053615739551915673577740543921742065819180137358379522125292906250549748601757799977033725793624927733762198944811513248974708516505151232046928987575689276874042035071449792692616639638190999529268626069527512986785261930083239551347704704587510324336803758872771364904287012336815069488584713942259712221117445339678333592078383286399488542033241515098649175140846637857421224586234437266117339825300474984250642156611221128852067344657912850446531513223383425931722424273350558973100644869182477617081030653099581217378931889343510840429670591391883578237286810488780836630448179989617449871470582370205248854673082692445256142986963837011587179829629788780370538614797283269247660712882123688886128740220820062125)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [383169561469484325961643887810118740686824629816443428,17850540996659252407963183596749350,146231631844632595875175642670782005800,282921554708838226303337035,1181540140797964283257385003646131569836626,135591316833763334302910345939595608691,80427056746302973590760540080161866362,675184026379708198223428359826430343955074,1023675710514405512932405553099498145333897,27747218061667197403832,20770772142470139824442782507385594,20771009875323865203289465878889212,288959394504172196780884733,2367161405736433252528250471166,4282244030259369946874064119932681669222515572,30506011840789780536712614140756854,44214706773290072645608343880564952870148706059127,309521317247553995839914873,2070073923553399467178153263994,1290506929471498934744806764433229389153148,309521907597321788165473150,29856974733472189069180194777514885,3644784427818549221701916836742,134469569977220532463045815274796621343597138559883,2436547709794907636436384301984,5762560410695078524228259607995243476044148329758119347158,27586226269962689858565979925824474,5738214091629763980142452039135307921756648584640572638207]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 30979011309029230964202683648353886762416848181370227674613299525988583659897516219152851759469998817299015278903892843101980994404389430693659164800326550695076295302115175134782189460934873405305930899034931520750666112736791394270097352341532168476404407180285650114569000102829912924194644226904837656455530141859654952839968780578257692801025933825397816829760491198826276480801498621277457688998364821287799887316760000451030244870397147908371907668543510510577493890959868440540051676341614026104697268060879738965189752654064889884690520768274336216497544623296735386491332627335323233969584320287206841403409554295680267988698235622083995196138301062610866433242230946283912996228493407158116930123229822423810456977392557295946410150058248330526858902447645927666037679465825999258261537214717587275756430926986340886688289030356439995845620252983030356707845922424514747252865213665665414185055444068431434408351914400707357195641078938359085489549279544246446142196293401433859449812022343559817457009637927909213050015915572845783332162637907184740277760319095129362541442161600726620996991085119181594236788624760688574244830878539828736826345622430455806010627117625534725515248065179585033603630102284121793921064400218702943502388983832335357912450634505576316152512167566908274921615847658364491341987863089474337918649454525164682472351013546251928685674661268405001596970950815505776132520923553555456909925525318791010097551633277833597772470779020256956102159880366120947377469427324708310110896019007064355528230403515897424614195213926749771114195586178853432566854292966332149573302738354600214714276781264051742818732821134038752476824899786932961464988923371031302667252889051458694475925023215166441799468824239365436564064948150536399122862578459459366802928615872420185260785388143308146129585402772774720149645301301174344830636242658949124925127618452802921627543819223821974101034392823465526037978956326157258086037773806657430720999690761884087526567516111975259739917179579970288574673898403962467517102476382559692052718128996294157995614619191016703234186836018988100685477748277931396952302067722810722187529472632642588369551698711832889659452987852964768494651026304929625411019924123473380187293803137707463639072873781400248654726543811263741687306438745960419398750456449442131442001544395621871328706068521446881873397996154358145196019428655090289666252600446848672667038040790970395642591149686607926722039207195709666991282396489260019270981805056474454675998644814970290103142358819136875155776705294053290814908844330105420246873590087461222121496952918482010512468540661151168165767681897487934187710951750849426552568835687455666937778921210253394583094476630750766511142970181878267836481027064911838444815474008097903460629592138120624355480821421738571864862958533987043267352559171925481801392105983868)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [236621487644028318372981568469512668195,29075095441968912057380,162184964378315542895138662998074639397,35080143095884758604822043831431377371866622772340,227305210901653616742777974,309521317193286483294438615,28558900489821163023976308568278232,302804980937319702625919282609285642430362726347250740733646947622,694457719233811179777962012922252533239628869246141749,84775302320069925134352934378095560781051101758786,694479276606012826699889041963021801835941771682301254,374188268309631017236257361328196182107408533219886446,1393958755977249834673614120318111794251120,1393962748205130845728425215969750805562737,34643504541972847946087474830394777,37766084870453437307679010792591144826085395291082806263989759]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 844981124865126263484577758756804767022338332486805709022205219713523556739910607462736290740116128694941718050169326930968888249683080669973161679018185463637745818597741114464293939489287979840592915290172686760981644200603945824715869447296229335208882894905910148483290769039538843919336698349292184215441956558140399736130998495702247241054772259611342011918462171091743618509195583142926225913450090556847160479121207812189660580868728134018987287056768284222837595455982187257796481798769229626587529665990505206346022940365539228796112593337641431107333659206769386655634050580112892978947097749444532973627177364789334067334132748604113632274518157122052860529112555581484039556227503705192328110116811772306911716588683470988868304287548315776824046531937845015586652020212336585342829175212274023080030037761191795605934370043402145972563222861355986709368392212797029153947285828069960712821149749855183077066040305348620803349230062792119528096803324206582754612730765831068351243962742963973698572179713035140072182442831100996978413754399532938134991684166506845329575520319415305823259619730965173701560215983147853226343816482497499075143772716657877246270245776340310974991001161115646002672680268471758925403194355332744808114119170802547869007388856302560638666900781291939808482375933047496931264706050160422229701919234316641217385909699810184441494308992781492250464880838721563875242854831862919394430595836715262192460341239627076454040900604339664381196827519133383798449604663524404671567525085592062848312523959061587811554295064057636629141460082209164037125952780638116529778543080251246466559917142796452741579835378647492653360712882913468655507270140089241964837644501480916373563371028637498961706421994249836650345851004873237208119299069357857714128077683051614804015358476549801108433112382472586855126210230755475123358782913143300267307415819156066171461282493140805549004326173436276341072456647216443125377606451448020053886928725078253702820423228098861769223854410414792624846775624743653280841570258974890126996918260024911852015310450529131738934203085022865041326871763612100488754853121745922526526240953335301973450158580912676743100875550435252239559837135145145522942804607189488887407729803677847065826350661153655029448665730858166091270820553705004764632059537538880549792184813428413389521015896197553413644574372969597405669785627010962258074898320929553957099677136607269000535175653674471760474449738611160398462842343811202013695159390301137979112792836147464866851633736833103034436081914890625445735819098269738218544356776742669612065607008388923619410707634250285053869230486214245574978733217052106298987392822241513862049800115939746319091737316417136909505441387166491537574820128491486829580358810607020952776750143897600668336227903079208)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [1393960087964307098277453822588628918388230,20771663597138697861373962836723210,34536322565486463108620,170161468227340440968850270882579367438,170159196122080137613480484889288033809,30830530401702795198805484865242644,15254711613433409667950555734681334850286994966,178940502614059584221759058,27746569437756197062283,4103799943088567933607846240584900124241741452,11419310161540560920952526444180803385414960797,1143432118660357444349727765742275932859284320897419009,46407003792651241527132016642165297257815159785218,10061125052635147214813601842743046,696978715322273232442685178436080498788104,17850105091843567815125831564969749,46406468460427613822753941313614174178884056172313,680631866995914133150873128832839021381414,265987294922151439010514739,691536856232048346562072438830242864875318,30830520495764186554722439661012800,162184964378315543928678748691175360356,170160332115212391907878313500628928444,28964152526570973050110250131802045,15542981635176431519363412385160253811121106912663896105055133930447675962630261098495]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 15803797690288881693406426372912200370425249174440807713522042318290671805910974102111141847875655392047525086256931617926496428855408338459802120892355208096882278355919141680522916546673011798367384035024439933909361905416726522282847296549114976687772937955340075440941000699614278689280447800687777017459918440961863879489506752919208246406102610483900035090609645654054774649413314543224035304018178507263425076484569974810295846661655109824138798221430990179681609097078578095857246125441351875390800004227420126665495620333753222009709297061740045786796190897217772567055803367353931582562201973644464474053178316034170800829726071008536663914417478135946555623291089034064753463796457389441451242797431550782239608062051367446623082852599648035197263317668803509329681053150601124373027963874518037912732612203982638690148123570029898085576301404653077356363299619261921129264005814639351326778810438627550365933886904805670301197004957742329573877999762488275556554218940234453963332998065347900937328259424806793853298265297089770844181962250613500108451670838679355718734347647168093113078161886393252947506217255458101673501425501063185465609054984007307331343808200940706588115492032337991918824084273242616133195882346673943690197415559646073423070196037463525621342017291695303044875785882235703667875636804047523351462803370841834908163319736173683725747393697735687537324252298032998529513840230339441626041858013483848460243955105003367149125447862046739709862976224556552863516280651194372479451736192392023171381063215770679397544790169788656477193161185402971404317224318782151777280488982927190225393037175668214211826403322430367615753365984821337202897334273367908528351048167719461648533961963299240816769198868415906480076998059579797655214343196718731709247661049961402431735468891201991844145246055048946053097105591816130911838956973953125362859235265843981553467244970999294657330561171325758318961004652361727569494738896482226447113014495982451285753738439579797316343827014583181168858370420085280427291330121064480407473445297754486516610729461906032657557032173569749449034010039104505647046767911775025616165238677034361680163120481958012253797314011145736821953885120709673975918254849829170149308342263059685488729444669525077109335574759949796462806646864213859332558247876212473700204379541372288235171941281093496962718091710268255930796843205779638419907246782369400556953694556477200481449828606515915095284862600011417196642766205209650210656614509258599471078695362331345572446320627558146313803647356665188274567266206452430431470112509601358975288081753808666480031999022788961707660321502423529754441420631094141293326264742807507193022242632947043387907823660154929228127006396295779906645472213590235047507354097698976136378753644777159559511700762458622783833012970595473800678138699287333282307205521072272918069326231435771697880)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [10304662541237633958188501883734032,4060590835221856577763650652178,3763491271455481086040643913748,24989077542822864854470064651552803,29074789135630457391140,30507051718885703751330304679921740,29074608980639240210509,1393962748367875472442148667154574142261354,309521317301526822622414981,284130922385447976535476418,34388009956583444465860,20771623995141681014752196869376197,462826558933275565274078417601607141345549,170161143490926251438615075308177639701,49418764411785609129883093841447243932388481971824725420329253,1307417024586530142936145742119,3486193907448872413047189719336,261155132914114519732603178,19482031696802539784491,222454748174145162297133356,2139382847946568092348486043960,17526081796417994928203347501467963,1176058399999562584693311594778593312557407,2179001759593721839122942970245,2535523668783436422144662129032,170160088815503791401106830765908248973,20771604173594680392864454817106328,4326845506698969310131111321267416097341229500,2535586541190810320817108830653,5352707008420731649718831431777835268073245128,5531112970008976634851117177959022160121088471,109424287289958045088618294560234840242265045451573588482108386701083700436627257922079231]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 286036068637759845771785252946708404798894175064249221255338546666295491516940501792771045628162104268153891280352798690621234061732106912521327356660086343286229288938959947228181188117577764324266639286689393570460283118996158857192020562341818260299534388615624661886783423806438729905437265793040406270322147171773545579543038193561411879787613631769834272010020625778457466241970794491912108623704497397530607002574589635903755840038906964968246675145413650688807772323435820188034907363300107390851243981039610475786226882898155082982323358432766119133422031084005349067571759816730615261672781591635686816645802883352627938708163056483604283673357566541507687374839194183151362977996119546193131879254635346388480409132897935099645099792606725017177034022597787021042982081397251565156030661259598268177004426988498428249175640879106167382292234717740791000040146741550725784001204122595845070950831793938656917538598192739480071902522357002500157883535344729715995212734520099579393989961425898467120006196069732578885880956055454565065493180718291346927735136816244635452601870641341094891707083350428684146563862752057245936570341508718514037751225318743798258745494898543931156688101554234193528091236693914317666318378299763857408134082766305026066932574103723898996344281645591713236251268784859070803381484912708331089359499062011990579270398506017793715655113018779213431290484639540680348111230933162353964829141699483989504138116640176748598251190679677742474174950220959362880796492612988903893668997425238944070730393871257904800285094498929572610750556087885742221486464744546575029177169905620938335860146178920437749448957258355391802928298743107577030501059491174547913407923047261600647865556522492503868634920860295385914165577916541487898429390169523202638396194383703955394067886097388329635266281292763945774340225764233411912447382189669949000244509072099065342305315516883146925083370747934995964202472950607488113106649457614019379935786621939992524375202420830368005067908492368196069360891300258821145721872519751978457445812099912818519690355308975533678271205303279733226924409247393162747812302917260135625975459163390798047234773718138863045707560825430252457602083804275728304182950533381372530903259026820638294759664432890861347661581365836294178259403008897946030556571659295674467680466280919683161516233761268344538696780016907928240208523366029850248658352160190579305935448157513313230083316209759485533151761745705353154018990752194391579195696227100139501384670291808460899986964494759448180514513376270250671709613026963341195364723129124190278258915903811753311096322533779264392955616201404962788434559272230194522296536163405994399980153734360941120484242920547778700273801418099595318312667165879228019766767737792733159831382528469579765349401422096370618085028594206382785166366169216202982070389477073326660655943264459874273922000816897354187308570029428541666361576)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [42539920799254963888951494402373765666,455783925712684010339977763,80425514847373463567286498155462576683,680607273762676190355332548991180666489499,1132582019070772789593884838958237592603293,1938453072505124126963317885601132298521246,1938453072505124126963317885601134714440351,83968790560857883665128205353010952274606923972343530946841257,124961793134527297363079825343017142959,1188538506989887027505585638064,3783443383182509027734415428372,170161143490858551592716656074394094361,2139414289463565887338894281524,3367337155829680722554127010661,1140460885742460739248230469722913462976533450006383462,2535523668635592042461983689575,3773392368014031749746109107052,204710522983215692695272933786911558510,1871978128940227150820040264601,1140437866957857393374239628678267331627118798403980192,139213606604894694710241025481186308267317001374631,45677278846390505033722822427758323011158267841535]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 67103566033937983149339143826270231696347633091240985258033979343090568510557263885630139911305284349798690778150008936754491434406358987533283597759497231750999320152648674734844138777842588678371717916533111571489241210700835166565911417957737067344304464744075188860803834649458731025805498261883590001731299046138107977547142119649359515778560287278996587460256443112224259801553142646880851639224905995628120585871411142111759544700758663204258231297040222676644435572971426850429254129031543134966860441808622819842589877704891620102795546709568525727651007539880097204789824688947565052732062557793939834165327084245607001650940856893706580269844954068219587905228291968129151970172893429937768974643740320555596020368094129629854843481860095849460988644352455305462950204133321814513948962283873236717836065986745756387598539974723294732724277975616999062204958737245011851000368186603224252707655500432848213607773468803223192838331322780516795303112071783989329930038987246114173037296723425579367161430784748345649293579141530696169828163694130246737298158829869191665553565310081832258122474721070625910677061052364558011439312315019854567420907051949480776178145130554489164544412621920955306193055932188700547668979849928465130556708337887933586746368770584790600667823916921642785621398203446568175193561843388807012072503695358454150137179732757798973267091811475879983042202090896421581856284117726079582955887038152892932259671724667017199667541651805438446314092703245459178332621000059810466039543400609059806347808460922212586894154601912300299001972366587669976724690634259939582637309726200461336461615768898588722772129499010960738576009279430580858640591743511575160252154776263150597019080064562386142711641210709167629597973077155119020064132147611214952348837888684021200445528487966135729604308772591448611062532603413561215511235540727850651717064288479305349917353316228909606406486473801300936468719002679979837653642360396497852164660598457436688333169431309396221080647600858020835205569363062335542976489049324106874882647003691893758636543314633940789943314275679006061115575942084112639989920095352790639577712393751405843439802177672182446991718506545440907016414392987595020793969465489778823383457598808815815416925339944518901348809050845188232795585084051566900799645952291347874489522425895174785072606363355012122836027993264498976426660916871846023770633083592868775793278728265202575661627668840715754376557395595143696997572424484112047180899509619206916513899630453482249212331311364542459827413169750746278074483568138508903442673971028785138673786280472633881877210475343077037488591265824788956220935664250932928759616946423231117990145216858655360206494890717271733286122751111802612900994086521641907773971822524482168449736926530562335196997882972776061163495491857166591459510484310115001431569021783250239744965974558926499776)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [2307751163739633055309863341100,2476177510334591968354629733421,2535598623364970281461831846958,295012731672595384574823562,30830520495764186554687263879351455,83081942597982932359697041791740202221,1034580697397532608596266224913880321641712,16770982599232943103752733316568403291256147192,6277652540284888409759853809747897903532686234708569410812,680645826161727565198400144518654738713855,500954136062493824407581913666524193279349,170159196300359219305725800727160966521,6277817180637924508931015726886805504307616946857039416707,20771326824241697713866615808118217,32342693479035012015116583408212922596691385651611028622069200,47139003649056436141498660169425727507212814962152,78926842688775135812252837209356730616701289418233,15542759282701981629243286537370563269428481493721219423216951120989963476615909527039]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 15895190516258533358090957000452662787843833941675615525966764480956351366841005349619327681083862301087435076698620762595233764267399895339400879914062097412004805710078336458446267850752648025853648955235173900661527380851825507821055357451875757209772046180433485173939159972897381128353005492359362528279698519685608275008931956061925432987492131612478862114692141258080506199618767853022346766676872979537581297173327959493975669318749113696551977015763632370594893994047513799914486836082295958555911717781502129207178346877382709052798378670065165631109400352653828258913388894664465881998064622992044429114324272653896889218227490322559141535754905318310923089200600313443786435098429719754708410348200501947369016723159740940560524858594331484377348000147634742882979658510422456281220875308068939319065928630416019423683915980717133575443742537168966992966692982176572375484340278232290113539833575137049710861307443922975891584799157389887004388258802433062950760404504006577537396694935098804768281557919247059963247443451033982635329130542234263431194123547024075611392297003784744626909955961724302979902866587157761982675043853005323917591030539907644653617873289696589977036123629052128297020530062555886851686862665834549648275776745714135374487429197369316825355450715349194067435244801305125570133455617229650870999069371762585149297585303985751476215134995200030278192803098067376757967315803918961928081575109034488140430101707728795165311230090388811224199722063527102101306264162451690275069304487093469965274548957350993944898843934801852672157931003961864043184694335428766787748806387515905442596658481079322679126766163818489828986074519969548161871424481792191042525938162968252751772997464182037786880135148404990207279446390507039198122687842507036008415439743009781411649680141004134008362727715456590822927983138389174898668865245841722960613933098062650972091253395031530757463031212522914657033809172479550745569192228597250008238875724089093555924146896984382251688118783619384949397513757660698721787507453315837123276749106913429136917558220716829000799685039591770830875362894568464120116180928236695824536763456463103678217286197339723877008586141975016006350565036873807022724360637989773133615251422121167959144383733755357183557646433811969289962463311672732833215579252707313325262478840557219042844855114269071848029501507290695523879597988543062462864966702418174808731220810911648666964219505545899168534149447600344018919522454669005755706413492901896745976978863960314750612982462844661013425665408887083865725939070794664071733324528265830882899169592644250105229081969806062263335744781342667670366725207148886088487859811156789898576341953182938789426896364608869303446131344767460301896894254216901650466350452637472852454944563229935282260287838789716764755953218910282306503264957016700656572239664439054493586290277992065719622)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [5754272906378229253856242677447555280932097551,23041728506159402168703226862947882,253228318989209752806562236530836000394,170159196122080137612975870623984701073,2157001445749008430326091039428775953900096511772995485481301027507880,19797929626853561205993386574237411,681275849371350552684388658134743067002898503329339154915431468790,1822441188097977417226865102583,23041778062447780691442246074552056,467367891322096526160732298639786424244526192121656971135576887130,76334069212207016870063294013049602827067410712566431341530979,79292039670345604937950220900294280589065293320084,3451175971345252235641382512202377840671404041119557305150317774688152,79292039670351586463931253021722347720836554870722,14929596681308932978015984126218192,649560388979454862098076004577429199095181394864951256,20320426444038480603852598172042739596865958222138585279664962627690483683,2925364863080555675375735419376828015853268026489287700370076637253631]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 37060057315687475526522544289365235956587420678159575832771608419005781837054489688324882315009671694615295975604724987683330189453441903999724806843784882911995366102783649875174707709012903463513302267368200396079884355940781938295375050566068599894659423444512252963636137871145773327406955890619261310969810012065271679124671213990033378609966892638322237950443015067849321392932709363406775961422107254286228815962266025914050665646332992476769580430709372362175079213378453574407720077074822047731911193216783283296953618289264873183375814821421233279001143070024548761689196421894643439159282347817799092981818823219068486360623667419600389432364856288176604348764487362256096610386782521173594884604303581131258868310375166066596005057679999630575662654909407438451271636160127625954994895812622655113337226891761305126372211473868215281653160371529234870780448401121620200329258342291312985044882476715279443071346298357020899265140720056220944425932929576686746466213348933643399405111971538149680781380835102053667606067489381856224135212164165310238363576405176892532445849875307227676486626963594714678517233519737095185483571997152030769210730691694263532623467059467467903878077919978429587676696855425772821661435267277698390801344487078003479843961409411331963706904942089032906659387618834686271722082748901443722323576692215853985287532293448954386695974778323996209533762254238395167616442222103570508122702060147639059205328296852625436411852990063176166171204418954747932080879732882498698609224049515748882815334342835951484472373109486062814025308557367565535531059712952212431621323303034524000167292408468601004665472963310472441455409074901791687573688882515135877847892169062042654649779939796544447429349336477999995672696684188903733672583464323897236264129891647131254591644262754884601757277804492828129700935242619281101938833142775383163191454925242817349656870074239109384343305035479286457133920289029717494724358976633568723003187184267403453710736396841831847882433731164211592675387107222035539521774562015922437103915710907865578175474149777804219501285783739839465856872195471404250778931129040911947995275440005509052872479011354655221106356896728379551752328977800226361762357758327074528540346910423950102362252693203949539596936587122349269139565264158139921490884885435408945678060559789602695619435632265976482127021220014800162390920101467399730532141519375144887160402592137328668790150282321182995869745514108384710447237220221992016334511321807983701409958823779272686502712239333722740916511948621814118063353548204488957889206426804232495710895880174807093547114714991015473673551643253611742961839051714016292342255606238062440658045989552177054326904223904465046094989001871263960100949530507379693486246150220671243836348)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [9679204061319618926766529093433666905984651287,265995558306801545015480354,19797771156016109621097509833822267,137396409470041825716845828321281601306563267219551,696981374021534855929305049270319038746722,2139398573428091102713608950028,2139382853850444941256790135065,5575845150103151381350846863993904502214414669,19797771156017880778713777266512250,2139382852374705366970240094669,2139382853850444941245515846094,5575845134817029429824314325600123308990452200,261155132445660990427255275,89161457982677061638470294363525962875088365605362,1695003423634659364670557553833885769115677654653645520700497421420746180255214269682388488703]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 1693195839846619280282192764049143294182667709547233107869965189392513550014302034494470409332763906176939573168995800730951787718902131524141251390656382540015335349139491896779579393542911387966175009444812972241337284329160827763869940683796929499762151743549099517114346743791451967697196463585614796321908169391859327996522419025341372264866806119657281132391626959770162809724524055776197749077830338911249966790216833704767131067973301001471868119883075181806029365544301886707711230443545604792964021763440441356270368800270927043278925777961525208753582723011129653489708975574996147090947003686461793595966285674869075999141554760629272791941536537939408699476420822867233375135718336763433218192215422840022624605577373740287853757336829512314193231216486883336705480054525914825288432691935335626431759119835023758347884925621301046332326471074747640774153884021407032083474706541166459862227325879134353289141577813610040056680902162420558649521090907463533394654544804742992056705658598278967892867437941077982325161403534258318668639856662560380090796156690294661497383595611993269147729901088125636212739177662691397995339788368062491506509590281113425561733764367529355039353215619472668191742232133917201903609114131895694959476527297972089422326909075131895913117902325521444315873582853881450137639856659454764054731352145398221142746426179856577137119682043323816743065877112161120556940116576040203829093706860153636902810882090599644866659435871144969690360337481832694237427035009966237165218600739085216844211037339365926911057166557691872023611260238481063638578697015391558406100613037933252280316359915213118629910579078920466310479675346293012946212328528315290089444159507960880730972414852884138313595447949978001818197366241309919846467801707612519463366889675914048619530760210650809114762828062170573642778126419692344225405660680667783892030964490406848104549791550239744117290696378491843464937097993592109286351831561451088616118122477902961946537742740059889847525073044388405063178395949385281598137800396287163982135805082337465047071533691023437414297584887786942862989868932593854164907111490035103454250036928386915625675975111174582758094586255611355214473893788899107771114513874713063287694055773391323694216352908934477590821440266826151583833583579806571947839047477258201120446243769623213186495329675346958638062228270212828452615671756549207104579043144956598891456047560388189120502902196606558605177105329217670552585720207968942193861974991385352672016778936766760170788719575382248882245448313464540845703799811074932900788299400828578846982425616105103760814459162353995131064169895556360045823995057959692697516016762409210572700758571734778865668277769630198624442505757727025817148045673376251486587755920435307360331006153766695593384845298464125432334858300)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [295005056259517751550956056,2139382853850444910459190268443,261158970233154638063096349,680645157328483340027363104278012389151330,680626548136542351205142450979168464327349,309521021757291680311759605,309521021180690184077529846,42388365009856058952984241292279078079973869376284,5174360963117194696409209141979780315047678750,67234651026253373708392328102971554607726705431466,2535523660517745601351355519929,170161468306616958448945057085981217725,277818063226809448945831058095985021887,680641837828663489052670360903226650940359,15543078024860010440872030878525141742844942904444183841756287199186048818258626401256,231609911096990264071107370831446837697091485148596241783655494118413384733695]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 111800044660837123851548644062583007414520491644639044812797107746010680493464442759455946595591230836812663118472683464201551439383499422669717941675201175366266675510870049729298252637310500854378446728188292837119275649356992928796214902760896100634152019892647931240433393340812170028021636078132966650358784714825241661571875508058449010186287511418325184435128104793008616109690333334995292270335256870111673396138749887179599420323548585623060390155172746588168008035431079366656970300525353803483688639645531100668382845686047744137659557378850003848470035307351453909961774946013201745171314077913598218045501806885126472869839971394811183302500396860091391222143293052217676218507586078492887635055220668165571890921814077365838610858742896390161997638103968417159239715022096797881921638259690682193193173145967018140446895387209465585050160632009124525490872861968870145649448073022582327274569293109250121970166342004387003439128108413662646101497936969135880728819923462183781516851511872125892730766173312954342798458682455373445687546915733354718645988139437281112338454248976563073917540040820488987964491158148618210750820832151836260300532618256715420088008335322326270995672815244361335539591501344276318020502048690155992471669956108290246413044454276189660765205685338772191599326363087256608052048285329896846716984391242280012182247490985211081004707134905057601122321857521546770848673223330577232609547019563548523257747679353205651236101569043733351469876117802937864696700323888747454995283314486562771920613259455388875561452305779383037716036473782208446559063345690298173400723642039389031979746881586890473365749108917249174596613883900258397003219409905224191147953179530057577488953011404157643349616911087681329747154458289529749044384094553670715663766281710548772161410089545822868976754307288951837297542284596956166781005107478226820763545064337509947159025455600983872366132305231014458177941141739055950829640767596304728232129248987565063946844164879756298868657745147176382974851274270933196503102609745134953303095888108211881924935603822949162022849394059289093440516884034974378984491144698273680427638313337457982767791806418463823880759230483363597036455155797774868000057885135037577835621753621221695107554409062115167052931980913415905845245414388249886243788914392365597752828054365697167531685950857293410405104596045754004040877527046163476413523686989042423154314507262833935178421797301261580382360148704760580656406345506458087610704381890126620044607844223040960327382582486132426296299086355217883328845182939120058203776833537213069173786280304489316989104943519297663028408734793664713905435828121153031875835307945161561221829086112106066411142596496653140080498371891305605858668312917089453143295652746285769837777073352899279985637)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [680628541978536028578951806689758884844561,4512041061309486259224762421551232041001668866655866868761,83085918346450797260202215567088702493,22286134879614078047404,2139382853850444818098602661038,2139382852079053137811956061512,261145687928841642823144777,5575643681673718325934999372050905346953368987,4512041048884625788719914650214001972440054352905949599167,309521316328595364503639502,3763491271455481050865130689999,79292039359988147155841871937213937271966869411315,680645826161658229675129880873460645156340,3763488851832612105955277460982,421286129339131902953772552241197579121135979833253369336562669055]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 454589491752316965675400923888176750461991116657322380518042927965553580654496718544660520627946318973585187376269768709075571563253839251209868157437745053953527885020419171156211807983060614878912316273376712578948660285852833129673055442489389944665333947724604533213504770384849704839361590980510646599215493431107519587717206672121271241134456869535899468105690164206410952507343587151186006635600888850712802146341534540870502204097104039475021158105510396972272236052278832483739589659924579575773470393851746417169268372060042876107299657112754603042056943182520018927345743235875462156770736794605634298555770008376752350317687294772496420562070904299276038903320016994460075978935487901392021520062092058268066985548798635431622952640679357968887922467789430297133310057806281028418792293424725840958763227681720959748497489907422245451353379108068497454487047926346637269367729851170836957657669641783058399452566931866227232875661465671600976261322922851143917964551177213603120293729830463508148292857897370215755437591695981880535282948890826368848695867076524852491781276523271881319600138388661396908233408470992955758674556664645971381306868525493992859123965174921395746032940678341078447784349236673472176966196912331832071429132982278224242916411571761976994999040727921697716330520315345603485353034994995213134343061730642039838288256661789514024811441959501103573204563382890297694640458970600838193961995352912069729811346592434768917720565961441186397687011696530441486097896248124504248021903422943909003397732599796355914594532785151929812283853045781817990243908910322016571947075579033231701892792573524141756875831626056154379470440874810135690737999902219128544129464661431916248923698656451445481646881545423972332949066880389372843034512784182843654486047500129685017557448089260887129923684780129908841383425463334771049424463233886041661359417685894467441122486786636243689275970381151284087510670471392050300796183383079024873546144803440870423421065078676711843656906188789195655911640872046014986145479015360469188304746652335392227755435420597722967073332616841651356303127777187461747943660719859045107482738065218378691141448356447785671741609905448232202729912201519056139884442694753749522509947667121670597147805480993063144570595003097849383478116070023547723931827644990030017893891054341682599937293185201898853547284433396588767282043649488085929520974346969431331886877389614541835797916794083189423215022723391189969932488776419334593883732865582566871244678766230181477006260008877614497247119575501848135380599769873834723048455633528790316969926588055924523573585836776178665747173237131765941722612858052292450332026089286368618104770700503359157132651699657845540303746829278312040834271693548238798669181851787276782169306037)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [1053669613641194565662845018641600907965860579250034398,680607273762676183101777631290210404980508,34977260815278487688990,2535567191292615268062612576035,2178996933336257329013024511848,309519841453951931620284306,1393918876865766283916965900167154133555125,13357212315690946929699714110833902909260595537167746591547292415083752186834602612687,170161468227340441263691931287271004113,2535528505667036179848013305810,5321375302685536246974164314033381318474449392897718671315,43592706494579208591626110794960576532660053219878672898643928,1822400080781674364909269047266,213515960377118201656202590721350592469992670340007150491533825511972688549870,93547256435940465460464673011314141967551379298288,506866831802994473380966378284538133525369698727407980856214181887]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 28142075391677673061627392088436844260443304379131250380991966385568791081170506449528832091898314013103749583719554079577468974002861882517999200046553621339669350994246859745726900940458656218218592839805551963855016918902273725488700761703772845989606844355386432527658759099797539112869867899544702381793068554675697070770376742781722157892937841154376159971320034933969438076337368891667838255168475659859015304141779329870071008587263842438494080669403406545637410908706883819723435681346896058441575983986247253967101702132026873867957227534671743349622999253218034399432006247252305229561202174922612673354046290657789697569759754000720186223659890461898523761495300657062384179929735173114888205607272355966861029146234505804427732120845180856521424247923553719486898890702193987046845122363295590988351636920498071731615400913651276667322254154306435355909806312003777681339881805750142903208605884353753792868515946108684465959539752263362077282988977947431218374982955337997954570254806091111087643425453388745567223423247393019270644090961299448079846551127958583227988501472025288428142153585629345349197635398873472422727119186302800300234671232234394434313586441420019411560827698329106903711389942110017833076820496012438786357388655934439991969445681311008210146307588334373430193299657406231252919642656070703221862044522631578672770211310499777856603865071730773038880442038780335369199469700003630208394604244894740540570841136894676710334881278728496316299577897451683768763673963221724919499700931268278087690042693149969920163757251751442760772368537725351712865438011845825638773205695779411993144492412531554281925486974457398303489920886773746902107693461206875488822599504104936176055045421361621259638941116252755676565130598452181550705469712567772740402027306802134396278696775946329783468881894731028017923565153102250241302173704483279213444734687279453725581791652989628942635857567490526867144775504639148800642827385912556453738001239091679176054962437813303769965563559981249173571526497056074619330669999747544895995442748585958473311162476360137169929503314070323458447410984397845136994523730978094713009522907254094090133811792972434824687133733909229461125377291307808471277189735194503877056978328626078585709055875722042286548714595261310183355526268798960188994365540814230374043715846697131838326109939132510190437483454256824790411911097459411349913127753742768366827518777442457821338915712511459860727137632707870546203865442811708161365570436619055521097433890621263027621855847256271955086300574139164855762613082062844925607612857475853607508207488233768095050507391395037122669706625304435670940859854875231604595010279201395536326213966271519259447067160559854210707570831406431275467694068405764951030851863490913231196222601078699093480702297012051772724)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [2282694514357884394455662273413501933475802137285682167607360936287883993253337092,5174322843515676861567346148466867138154092551,390022347641326709439216511656877795777288930159308755171765573754,166172729059495779901203433767468193917,652577296544666476773467933829741529648101934502566113,5174322840856977451371709639765039052998990052,1248234944433847843519226348236185547711002528199629035,696962762476675873783705716455694924306671,85080409585220295445897991634620668147,691534197045701838723091813104162238028027,2337467770493036663659427944700,1897351102822829369303867863920083766092770559221540860460577196657863307274672399,2179001756641630293380972435741,649581946128545603219541423751888655421125553616509286,550786626047128412298786632740539408221622184974670191,1897304055328955822322767616095710336159243124380421889946649077926592965387671949,649581946128605492916119508921458209352033544821725618,5321375304514063674006395254805815557043834681109778717126,6277850114117916709369285306512331933640334888129493653963,43592706494579208190174584266842830176949533479338974493465056,22342974953297567458471906817301330832851232635688411745482042034335880980075542403581,850149664904121976984589782568693855232351180652435967]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 32459485806688548504995833245915296223900486295825187036226495566747026688032296242943664741070638268409255565408716543480739711516718934842479799056357976877673705434326928703672701359261890865048586112739125631134106139068313144724023282670496092644188721114245679643913726511067974613443226113478198015604186453690260776581155881499288281992582167402012229068916497356662703749300293295696933563000009244329792174898760801978119817100028176880018221436921622984923383343005248036603285874226720101695587183496012160690192398934137996115066706652702435534706062985396733559519760515447663894013364947056510404747057777393577737505454684070459801171696051711303040573120239604604929810533081039167028990609475844373168289717804184038233442738760549566086525632290202234877867367117927254003757336303350314450981851269705793729896338470432693284590605242092430725737323741125262485502476815789319999039350725676414191634699709841023038023870034380556079809918674725235002030871524528649054399677809043384923949074863298730389694367673864110519480435271870588450760514424297493275743810255794367668986686144910322167311923479362105168633143657822991491236139451069217760457674685867497740566263867336884740578575365716256410476245554430371013511366820609986296427959155917005910507920437012599880885699809882371740242135020007580806299489797016751003444399010157059194205241230338928501335015114753819635073267855560353230643619328820586859427726387591817784206183589372665079353323021126955197090620273196639298988037238779237941730530437839840484347727103190406974436142992594315157569774670607562992090893430774193248051852084255419525968659381861873397003035703167838365688863745399029684890624942247972351535402362729694216202099625264968446887028685765360874582842923383852829390764937368237574236547385159387704470417493278836185218147601871584131237658734559228021364467821617697230324133684498396602746330972924393535876770711234700005679858634245375105862698338862108406047742753876657100634688403525509567941478535746254524925892463716614479225739187339812200590420446319138018217368050894042280712649374073325242057335482937453563999982256063363513787971153465581017639922938480916470737201018262634291442497149185264030369412328100990438675475112602933305433560105859595620585181500851040517249462627851586545828604921882065622159127888789859546472244944827290034042919415426940004198168032171341510073667096964847743309036774143086584187228463067192757884760644208609457886667505407847057693525670953027882302584161574848304494433698538033738267696573049486121845583625989887861613013320255769497649888953243851100210776739069424166241030930705658176967205100097939820908364928575109452375112630626876743629577679089426545335299153214247135380098280271097679364323802883828371196126342859556327364754134318211325241)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [2104808913180819057287273661890338582316113220086265281100074300374666837001165314,188763438184444053616819042146467863044,5394935085359255397060284843444328808477736324151633959489,13418165327559220615773912286546922769200881218810457908209907550403692572601118546508,5321375293550258902175659329035223858345492959076959836760,1393958750784358764919929509255663885408857,24795396738501280455260,170156112542091316681658199807118727793,46773449817457150932455018066683779756039619631776,295012730663685696769383125,1862084285050087471287615642524,34536232504480978459623,32468539656637070859242,19481311094466365250539,9679182245364570179547941851985803470834949100,261155132878006552507341812,2446389568250697590126894668790,421299389299996493079271999213279304128305823286079656028063849471]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 901009750280478705830299267122722996340667498514801704033522602709192769474445371133216618007632968193545295034800515016913140560621774792726797597568534294586492297053793349934447227170636547929538119077385064094743228956747122591237641760526047523360116694403216242390731040752692462813629465834709212218587799857109953637066509526409177806168873322588060919673593077656950970776552876706704705027004002074239386899571230890648975820912358838112987880748665031785940583157907959703341641943107880942096617119755995425575862556826704359378529957662774531963447837392495144190998524933084753817953403575701050474074344829879196418989631283933734402876644673987737657358176127271125391015522000952969124656771593040677296297531639573000236726371274497763751431681432554597564943378715171192316074434425709764102167484236582590379925546484675837909646079857000799053648315256420165309686235072795413093297035241748049426043618292953209724731882323385045964381617433531522792285474036072858674798558858941901255081845456356668713860285029234722976270416183348384636518892950161715335931487554069895379002504350412549031988640392933284506378287804810239396172965205953322741577247033218093724222971616715080783897533287630237955383583656563630309109250738984495381307180141730192378294561591759071946739625597386454631321574821185678540653658155933936999037351648601360696980792662081114027974999771708790659593793414209404399128019123573208897463033103943540487254211925914516042806517193425745890530094095045844404293995731790368342786763965377023864266281121192400523416263526129837623950567847177593591904722699798017358555655167931234119609165361698558299196443760225261617372141987934323361428674399128487142139069755514443635718609378436729472782635154122852883657501832956405109387803526000189855487477992086220441276966570273261605754714864316347585200853243448002748106368920863903730518431254065861426943986760642963097914346201878722053821958913614258922140354051547214887423776625010843817688898131728634362299628937888343501044186388788253200013176028794514931391274511408502460561707453652140581623324684865387954171673672011637198805754743411580693313981565898776420306879052477408973296683084193344272404763719805499186919525767110589198827687899371118608094648042470289366396059517610727839053734614108096786576169757195078334591807880072849650198405909611224125614591610753344613276019946642013590614314285100475843958005169790652876557404839643931913359173194580721930429423422243462599594434106062063075259917561885746387740028555554224331810214327737811674290781687107209965459634552523172109075053632956914768292063523347711254043474265779367731862680780240701932248969397229174723829523020568262124142708984463388645363603001334456949650448271018828567147400563462065706005075404086996)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [2535528505666423584736447847437,1862084279737208899713297308731,2535528505666423584736448109628,170161468306633891232992272972762733629,33588581498849345023593159978048741,261146277720231247856032998,1495597204609294518602984873191,30108635492477640695027,309521022099644417903320314,17525824338742845138919611322621180,17039163253214665286048025959372696978743909630,2139382853850480939254598360319,2060145019929677868381021691151,31878207729510750805379,658829202279736121440121656414577239448988,309521022099644417903713695,170160981271278016495393566037111692709,658573103800117128309806181649670821505913234215067050,303476393019532904718556587,35079786169622054369082799818648090819325457522127,251448436242091620950149331551661513979578197009948143,170161468286818383400169332258560302591]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1223580393568740999440255251921547074272862864227521230644467158161362110383803768922593512934078041324413972727019639478757189601937137584109525131034915294044159004427577496507080584930672826352165655600772588888040948131373443333969588302973450640385702552154693713331370338283220318109757151781000740887131416482588962321639424926883157433530750791412088967025615419932558906728177895351035372644345685835909193014704078853353501028478138567739671307015200004074034873906170795760780497053942924292954021181509028841021262198296485079199227603608402585940046804609437434378218225054175061068443103361448429497036955160952951255412418792494355307817980292740741566334484118552197706827568984448727548902739090975518906927367855803567637437692276634836749038425557190144590291110115474810622499879490006660542747681314605330406045276138429526897010854928705983084606537662793425941396287756281131931757885894703304190105117085844631098175396972412740980384448802062946255234942622298769691978161073325268005549756001621580426053795505192858211357577972485323108877154993564815516071361351551004804429647357341591070336340871930695108539922889757646934425761481924649512019587743067740058843309684943897830975806185187482692377082938778102275211095222946687051752816159035422771539302485296962676342849211440036645343864433572485974573354395204052200469431529316948871056505361917814995817071239776869403842105204471604576405896746223480540164321016699186259725839583024235391229756719899469613347402976120680860976405669857894542298136975084317671077641284406796565458896501993438986968253660322724404285766082003541636478420187959870933799167550101590592442544112170626897423673363412296460846948900268532317272519161801789424182726709256500638493005097010958375915054331046920829827129904405829742960057839032776699050438435797797995666386603953523020184469071950357827017879894646497820287607235373965283123876152086788696077503236785374738831173307737324084870229176966615162044179216276142056860272804341010267576136231328247050946929606296784860339288679524456465500636657389772223793702642625323169671794970846907423666163411315804393110091727470495671427531055129817185074478992312253952108804596761428771224960242089509628441518873843914252586559978983006140582053266258780678229256982437465449801047482420086749458380374152671848686485060156326057235129810263329599383788112099956877627271933732296600901571172016242849152229383916346606272825929692598457592133043527018510522627728622332033374271507000142223399211499946461205699917847305430118875125057759857895168920190482986415770319317180452690668441464069708586578653637117329939689604338270048365233467314820850681631663021604429224227083518959377596789469577153665241028016828957626278901657003340102794688717623854647402606280900962106226713032092159340710170549449722655839711185)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [766339125258518418349693129643087976816876020432395783,146230008974524626888741065815195409941,17525953113521151155734453689278001,457382041062540551069803888814970458267232,80387585964618458355087167516716427631556749876853,11419163081788395774153060869075326272239623904,40924900651024769763654317511202098590149054226293,1328619892881912108783016750123855933529977,9812676374384661748283881852603872980691509124,5321111884186847252111248801355873982409732874616652881824,11171183629160588895798074426452301772770497872752715731481595245889542610306520506281,69999266290117092778780203062030002831501376457611136397632184221062324645873571296161490136629174196,95279381769482414482211086249386055243239990116991433313861269334072620686803543013660973036533508803283418427451732352842061418756590198779,28272694179632693137259761606119553285000472568929714763202514651051614207]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 898037469548420010404284737342095204447821556530319963596461155367263273169848514551236399200748319646574276143138366823640917824413819044306740682898217260921601575645864737830088341268609179398659164757851056671804309878157364413113176091114845286887210225034581686414009147118088502967781273729239994494515940582142965935936754064026373516895581385828932243219091033363824483210649475444003399554279368227239827344649487968361607517251793932022673744847866270033785557311732552937877543738866100739106444481279615661991884656913234873273901382545229266854082516098835300949596969048046426147976109257878659938569769492923388378082549118378489773149226455192647819363028690798734471836808082761673247190332561815351757334717524941730276257014214230350806646017416314581709396550472571159045008291623428329754048078762852713776923260322525350546294088813759867432733289558543841371235904299547971887813579283721336854222857031650845283762306173348376333727492375059802396099841797556159171562074383573988777581365654303386823997078008614070859578466723365001275110971747220882355859316970739436469210846115943817425022692323432486955614044877109320031685997547377875798201940061383330233909503227255723865077035006680915040798130959228032507405859835918569632093789256174110618109332545466155858920542494881334912180681658384173922248149334212963469109876248139280301640774558271218224902089324279431039464715511099672189459738475551421490642448992388616782693341863808282640932059704649584769716927859722670795045267466231916606849427756331656516270143387630918270839504894585133720674051361570733650022615057012627242342089690084472252620659380387609302454269192425638342083797987316949207953917418328418347300762920685887336856178327287009538745159641126856662871324130561469656545174088846147857302162758399446828261616490694726325364629625951979299957595994420124769534238947299268809761312538724901651437434728440498432582869855649668480758998713226582160383420731610512887475091312095645271097697717887532961012156070196072468165577146321164460064986628038842317985249345517088732108574324450665412276755603663659970621640011333140238536608113400962471185218506894409495431341222271203036736426620675289919833360822195069660076241725881695141705779660890194268887088442406236175657807076289708061670446958708077153842943199667713934733105162786281617376959707667916493910489692515915434933150361978568260316975032519364451624668619636584914582217248791416007276966914629806651953665473401959476208322470690312043508761616758971144250677884972971920131080596923500658336244076808157369926948079102319174415057470477525712159520474508671079919828772051602910398959905156546651699515055180825506301088704486450631191193104625001080326226947812954356592297109716769852427202569057874753933730473239918)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [302264220284781501362626640,34536322565478410051668,20771623931068611458121400266481750,9634270412796416763151596106422686088643666297,93547256490385645141558626007173070038988283765115,2854805759488053951142195146174039782943023598,28272532467673125913974579932151066243158700155364814250936248177669988863]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 522184877960374277318536622850200738610143507882907376713167180955195543164833930561749098881493878379986703445758238172229636290649986281616458339963963624081673082840125220439331515637293193517009212084882561234655350223324132275384802701787152977131145965655715718415795525028647531742615831155514126199972230502221972820216193926568708112492340932798387828910043535854451567992662900345372824002533803573514335076612040804842952714373882643877255858513562943674083191806470227997133645450449129806344514363435888437076631989531766629747234140210854259285262260484325912608804315471972168092172325416597188966346902546048149238105840468259264141340287518848944953435974339592146752665401991007693846663273492077417380532785921920856776187565699521209687232934350914827591445981939606669508024300618479739733555456665254525002307068485551026099697866458826144775543184134486907826178716780181761262873923292052840957641512807499535009782793975220021488681133514662909097018928571684976896109762077050975147513741395862312301571034484848624836701309157845094557498877212895066266163893083471350119813473289245874855721528270172581208179811099935137398245728425691403964401324610800305641550898358242533285229354119724159872983761195570321366356159103231113102612219120404513336092330495233746987926777038049506486065559007898832294788933039362545764507765220708842572744686513875309197480197574374127732826766418286632247053828047586563540812025259595820786962779739325495446320164070976054710073500983030051319424882130290431118775703323287143675907626537998175715098694861561283891124822320075109775676289947800680637329641461058267390734892772235415481678256776964738414096587521771880845407639578918802075478213869083668084805080903507680999131633421120301608886551143313279680573134445097038018411766311134770951261752890096768599052920560642502403978134794059426131798948785453568457465648965340647074400712590139443258934400887706584723198936597902782923340071961776773310212809413674237273565192759821065230692094055398087796365433749911352738140124405469584163395582086746382160492998120730011914199407289078724902659448251640304658451232513724378607457425477271844311707541064959034998957240623390454300903883036084041134639902498532399217090940348180494250818201548454448468373637699784035475554555906054602230752844768429247945004887768124414220825681264417813742196145423579959412402787790369230563339344080954087103648263565008053836922882123104751076865512081495097193220381587881903769692521842852324555797461366637460871840911389006877375847777136550979652345135529750919329560474795314629317776353674302511174416863119160739739053921374496499446874650662709384948960415453881398019372334216816268769137242715213801899353344)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [170161143213603510025399855116448653909,28883300220580402643788181124833955,348487031187506585832787421365256033854126,28558890605644399850649522949907147,1181502917870297601319865053429773212246915,4460497526737312134892976442023095151267865550,58465061208647618775237683142331887442064713114598,51428074485253981719463296716537063089617492730681430605226989,143569605515098855580530102997545935863,646588790909352306820754470284869603082379404505670655]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 555058624334623540476963181985241306537265121547346529516261386150819260939122782357283035143661343325169875921584584683773092239652325323151219015531218399455190247111371865601437567028634716534328301952043201060511160163709450680977851674245933423393779136828752182035015335347044656646003806578473727633573348751562072232943352530218122477076126690001661866118696504133144455913349969346626435889958319372537801736485706080729130474219127647727889652848563192630328074239293187994584555939519582387719449847773779433999810499678567999217983076272940973386950747799803280461137889334449840230793653382301310614844171229870551426572296686698996391982872263685966055164562694878303916709304796074410153978886451800933468357700725755217847428635955048207486008302878611495390588306804617727728272046553754198019255057763985898869979479233879148431673637687440599314681238975147482246338962808411332466731308320132355020267965511888033041930662330625048391070425851303823915856135799836201484708613530561821809527247545344280369252608942959786270281272363854537937589274601268638155494274746206566868199658106980197050977974164342635530588657655732765419863313253481373156276691518786613480705846945810895775295405354327077388370131315739073806911252140139862864331730301079915979007454689574374953699762915657521324412322308149793396687653673703736930590291072473829870089792244575617914006948847732811615291160257435497800088158734132120683493035402119317340166191302373223187807452537122669988617212936395328773068473892996122614005492137379209736088951904169768904787754620888595462297295643294821616083528361038191028668146164309844301167790413968996947549801316170311529795266880961911434798389583594139782830536773358292775622739573842070286839785222070903261157081329905878721611623937870569018860452311175364284391240916522823297765502641215484214876755325864156447255030586245089140274065641545660843770735472783106123529861042040413545953965886702158222921628278367813553566659224629716715814451245888136472727392833401910501366782258776272466597361459443727552076111565834715983676429374019797192111346982330719771021577809000799183489563716058076075801746871719591536336009362227317224926384851118061505418781390318351377735356793916775852188601681671937136059772704107438426697388849029130798397897728344618953138297092915721388228481906426097652822766674007759672785571640795829567000891343996288286275477908844947756604313043390340976559810056226664755003287132929201476156630379795951309670087777266537349114436917232815898904624569655524717224507487579906449683803406642039403296819880462683242850083287937127171448440323767344498086089406648241377092557960670868925316758147024967636805473084071097878134183376618908001499038459026761)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [42539920799256175028416426673982071883,3783299521305050712449117709392,85080896432359708217188662077546980436,26946116418577063465988091101026412319313479298976055341535010111839462515,2535603468218554270909086000247,37887460465599246291823355125385323644,3387157494051966750932156605569,236630168396481928782963299904695985286,11419342834629717435670828586998769538481218699,332153477575301539586545512266125197632652,332153477575370865439884940479392378971278,310374076377587862521376417299111793058959,615268406853552052960155481693826758927504,963791988078602979609988042983279945770129,963795975762590334357606754404460786803858,1029056417489717169686059583982698888357011,348487031187566008163598993276275894969492,348487031187506567698604961226240550954133,1029056417489717176941975720940705778164889,963754105080723109507610284482061955949722,1029096294897518003987815631951323134616734,963722203040896984701091551260611704972447,1029056417570866626023988427564780693415072,4305953665045816481,702425887348544609933157851088318917436578,2972677039846909091,31879288692395890238629,37783165745836175877286,21990050276291109512363,28927161102461859161260,89162126515010453505759612471451981885743485346989,27156814112127991047342,34241048387993196061871,69058584162192666200761225740403815377254259811504,2178940106148169271462215836849,36012007788691680158898,90256245953608515889823854235712527848152196375731,65043692176798119006552222910009393343591176398004,34682941583427567248565,37783183533699854132406,9812785269394536722826783630208776390924494007,37783165730425295496376,182568018140783022290429113,17710892081741086614714,411052636774753270959334587,1137445807864614410780201957931750905555424140392064188,411049685295701477432812734,309521317301383885305701567,261150114426746624975332544,253896560373899528607065281,54081805508617895405837259819080755273417458115778,550804896691162542915139107244143306884196441161655491,93543955337539461177792848381652065172706319066308,67236925528019112980568210889472648825404626494661,1137444711203065072029524416091507217140386512660260038,1137445442489232304631510069442367415164684948706878663,222464193916022786269406408,222465965307826231103481033,1257898213499540007081870255306,19960030464274294592935707227743435,2535598632217677814875058529484,3723878398533908750318340203726,3723985993964836065257055872207,3367459261470054914375728948433,3486192700884326153643471725778,3724005336777985952314422912211,3367459261469784698387616654548,152006028284446754323858875445071254498460469224661,28558890586300848794992708804338902,27748544975167638985794910595802327,30911660032861337989466492813599960,233957190387813648154716796426132612313,28884458940920835214720812751185114,70709614357926635056086968529325378986657014095176628655285467,25111177983854296310994173103459446937510023109334295319340252,2139398573427604529220867089630,126291588978356365786490441421923312863,68697178655777028787448356584016933888964033144032,680607938701212447139249326545547200488675,950839510566371208098740364516,67236212165513605479895776433978334006615262553322,89159985659802954417279032329537114784962370004238,1137444711203086850101656413078406835085397108501701904,4090301396164705704361229640977,111947932946,7538457708288140203383982778133611654852830484,32765308862096431932694,56274414406305558602798328330790525360406075204888,143573662046493661581461210745731736860,285339111073832814094214430,261155133040171328833479968,112539417511537351609763824663459992013486166304034,222464193483615634893595940,3763566225299019050816625337640,2535582907033158461037272196394,2476158156303965974915583075628,10385792185696870026214208710010158,625328694446961451449167253189513197172342416447383945920802645295,166213638692368060142205964626453802239440056326052098131334718769,2047366044968989874670030739734571218855219,10304424831359697510227923646309684,295005056259649692946294070,1053679842546887887496870159776635170196754702405657917,28558900509164714133658722028545342,1339513579948089040129841248959328083928388,2416681417779997295628741403980,295005647204031172940555601,2535523668783436281407173780818,2535528504485832034396907988307,170161143659307871615044882826491815252,730383987107008737147910411441867773290280722238727510,766293813087309028809970754054994651071304326659106138,84416120086069619604328332739973506397,1393958750784299342588527533447894261753182,2416744296533159259623604249951,33945450215193973843296,295010370146974807775405414,766326699416477506827677957181099314829612882231223657,11017531887496120538167815928588000887031653739,35274372417458049738093,84416120086069619604310258960319702382,43848795993607471878364331147823360155739364713840,38873115950865116825391667887459978797712738866482747852373096563264906611,55832200757105331543755136439091914101,625328694422405594700205675829222784166195274152009188263841686913,525619979150723,20771663611648759716404789316117892,526853807590844095080270852688108292930416806667150727,5394755498961063450371501811059454296905273089882941744531,261155132878085723250517396,3763491271455138766296455210389,15542959428431111948876441541756640845539065452354284946376529538044601835228189877667,10571250204810975675878742802990241647868667305,1043055927822996730052301879046196656943384639415446587953386387795563279462266879110681912786,377181422413895968660053492289998009148081910227068379,51424959999310384419353055651678577639605096324032484585170406,23123214749892438353622262155470315,309521022099574049157309933,309513936550057976763147762,2535569610030743232707168855539,766293813087221916523957844359266014465177719081723383,5983248753892947894691561119108364961156074194142102742521,6277850114117916709376597439910832315110155108687100700159]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2477413425742501084327112672662594150498926890567011957718216160851651348189375416700409976617738348099957386740822113234073897592598810756640992137221357269000677295018189593064003114112715724039683324128399773000203026820625462504421139179887838413358653677689212394836156548409852546001655521079536342217653282731089753042625759047220377176008850070544256175086535760261427283677981334586395795286551452807607020493950372010759622839348517304955236376452815875642402194713543523415070898905148412796326491885185755019450731778025193993992332401240244195693202706509138134815423418471890575093221978689794924425988569945227821776622739293254816153865480901858563672975867268748294214544666582958314585587700621132925077871653449520167017740646426693103962351010158530849204566314115506057029136033198707807845073228190239118488522087736070371049021140849027536019101486237702955366665192410261658496843193054229155616100624735115373275447540940075646373813515636328123491082910847014011322390840757862531113122806357685302344616584387751832565435872590601417652087306031510550272287977458345301194915073546453370474860517397133911841683965501422718871749549889007815431558329109002384561585884386991510470770463306221603617203401835715577252395429496310367789980046165448878161745431210611153737480082964059435092258069675931019224291422137492317851969327461633182730291951295390674279056778682053381113053228150808101098502504433042981132493282261324296903643882645371399495043438573810590402594620421890643716210295184028027414160831678262638561282805063987420492978513699574744446903672066631132565752917689141027849968096788687496376979518285079214999530839286984856895677948266935122607436786593803013849937677011960471517792480027817676317391476075960782682513638386246827321840106354224446186029583750476013652294638125843648743961335097373462141320324297684470276067504681204911212387443227687640076162428923849090102458896559823252936820393171218604624470194992279715084068653367161684226529608403364875911887718686481754605829977248383982714792749630476074533316131356464502436789679928108610197732282312006836567456369778088746010794346455251280518714632069103664843729115041397689342357270042768017174681364558472998375580479886462985504389983134198516783726365637007985786583124359824739451629221399613067806029053267263047357792772493899265891555345948329828388296460273418717001190845669366271189805585743163405514893966261524089130787300502724560744762803260791854011981744638201761266885169227668649430880295111138928339982110919374859655657581616135332324783194559256242821606038809650617527160485099962661401974432397762695941399128549072362058319650810829447431862963749564139637148078230025049599703532098638420378963909401048358641519699857633554460270456562480135825560023723433545405610094864163355974670900194291523512460061375133750884159431696822386207843348685016059508218732901145787976714403347317770454752152529910945283948336319357176004661691144760978625688704124831228295202808376871657921623224865728119514794778447127070264159081600360434937408887804913215604271764201552796784346476875292365658607952939204300011397745273937155161627174314185203219154634451614540218795041005202992309847575319139190345737382895688845735859557562182645772620253761687496763452708988611109087197015186691961710987013237918414957105804610236556860528)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [421274478989256193053095345355658649215505276784248067770959455755,386152484839236937650375081558376713939423502924965412,20771465466279922465205423906449079,170161143659300617172629675346991474399,426769706041897716916348776,5575534786663843291951628320715283605231953892,1393958755977269721503346780968035710855141,5296855375129414032116813182023292376013739688968587503592,363693469783834864739227528987867324704102750617704891532926183409,127329563009168236287762552412233380043385172522317497610965114715071560810302596012238847]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 762113071834057344465687360233799498476646918328658755600722895678917383225246859439486781817585157256407501748441036445952235555431909465319371630617881506497861983247104758473760965649032406569609146735191084468541975937113229715854418872454385895340011134932602753527208204430872218231555128769340078476201536619337656910470689839428525449301281292993040380978579707366004577113918292672952180770290780255867741688812158846288145475902550869047579957758286075582126321376711969901072158835102443524100734013052901894132947489839153323392479499840767664833575590267374558221622322099163977497059002972439369848825887189403558257457520053930389168074220852934437330370004622059225685797547832126774865964818909365403902381074835633550566864327752409411739030549043143913342431419505129771625302002474828898797473324574314461392694178253414261075378603782700005458824280492447161065926126014863361124398099196100905548134532163063082065358607867044397209163485399480223029692059463384815903537492524023322360689056541053026922126902101150340160330653351171003010405740835124689921655619633843254442887188350470965977289113026167799481983271830815482916894044049267652457964676527267828643282144875888714091567862034259730357946203956065224134056114562938123601695470992820762883090553949071759474911293470169352172519651995468294467715941604463418972958307965861262987741289030703374731414957006836512067693028102658933581877976378641663590297686767139817180414540846412139141568380030492262072227242701917600513618353561406543858324964629337258800207375709227814985838358331728455783793133658453249154884953467968164331024461086536804090237370235626467423667892430920340643725010923901769276109674594035756228332915858434481914485254794823854949698854461207846053857308675349300592066675753849929759393134874183593413063052790787199340086727949423422742480682775915799496220132757521603742424331700313662902768131063615024246077097964109060513895513502622693151769332943892735627536064847498386440028191999445989109880279609124251479026700917563885492361563024707267482813208417602238705122726499975313081371733345967137213735748900318134725480578335971069287273864591636991701726919318583647863732928906915623707435362858101061489543373048711429630322987532145182011422241831867137743089464353129586151578932923452204992550604679345464282999644405390378401059670688362801045135843439297189691364782142084802834452167893207617541373998314347550206865006199114974918503876277660211112519149020391750806002277522637608532427740740212528358918048612186907065081119699668300388018242080050938531555011945018618513777671955367632348693665905449161823816966121627270589011630454912807934905545144325044210569490997968907755820111389262422578194674591044855704738846110146282409308699738824277)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [37887460465581112256955183098088319084,227305209928726561501767952,522716255511360736052558186138626299193631,2139382853850444941245515852080,2198811229291168968606778943816,11418662148921441724649387319599948057811282351,2416681422650370122837415193040,4512145823208574810327487490314072306232555152556161165818,5136172645073134200586692293365300094522572587656825859130321718241791]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 44502863214877708620312309186723123262790235034486524857814935047248000675515436209606495358685209158877760558218255608191752998933363681283558403934728218091649533821091884452338764022573014410164910751153754850737790934680922125886599114973456408150826876576940735308247918640442703684613749564339423661349637057894758459385246989390978543856288675162166719291880426384449866372216654913665195473725201308761007521182864908694734471467795960794259004801923604461455255983483666068867376716675937669453852800723737280567184153323624290952733885976070979697497692656331589210306479051679392383522869612126745086235182287934621380889280571131546515419712925828540688456042805772495443397507055932425136951449687100528358030209086024805741640673377726302118736408974643604187971788972284396845561016711824707172912980747358407391645887023589414864265429584748374830820708182791071444745659378070357576228705329440382758999534926229264855252250890015776268656180487754043801488828494408693591072994703472449701815113891850647130270606937445936955241893010966607046535549783353897979575758986839187817868483290797971094167284527714230472804072337559389271191117452654782370047207253117444417607216718765801455551431358554658207085712221761644696118512939227926517679964451728627687611379376727087389546251557659275890056223473441708295555180920141402066565453258052154776236748339991369867993220616017356624275407675458339849038717485153912054468710214972006567379543330239402380044184681428325852711971747722477942348618709811681606581115012290807367035107862213275115112331386634785556440074457795606437362435795278239079968874161411402724990684683846287936237731759985792668390470949625752829967234838710301754257384891347470098638995414562028070660318400757533238625795474236864038997106842463306470420628027046804858433759521168746264219767009228374441502952058649008281158300939835968381516618906010410822678720074131780389263957624008415084421707724902171872418192814347389049650128618990279297135189443424204218709868082378176896368197868023548745692176026265752202436662402099027834512702412760958329823304531954528790396575458203697490965916337485959454303855384641823010035197732984772061170549938824943652486080778526540087316023000178431820817110277763604459639097328107026255340837112587596957950683523082775517208350428139718591804313119049035874708282263031292375049739016360069518046861368820134542111815713462300577992472947305329628528203212038145574571266547448791930082576434852077753527268917861181303215264547761245509219329878749079165635841340341422211502237478629294381269779357644593348581547119819065130997468904983156994161381820434965560631929840567452636613563059200399040767992761008442998713914374309935751881567518013704067881628211383044213837945105823209070533)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [295005056475738919154772502,42539920799256172814789123430326397705,261158969836807070031833867,162180744805114668380779995450946644751,80422918679126275192547624648316218128,2416724952244666249195367852821,253896265442083553451731734,27156273680172707113752,1822429098544362923278727670554,696962762476675882247957647502127163009820,85080734133484514815473901388221541151,19797771156013747356886596829604651,178940502578043981342206764,2198811232538048215144958815021,89155926728150916358423556605956304840708554156848,17039175239502735727575826860632881,89155926728141611762453062194845978191286591744820,2139382849865011472601759640444,63807568731814826781250036394811911051,1393962748367885430362649093452349230246839,170158709265010602108694607722730974139,766336925913608666824100886560354282843026973081660350,766336927608481635466040450363315113545459172410321890,40546078805578799005433412839905881063,3367308141019678125708656176104,1017704976933848771970857044033555422004746057700010986,14452330376668035711061130809817578493895851202810339117141130625555898009499340439441617461636095]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 1641694940232926181618983678326872591817603284992982471647583881116313039254267866232739371367536467426188892864890045343849755449679473796615020674847059715607792921023260702870475290471357596678007942670422090721137814704597528958403338782657812608194180868162722856733177206313703744558626663394128625907516167050535437091184541743350728709445290999245186930285174277144295308404073729363998038264219935983919656194586896864700303830747752574514883098797736037316542428319679151588225904236799577516005158839362958092145792061941017016846425159514347585815718049210977204815895082821488685222960459613330225046426777769631288596328973685825493023116684052416888055352613724314886402224407758254845024339590063348705417687539058410144602428504543313701610915986309381209188387396225138647994490339157264923888274467431116331889431170478063116211286248317680385115663585995557492328637488690277035589807525467118444782154828122609267327733693765992618522438682739178977866682719389661538115132646251640022150865356935060231487236198333203769875005574356294986273705300500331324172448497988855311003363367946217105335505358408627149660490034027746985692198189711567951534383884102485191589467993061376742094322883982480884259887316155559485632219522593758922699972560047911194933362936030420391925016768468178615233163872862599767461068985992640542407816558044887767345518987732227443946626692268934274058985260828703970169005012027728236271660970039506915974790468885700192879352114718511042553446605962601681660057707118352469662690922587880317156905380722135527688454353962350437392438438218804149046997167434488981076427377086929479713986866217656207484101471583311502085164844403373969631685532814354871903967775342557776426401923296115688037394481589151967929211635826550841575043357745683552298779774154681574332750357645205761189284637766450767376598718608628371985857189137703545427609363105333260359637429719974047969317081882919379498109120036791152599561775843126733643929112085235393366394018800559672575678085186378412397808546900804271155096206169540836127412411101982931249069242647123641091507381248955402153093772243446160632769859285943386210342782444452708624317925848446625908553063418941692312455099984139240295282446696095582186776449167734096057170151748888109842988779988675612201471313173383170758712979876719170359031404168386477745164800954406392629748270345939119110880544932381620144986750630251040501668953679766813133136828716611553786771300350962645756542874876324605068256855412271803864378401116442794070854691514719624242222403315736029923264545212407724055047171944831488736861662148484894783063358551072653262518272943074114350156810304888122555386292401562922486328776373554685724065976719887346220380289138083037882077517283777136468696425724046005059379441150118307137691656848979354924319327301245586271768580102743972315911706865391421)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [261155133310233358740515968,51627396715862103116143838027985709508783800317281577222728859,51628868085198229837285868395047483648688700034770285912845536,57826042750782705353182904623550360921,10883221044240918616760161598911125984332934627,2535598631334360073257547165158,5149646017315236067570432768044379157904385273526959140333,119424507631805021019097132425745210467734912814160039098053530042619046063604,121356219823059014902668162530223559651955745738064846192984219915933609096014048176303615]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 851358455882725887824018189379897958819075671358159778814096072905287259320783231674938851199711970922541480091870774066564396972196777496047184610475150216525341756253129533777423020384920023586428289618721412127780959433559548764818586302072794407875850704391974369148349242916834405192519540639846814744241637360298796251773037692848437687983345755272892858930455857266484319788703258278363942984171466955434732741281137085132523863121626137905449356122439095867746367725110233052593559020756737266954905208198649058861937572370894339463368542449741846780236888303288607974267367383253886676673496340844568480841394217934547011511940848576091237832851640300681041341422499986295441209592111716094578760519976686661077401294390603093732665207581691642975436307463475255251314921216205559080681006903969174783929238415646452842712088153036783447631669336940461399839361460485798227748068165671481952995236571245800937513286439702960199576317402909423604355608552288839527308126390369339859077734764143247968048758761828669013868115079813411609245537184890354672771249188821467263536688617202358364480354901069537812537904671160169219549156801932958217975667397523647105087587194751295205338277173539991472487396122531768305106498682599251993073401182112033716127318319755760443236905327448347842789136621758379604989794061917372556857820828804954695267432874645714604111279765886765215772667627429642863896582903526994063464038769129929269525485440393513803030536180578085884331077303385943219068483963794092158413546184280821392445471736979869517660828079010904058249666849569782262953213615985905560585299275496218094822206761558376577357193378561703736737694110506955937721004001271367572372724223795583754844137976344135474817039862135600270016818546358353589267095432161210209900250738188148149174059447796132444093650022411463463244142648899051492819455551958810010103631826116085245336389236042599392702891384363372008188071637120235309304385378489263256358197011695968962352495913343862030049617581528920156198832046970558698532860739280971842770308135932028513433558426055941683675800295303787756951399712636198193727255300174863165255268679532616975913685172536696390916824946412833686929454434872784741324731241986630732313465346000026869986521385304925919132201254992142589848057571152989731568565266307146774744127659050205529646067455187974381946901928374637580202827425218188599053093416182019010784211263433885458824444414092236783912295941393496437643834653031797029504510349860732474850835374133574277284831649640078150720768111585750357045102102249395708316428806341240603057686993533677954638292046375264401544424043714413311507108949338437660257330282273402265822687496978486483194476767823591856673918971707627912117916395420492682990638959642007607058557638201230027813284873376061)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [55832200757105331543809179634620362271,162180744597126237475716571027415821860,2416724943979443842336330509872,170161468306621801532326334147916164657,37887460465581112109381230508411907831,1822441187802325005536764653322,680629206024606634211466898789062865514360,680644492146558160744005292570256089476990,658845817629683432886319308685188578602882,2139353838155034785222486683523,680602621302411852024166893171880862347142,680603286078688828351945274551387398795160,5575687253102806157584853008749120164343246761,680621895270629817174165927850231323619247,15903231575286415233894889966694322,691536850958017653864515539525723373105141,9902728806977991908914391257845254689028796410,664557590841331665898745037323576406018029145622867967]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 798829187732891128717568801185672616993427648280603506654936984815991295157200932839125264333373525855795149431179328063477122372626547926902244591824343272287189800462132160643987129801338031110772122719736001078652387955417124248116962261490430173626312163193008944630722231852672607687706364574249260387439532112343937184398257583271776732568927067393640786040051972259355490467466315951236058955501099461105149954487236670475504278175245796695480586027614914238003093419609952897841498027487774373201782912565338198090926054040475876719789023311542132692362215214336179246281638215845807137844893971496617431486667829206122717651899872827732260576829008739315976346843095156083572502807587385159132735206120760335027747632725616467383408120487774129651425983711568565893393692443514487610736307164783418125367117365006806603428683324914170800149719145422643587666962537340638379608479849709438461835327623000553266074728884819696256874299769187097672272365433526136714527807407381902267027703948963537395312524053288814672102084117784967331589615827627759662316248932214753667146961884446800160336131025117900549846796862886341856149438613258942876448932932564260214245471622069029940744279467172387301794122235397691604129045146555595667662453914345598445431207034535001904217253502677788373013031136702381602433768756513320036882795382005145076193352474647693925422809816805607636139915907038833830214004973716973556592922037566608054572833394559787553150353065349941029740148244485402977857076534083759871325402631410852847256421195635437401368925102185627012417369714475347579149350673138556622241925948907377879928213669712983392131150593606681316424306839183272888262476362686101999937724874500336153959398275179548798364537428749791302300146454771521552735458251717930416385406780565735694094970919899820862060591077834231205882426188224071207655148306872619584501856714262742659859416305160529230252613820544436279675592041404967301908501475110006420067587107256870700174656181971478365294998542292701513114446041328679573229374713776538565946534933401427544696240655139662142637155591234563610020199924268501191219968830852564559825525463673756830163358781349172969146597015688960811688354729166864097509812551884114484142139544321934414072854500392875131495574104252967864146311248413363960511891732746699785145932386478908218955474540795157847963901741525731404165096565547286670205388179935575262633780691728129332102348302322906608772299803683487708344177162145797581112061846201263943601944710123856890390260661885603863427396765427962330804419140654064074759869567884812116250229872501872103940087869268977927233534711391983482664114246211577758393349021737987542654392521870893776250449917611608972082141651946750702085706140526115401188124762888085450649214778725198245499657)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [83081374670696106938337224370367426643,56273165531907333663561653823391645868540177871019,56273478079900221077856591079115073517915327361249,1922069673816751654424236044040560577016039,965656516437215368207375457732420212285019950063924310034616167196544735958036708307996176639,1725622550408832215561957920815734542371078287114734359626945145270543,658550450881501417177767115329518874799893847191253336,1110787995878109743920830162261934053552486,9635065410110130610344713068551730943549534579,15543174389213187618051087028471939580713189395137055292976377912566411224316129767813,421299389201806003944487975604000249121587078439358807898888040851,460994524683161944289690874515552571113187563576422842,5620441180031038015912686990339993367411356096,13114526919846758458619316610603575025223900173123982285453660213379745331063363400147,93547256348826185686661161265708273141832624140766,170161468306607294422491050960554521057,152342954603481341079876067,21156313032624125944279904045373746000449465953507336505897031160707644168154288543709099359070418178860901711031684884001257,315253630307874088234353823374824934220960252037807121406190692438344206979062614027169520597222167996456902206878207]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 2238460532521370978054910910009024418809764269075057131294203632050207621633365254196977106994619722238173680116102634888353837119280844706341070009571621004026690043295684292698830896649551416563073402590007381003435370530189931479107708165989931285420162921774762553672314026656728353201137757179501616002050596873915324608875727105483834846483208696929578119234791263448345026862808737942078730372846562110811888087495659739919635299094156456266096766147452491024857023267697244946490907509411742046309918277691485789546799079421473765829177613347226829409444320094881778078203481637177063020076859596169611492298084311663294518596579708592703712368679467755048668846136735086235985331096005417120659798515309910937206082010003006592460037796073815725283768653801135679503468614260547445009665317493033520526568075881420900682277198711979012465737279626585522966795701839009665445466935909706789342896080268112682352040266223678480706097112466723673004953838408223938545477364145740017797883381551733705177453413291687558074347544627225124395697419314988976996204207443065878069247305606854613886442546587037406652125572840996309802807366774950238463727121512594047413598705616848067960538767209905131144978370725799381230772043978367557261952971172006982167420494029448899387902605132932072338536232242108223071624012879766652957384444464265412390530235068040983268701389346131532862972157281178083356800246116074880850239622230322594851953533688211262406961354999219331772545253809175499534629185310568153050886894446239886653985354545447852373387692930449516202848495686750282907465929573018532285631640226152916297104585262142474928589778138338718198885989678645059648407542181613704865427498032173385002512076752476852270707159111188821676644897880938677600954367405345559984764428403412647008711188868660663025092865919346502830464290704052656532735044831112027601018495260177137206104184126311242268673919035618429475327416942254191001037059264401350269285224501064086834459124695519967567424420976954576591870360502511263467985700391945075758137559813656968880241225977276478103535748960045726658913752985418932270381372461743897557174294752846326967063960796717542048415401066708465433024181096946579098352330343325903942834283948639304846439474467749402563676981718652563445958285521110139075012989204514285514516797489515319905435387088143515890798598805666922848047194266719980151012043951844018124364258406836806705260198587476014127273597519448190714849136886000501992990445165401022776019507736143459875813971355105119923428086285724057957705753006147407750887551287831087722291371457911489135217387664693499499066996396400255402172906404579634068150347276250281895436557215155073307244399420287666548494017181090219001024551947902811812349517294913)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [4624934138864881849283102845891460,4624934138864881795239907317445509,5192861425690450783039918681813894,9817250815323031639699891975025543,7789009854957864597305166846423944,4949472510446630737952551666381705,4624934138865324607169668894094220,7058843109226404462043065800127443,10141769368981458366483047995601892,19877325978734260169977728612889574,7058843109226404462043065800127463,220742696074993437482022137666279966250164054260114636730552151587069936989183]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 512 s49 29184 (Replay.Compact.unpack 512 29184 73040367392277675455104121369372339247183461489387553653540840938226611502130677447254236202267543142206832127410791181215532390880153654740256680486129499958139981561351632216461916988576133595939660825903390531885833827707994386960788392886408819872170868902045382319649385969397068132898308470856159061782043338199031396190679923441405218663175896160592456888981581407363405806452862156999237885555787714169258774910609858755615683190500673492006559875607633130864087382089023688973117143067498358972474261793183050147023222140491485941469427656147997413329943483549148651576100150576143395018012197709759587417938216217757153695885363273507590749899405065486777526558308541140147560292708978756013770263269317457937263758063867232604170622044598304289805355678790779681949370367494704073855570875349790388283167362949626981404014148833361920825681865055226920155540487669580646798976434258969506743955823299208779345854358844545857787153476341433310446514914399600186490971030794507830444586314414300827921895741903160423016205256532510609114943993254083419466108006904472016173670053269566424106158620649332337343224055567766324137478901381760867874693030148517686431556338870399145679810602610773914757417196743895801641049846882391622812568220198115109215729894533707993124794364188489672217851976595930059952846604383475352406431942084020355305367779636036603407634509934526036303735123006973328102678285294393710372971530573158631298517951557115348649454695009587052982542551215020058324154675887289925321268846607275030890652335435137252271916072377202485106414553848302724964314406208195428580561288768039695327857538911873854584724966527359759584672586400187516338419087009253360466302835043404698657867566751274106744538229122984914842100273474726254142667017292669022707125226128416437631214290093291539468983313147468948594828948186027630028184701943537015044159543814103529123091585893886239892411090490146315450005013367082192505804814961242204701598281104030726509236998387107853959765469039722029991331348114515189117013586458877225279895698332417982569547025153377809298509495941226434279536382667397397591267420146329504132511603140416733545605975377312845736151973508786923059418272548206191592119680869161837113372313694459284008669068483381241347035194913356083975437195968380275570127657424401249759736389040445327604194334944428510318620430458859303848660082628530222120253003985246243155402740924045860074315911605399316131131793766037451180927433489424693831151855342223628209976048979565077143076761827012108134532599785212888336309662413756390528874769589237786896154838611606987270335378096874629089399318941697794857046564411689203252323974920756857176587911339818425452136413662923614798539494982185442285151774127062856490742892102914655779575521611152929241178349948674700528058870684299743849209333041)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
def a50 : List Nat := [564567155623154509422352594093]
def s51 := carry s50 a50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok50 : fits (run 174 s50 29696 (Replay.Compact.unpack 174 29696 15849820423280694849436722006481930870654367247737090846557782500455309730805521444766101285759304077152472511561161125473157524501133842955429820824216260381863420157347213342321369461949082208548574301438630329820960663506651458094810450728793915346473373855485672456417806619002421167917522375841101217376482163080018805034803682302395341418872467191345583465077994349553407478588070263099977712574941508527191216539212915813664613639136405203845357331240064882037117635782513971029296298346239606030356771352867837449483318865077525379979993952433458136206876519745726673157088354035842749648576793790470231473983726151908170139830869352983273463281534703287511557454590485511440280802501752044006936330794554027535429811909391088562346152342531464716285097962625061861916957779935868924547326385091482367223822862719156110399044146372638653276307268044205928692906887585764565027787293423026349716675404166349097644633170205892588379556855270248900342323924695067425623569)) a50 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step50 {f : Nat → Bool} (h : Good f s50) : Good f s51 := splice h ok50
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 180214354917195808 := by
  have h := step50 (step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c))))))))))))))))))))))))))))))))))))))))))))))))))) 29869
  rw [show get s51 29869 = 180214354917195808 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5 h6 h7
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
  have bit2 : assign z 28 = true := by
    have eq : assign z 28 = true ↔ Seen z 27 0 := cell (x:=27) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h2.mpr trivial)
  have bit3 : assign z 9 = false := by
    have eq : assign z 9 = true ↔ Seen z 8 0 := cell (x:=8) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h3.mp (eq.mp u))
  have bit4 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 27 = true := by
    have eq : assign z 27 = true ↔ Seen z 26 0 := cell (x:=26) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have bit6 : assign z 11 = false := by
    have eq : assign z 11 = true ↔ Seen z 10 0 := cell (x:=10) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h6.mp (eq.mp u))
  have bit7 : assign z 15 = false := by
    have eq : assign z 15 = true ↔ Seen z 14 0 := cell (x:=14) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact Bool.eq_false_iff.mpr (fun u => h7.mp (eq.mp u))
  have choices : ∀ i : Nat, (180214354917195808 : Nat).testBit i → i=5 ∨ i=18 ∨ i=22 ∨ i=30 ∨ i=46 ∨ i=55 ∨ i=57 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (180214354917195808 : Nat) < 2^k := lt_of_lt_of_le (show (180214354917195808 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (180214354917195808 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=22 ∨ i.val=30 ∨ i.val=46 ∨ i.val=55 ∨ i.val=57 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5,bit6,bit7] at ok
