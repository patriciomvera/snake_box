import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
def a0 : List Nat := [39464374272,46181904453634,46182978195459,81369497767940,151738241945605,310099059052550,327691245096967,362875617185800,433244361363465,327692318838794,362876690927627,433245435105292,362878838411277,433247582588942,433251877556239,332092513292304,340888606314513,340889143185426,393665701318675,464034445496340,393666775060501,464035519238166,46981746711,49129230360,62014132249,49129426970,62014328859,62014591004,389272487235614,406864673280031,371679226531872,512417789546529,406866820894754,389272486318115,512419937161252,406864672362533,512422084644902,512417788629031,389274098044968,420060960624681,389274097127466,525614076891179,420060423622700,384874976874541,525613539889198,420060422705199,525617834987568,525613538971697,406868431835186,420063108370483,406868430917684,543208410681397,420062570450998,55572860984,58794086457,63089053754,58794151995,63089119292,63089512509,459650896138303,486040249208896,521224621297729,459650894303298,486039175204931,521223547293764,450852653797445,521227842523206,486039173369927,521223545458760,244117085327433,459651433074762,490438295785547,525622667874380,459651431239757,490437758652494,525622130741327,455251237245008,525626425970769,490437756817490,525622128906323,490441517404244,486042933760085,552014168559702,486042931925079,552014705430616,490440978436185,512434434576474,525629111111771,512434433658972,525628574109789,508035313406046,525628573192287,525630184984673,521231601340514,521231599505507,525629647851620,525629646016613,516831405510758,31947657319,33021399144,31408623721,33021464682,31947067499,31946543212,31945494637,33020809326,33020285039,33019236464,26577834097,26576785522,3664450022650534889795930886259,66311590004,67385331829,65774129270,65773604983,65772556408,67385397369,66311000186,66310475899,66309427324,67384742013,67384217726,67383169151,60941766784,60940718209,56645750914,302267762492004626020765827,274910391472260,266113224183941,266113223659654,266113222611079,274909317206152,274909316681865,274909315633290,257312835670155,257312834621580,257308539654285,556419732115598,547622564827279,547622563254416,556418657849489,556418657325202,556418656276627,538822176313492,538822175264917,538817880297622,279308438048919,266113760596120,279307900129433,560817778692250,547623101763739,547623101239452,547623100190877,560817241297054,560817240772767,560817239724192,543220759761057,279309511921826,274910928015523,274910927491236,274910926442661,279308972953766,560818852565159,556420268658856,556420268134569,556420267085994,560818315169963,560818314645676,560818313597101,552017925607598,552013630640303,3723878398533908750322635641009,295011697808224143180173498,398064284766400,398065358508230,19797929666750622442888318721102026,25962752079892577304330685226324172,454574999821002989960433870,27585315141255268490995351576252623,28883389355891336869634975299932368,345287726633174,111413072087,102286266584,36750057930947762262236,113023029469,102285611230,696956778759917285346620280948422588240098,99063206116,111950074085,102285480166,102286004455,111412809960,3773395998924552176819246731497,696981374102783361978077160749058582122730,101212262636,3733781917667420008022474756333,696978715322273238487904338121409338806511,295005647095979992025796848,297431763849446150641553649,236971304111765484544889074,3723878398533872666546276143347,3723878398533872686337485443316,30506576413988409151515739703447799,101210689784,2828570663971066105,112486027514,101211738363,3733781915305948501027127824636,28558900489821163078034899139006717,3486193907448872443835126157567,3477198968457203968,3763492480381300689685441286401,2069153403848387370242970064074012760346882,110875087107,94768959748,85080165988320244103218655056420966664,27747505070471363116819264557584650,3763492480381300689674971222283,111412285708,3773395996563080669823899799821,3773395996563116707419160842510,696982703574168056091517481936670884892945,1911606726309908463647973576979,36749247256602929565975,3723878398533818623346989601048,309521907741522755330183450,3763492480381354750475570647323,10385811967347694962967165753135389,2466237714718169757560147808542,2468265072334999840,3855294611787321633,3098725050708693282,114097164579,2828570663970148644,379621450422038109478523177,2179001770811017834512662401322,295012731510465797989470507,2179001770368223919152820293933,4107722697297137967,295005647204097169408266544,2416685052970198506357725466929,30992789678531565498054730271527220,39195906360,24795162540335207420217,29517817253581004345658,29517817271173190390075,29517817271175069602108,30108185121534821667133,39846372423459494400319,3134852824983638337,3711313577287061827,3711348761659150661,3711348765417247047,26861305980577678692680,31583672463447323906377,31584104822205959606602,31584104822205691007307,340930363327552033328271692,32174472690159777059149,32174472690159508328782,26566410312165588341071,33649960036470056161616,4143711926126645586,3351060798986621270,4215751927441756504,4215778315720823130,4215778316257694044,129756600832349,402469848453470,411265941475679,398071264022880,411266478346593,402469310533986,411265403556195,33650680691584670011748,31289353326164871090533,33650680691583862575462,3855534333513404776,4143764709665116522,4143782301851160940,4143782303461773678,48701314078768254816624,4215848693592887666,191337842970995,468448598135156,481643813507445,472846644646262,481642737668471,32174977212080062009720,52243088967314674127226,508035851194747,516831944216956,516832481087869,4215875087778287999,20771623995146403417024153084793217,2047375332365407694500056957029581749096835,3109936301521524854325854933380,30992789678531565876379095108882821,128627398491811972173559147576616383868773358834055,295012731618618168333963656,2416739460830457272853517996426,2535609505025602480425011155340,2386981745581888718978416480657,2416732202847744546635873948051,27747505066844585657975389919941012,19797870205724148533510801257304473,101211410842,111411237275,102284431772,3773395991840137655824617050525,5709469946223156043013043959928746906203984289,25962752021863400093065536457970082,4060585995976298829747195679139,19798018802064361204413032713818534,37635699906033354150312,20203696715578226576055978371223979,2416692306082340262381890441644,2466271564641497293737410826670,3050424501049752422387882791343,2466271564641623431916009689520,233964330370480523301738883669832733108,15701586729957516055235879794950007807728587191,3763492480381030438512956445113,459410703171527897864081851,10385851615283155049269660640612802,393640733708740,3224852227480261062,547623098323399,4060598090105047969224826229192,275160580959274943604685319674409390538,295005647258146966304592331,295005647150023187554439628,2476113429001218344078231376334,251482546378110312668205519,113023685072,3496097431305398786334775841233,2416686261453242209024809800146,2846466286233031123,110337495508,309522645467146318597034456,102821302745,696982703330798930958641585321491863441884,98526663134,9087618921352024811394728581337568,22717170354137377332263135847420385,23762234893601007636965,27894593875670116110825,696982703574227489305465317472948042207725,1388496958548881500465190639003944322732529,2069121502376488532262019579972065099387379,3405101791461773812,309522645683396082896179701,138856662036971860673801454674907067695233898451449,4233764126655844858,4630230433353634299,297428516934245611226206716,3733781915305984529824146788861,20690533976862111211305202081534463]
def s1 := carry s0 a0
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok0 : fits (run 512 s0 4096 (Replay.Compact.unpack 512 4096 5474363850042206696929161660358977228812690161480869814774328754183137845492875658201106581915585236814448503603877176188952353632770947325668615591269438505210785366512672539498647952480946256632145656640416586227613008847942120696792012958820514534114756485388534038151017741151299189743259734772776904257786038179165646230722933342754533417376876427525580491022056643233287540771484742829115516236538435275315511004077548470155491527879175743475378402253753632042846160752739971583191989162688218354497693040695736070267914955384208304291888181621724012547644961671182110628983780995093747603541287983743453201723500995919843976873133732816756655100242081238513603524891193034797240549939453442324574440457631159501494895387244721614503933361297810046697115696451560614141477820068268018780735374297711046972781539511679722018456496938124878740396449097984603949173845171453381775909973346238411343167965259038466502060457180695468048142446817924534922958851852199757235676170687940860095208219078784705920905048613910223369971904475203287140122674271197683792422359977068941620606274755937224011592935589095826553514355369615120886109095304116319316031179028415243960627352701813672973740115930870916701081880325647146898042331991247104392194995341927051485484988003761717410399462941011826956253772770679162438074089497820195298987364932144216703088839861593387673887539801283529052908674361700719463525771642532223647007817087417795155575448500860389054476334548813090544783610299493016361954716193778034463674051856574793998277785656377147319607526483553911945512278294457608051135523518925594370759584177993826763955144806326187348038596873623494992526794984785065157300761244445023315153606073211604579375113712605242092104642115622412756393185415768874120382395653010959949682661512672994826062439345553062553096129978582785129005056977633285203978534457215651958458431775216617990038043399692045582251298044936668446061841398735177836664853116201077504919272351355375155984406117268383994917394466031808169723305853187877414600267036973481031803553649588195854866523840187825737937072062053540513521131614584506669674124373545749756652397898852771106259097732423060178781884651675886574160047071939129946526591383949408584091730809098416106559696285724222245712475720754910316324797132556147269522300634652642245433588346395406096121328759377823287910181667578596534449291249430274142071112745322476260982181779549138047225951352912630444857339780327059794142710708441221212667068792660883158661444461892136731356313607590181019531847996763523004756483479033588715597303809790152205855520704761993875202532173291331169619926302273914813437887077373130335925308431913594856903428382464042646914624215637687840305662475184502564691217579529772538906079199472274779950210809132810011955063730322442988741119977148378990281101501606174961616839825053478636939830221876675454009947459595233952231562592492071647501337876450561375552104826961053379420766867259830789052745774535237463807654342852531519543899741177778966490880125140913827437633821671754689862082000817610287943253978407025507088414992743197434705740525659319800344234214545308686589909633032442653715105940842943155448272563413053598827112253524098632510443478584095000462653874365260898820084281107526468474662643948788617397901050463814185031092894126898920308909833812323677478653094555223598367009458428764191748876548941875864578834885374109980133689556783294831483345014468696313122315517098615371168580249492003493167720088945139468952531055924037312958983029870316573983332066828783616770648790216446416787391485384828965568373782911532108258526700631191825624969432512929614615026164198397003702200659416395477147473133169630606020813634508096446178870202917881910450942724119205003799153357701838811111887894571094343514324731412010251315381293072617791035564841310286792391349597073727093491258612693989631097378019827418816981148841437857145858238351043355412670087460512317554788612539054593509950252312740049285651922609185218040679448172626749084479466341269297027396950267723004555844502305573276767698662565875651996394667912366433157400832778221155199339877503391862702099927042)) a0 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step0 {f : Nat → Bool} (h : Good f s0) : Good f s1 := splice h ok0
def a1 : List Nat := [166173703189637101787670385428721013250,309521907705489559727772163,110339330564,3119755196439147967406891864582,2386957563523451315283724341771,2535609509748563508814213517836,86178107917,696979375635865440794415236090391373353486,2337513710559841927693408277009,20284846161032871924516318848422420,114632462869,309517775202462680950510102,37783526058004213338648,114095854105,85080409446555293239122726224929231388,112486945310,3733781919438559667069225144864,169494257635361510844028435956245074466,26612432974071876165585884099514921,3535711512562530955135843832363,2416692303573204730794384953901,20771693319789193640304440762831408,25962752021863400147132920974053938,2535592584787088904005767172659,261155133526665655663465012,95841587766,237277583079404843588110059891242177084,113021456957,309522350427347328489656894,3783299521305122741461758972479,3783298311640982981925326918208,2047375331797450693488095628601432407675458,111949288003,2047375332365407694500056957029581750145604,696978713942792046971073328147257774084677,2900663432448315978,167502200840368185860079440819627004494,37339615071783410504274,30992789678531565876407676505526867,17525992690126003298043480203367000,25962910554358576839116590825869914,302259202013680962824376923,308312096280054001072411230,3350953018120901215,1911588588438081488895001268833,2060145019929785945975986459235,2139403405146746744934171710053,301051014243997462827766374,3621230590160048743,2139420336602033732033748537962,36750112053307322602092,295011697808224134318658157,2179001774795568617424694121070,308312834257920928134238832,30506001942105612290022095569293937,3763488853161065929439659823732,301051014243997454774669941,110876398198,92084540024,113022505593,3909566521305731707,3441099793833661052,3909566521306518141,94768894590,309522350517476503427224191,3333000191993844353,4558164037853516418,111948763782,101211345543,309521021829358088429113992,2900667845796958857,1377629194592925852690858708091605994214031,111947715216,116243075729,3441099793833464467,543216461877908,413470488450011326327755417,4169536812676609585301170164379,1007356113633579989808010642676971106964129,309522645665377284733538979,538809288495780,114634429095,2822658050524519784743469716137,4053725690921357996,525612734583470,101210297007,3377255187533966189574521361074,2139419128709628192471013135029,3733769825604958437173826884278,2828601454055199416,2079929089491877701312470160059,3723878398533872666545202401980,393664624464573,2047372673909416101696358834950747172672192,3477168178373071553,3477168178370843330,4630195248981480131,1916638458125018507984374061391177277510343,115170382536,3723869932510838033847187837642,3060335275214119078536250462924,4053699299419361997,305885389230775280165589711,309521760131528172884660945,30505942512520507894589773817058004,547622561387221,30505942512520507606339600282030807,4053730104537191134,2525703575124884535462131929823,36601799413621196591841,102285087458,309521021829358072054551269,4269795122701570791,308309292032646041167401705,95841981162,393664624661227,516230216621349077870449389,696978714916476474264982386933970236347120,268405146561409287078220529,327668424643315,556420265087732,2337496786336146917072230191865,15255065550300759433314986623613685945437197055,305885979526554850129711872,2535602258555117275268959965953,3763488851832684163550658040579,3723874771756413820453822173959,3783299521305176830838654833416,2535602259293131199588933604105,2228519375481486008107172139792,116242682641,301054408678979835053249299,19797543371422103634332423969346340,20528274693979708235415436524557094,15659604967093457588579049094681384,301058836167914263832040233,301051014117890070554481450,301051014117843888650162987,301051013685478532941746988,2535602259293131225977212670767,2466273990020489103136084235056,1355848462382493110697730643467762588062517,35569466286038946714424,2188929472002876404135522210618,114094936891,25963187852927376764284967647613756,28558900526089675608296515823440701,28558890615315806407566541582209854,4323598591941186367,15254194488525728526929091183088449,18256347678913287934654244387066692,37783417958417406104390,301054408534926234663261001,4125695326173926226,15659842680596105442085650321675100,3723878398533872664338930373469,4017683700299797342,3260977809439724385,309521760131561166825886563,2476177510334736138526879454053,2060181287704392399250813883240,3763492480381354750471275680617,2535573240645719407059767661418,229723652836803212342006635,2228553230421985696149980943216,696981374102783336584288512231770889917298,1350402613336522243860871153350863326155636,296213539789848903067767669,4630261234711532406,3405119383649784695,14686049306118177408229581032952697,3387150241382492785279350117242,4486062470865818491,551988664079229,3387186512698874105117072888704,305886717450398385488663426,3405132584231768963,4630248025539613573,301054408372735060392055686,35274390528624593081223,4323721752277717899,85080409565408419409273415886410093452,3723878398533872664343494792077,2525669720331436369244125238158,85080409565408419114035370538346451855,111411499920,10201343989618291216593736916584403235322006847096797991834,4129922732009773215860739904412,3773395996563116707419159270301,11062394778565036960462012813493161023825810341,19960169131705718057456368527971241,301058541290275644221690795,461828554846755164491027372,305894982708768070848746413,253902021312825652406752175,3763492480380868238557358756785,464033369756594,261150115777978264850502580,227301668694507496554763189,301058098532389076026004407,16949922188047217948074878024024643529871332284,459410703171492704633394109,305890112173789270858404802,253902021276796855387788227,2228553227175755047148752344005,2505885651211994240328923124683,2047288275071379202564536148503400390857680,203564637128969565181579130783707655702222508655098651863177899417108541379568,212689218214041012613627259220384060402,276872497293144161027920888,110337102841,115706926074,4630248007016649723,3109856503562993133419739550716,4485992089236018173,301058098586432271553434623]
def s2 := carry s1 a1
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok1 : fits (run 512 s1 4608 (Replay.Compact.unpack 512 4608 2315255888821418862903395405448359966695070968690957163739989149187661314355413165246937527959434890437651348431065022656093339550062366260546974304668897722271110377806509826351532657057560657984167209829872996657241529560106616903621670023439997770170457857068015223811354120506159817188624536743872220479506450882564855280797101746741167200072100980067759998979492675142527015210663328714876134320684253355542655722255718659067668239713143028978903844341650704266667647051671217639781358071890602322501885439654990247733496864825374608362652473270546611547264832772700911794350331287960648999793634212494492244207176767961840131069521118642254702040806626181134094769244261262010819003306264348688295253353525675247002918538584849809449873391179355648628192421340846001152495159930588142286924853433661221931026612893997815045818991906524896624236028877904696421923134210892081721284523779716401608856179083116539867809843358379532872018114294261039497275703549856204523396425258766039046424856831389287037646780919180742875224138087875306986315540307581166759464051416541648626431248415125267402731766237371913432651165053983456778626533736047043979376415751089352021289305194945521439501289534700460175031540004837182642997104283439321258660801201618324712773247310762314774039544665652613079028245075096153620155566192167537428128526756687262542517515726414756087155624511134683284111004582386488217808646927760063963257112601123399944334554191609453855570034436022128939218939220873737216847966116497077377579516407605813209416161195182100823160606034585187553519653130290404685307319370841309486980261694026730885067187109402152390691597119081275588819934488069797555709513522591969934011325480788682629921936281108042518548016136233585684714987795274297939780785905835712009302127670033483846303515914351234354738444033518266040315875544499308694862844905089101103679597514355605341162804492940043808450215336416138915435953602520294582644956259818280933442537688211324628897550139440512411991532568009876528886015888002531326942449057612251367965158006574454266701257150249298118499296481307464634621448995552476428778594731575170543269248856189190284440339610247967732575629372164348416215523341658906152191869848080840165649698599731231991691983705830742267665537459990443531263739160518449555205634782223741699854180752997450017804509804901231439129922689775401259949822310609976814635280381224733288601477969604250894034984627203879528435967988439145139094483147933171335372434146126656644220112840551550052286587008236396643791143296647665919933929953787872231905382243562800233792167155096356770257909730336783786248933229364752920302387235342175325225699425746891198631151332679437821757828996669244575004580708537911918122222904687302865298382389924805573665491863725758383366558851324051382762112428426920015388900328404354686812912884104375973870375888741306254482340518467904362990085536931972624997151203774408547177621375870513201603280038006551970376855402559588226218129664364042784350055361722129337221663953248532621223020111736926116271037569551578416871190271637903583446725858688120170499727731606512342047420176656269313410880090295496277287831038123067549555980850577490742011238512939322749378201144665753600341596935865257119111714279952284237184014635547542089747970709548593156121299634637446891156690420015146634130790418987213986063043148314458241114584689248442062424751290879691951773043753675978511749190223172318668586739339818695438214271406347413069212094378014374720577916178295597464918743831826224488967355108350915985105292676827262501013169165931739577565393484638832559919746193934055871714970650215698546875474540920338137085)) a1 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step1 {f : Nat → Bool} (h : Good f s1) : Good f s2 := splice h ok1
def a2 : List Nat := [165507141783267514213567019254441710596,165506411458017094789034281427580097543,30992789678532008598214867998970889,29517763210385475900426,301050276302176912354677772,80427705743796209186721612236208444429,3179184782133857213492353766414,696981373615767782922593417164850370843665,4630230441943569426,46773628223418737879296611076523108576694528316443,2810433090093224988,2525669720921750189614031705117,3733767407458171298338079642654,3033356054449313905659725666533221640326725931974606448425497413719084,85080246801009736745679428752467891246,1377625204962054981138424988636404317819957,168167138960629964927652918398694757431,5149717856332896009982171947364769581298921787989686785101,16949894963462399488485355945586209920229217358,17850659854619059009275737274324047,3981527350535787600,146892432085930503468685570847589274715,620380932184159112637305495889247951196403598538986468218654889067,696981374021653704218590987582987352151155,143571552913659166719270457711142278280,268414002115584923433702537,122303661839781743994079363098100929687,94768239768,696962762638974782829834699979537490384026,5709649634588562268607797672161985380414723250,1377625204962054981138424988647400507839671,5296939211250557267789877682044541268426718251719214896609,661566263524779722234193130482530416303619937146901998,195422785039042403037112675275386382678960125819632198338613908580471411512831]
def s3 := carry s2 a2
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok2 : fits (run 512 s2 5120 (Replay.Compact.unpack 512 5120 57641274312034008527130027771943450324585004546650729186689797138091662090841989127426598977415765474807288235485907263760871740815152827290348811445817522386679623300079398339440908453111015225601087679112216769851615685673705507120291990605616657688453454030621959509020093894497434456502788730288535536489858903677558821667567379825815690662167211260260486806636487792358011586493621742997733534740670386201748747680160301945332894370277436048333317751913456471776794678184766486709315830684550284218069317752419808771606032332235413362672156828963079713615341924964052163928846982506782957383487195769450442147845521409518442872306157091362245773319183578601704222330151299268824242484174003742695053466232884860943566715243718821769274997469286972228004576177868571014143058552387829112903209431116560670671521240163271275818451068658751836185195144256998320829423393774542716616031444158230023050071601460438840148018336144853271594240419583064127956635160705659862877526983722047583897698308149338363182361930491659907206149859510921267659704393305258337661522280050333857885220338105391269231669532993748870938362529404194027753513109722828209428151777712234742712536513641136707167464986524968412847444905494891024722398766805581563295748101349091013004052260737869807435787350012508009867158547979560595605651015855544119088277318522928233259442050595629861259047832815969325682054372777118151812833774569408825879570113850085001933169846841429077688677145323412584652384636178229916441765699702208183101820618757959895804621555856806903177270215654028056797260026646674065487882968841488117556507971906633561209256277402858085798847758464795889654800468127509786581180058205622867714434122487125763103122084897413426103738153535236672671205334571353945813283966331861873995780165985910401074400184633038269401978239303572347811702731160373943882014786367457191891070018371851076271626344992366111469466004455335273526924026039230958388239586439094887593101437803707009968125621980309340571939852594956356929497381128114802452573658465985828529538645715843250601421065485460455648039971147023162631620529456735400396572794756549374867272730171330846033361604508963956825710109981560510372993475026247745584513163386124201885548561397331480988119288186876504597331364577534391659088764930011369206435833548170749038469373198647734042764356080070352912574554978510564567704372737612805631832312800334191608666110636065946295079974013690021556562421297938305574713866873790912471783080920950035366397308521823861314108670154596133710177259500675729009674117582904532584808914198319663916700307849551516577964817558724665406056272379751403451257738406381801102016779559744175885723510787903740993322024256004491170107528717300910383481986650969370471988006753215069036413287650703209204606692383938805186694443726997814136090)) a2 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step2 {f : Nat → Bool} (h : Good f s2) : Good f s3 := splice h ok2
def a3 : List Nat := [20122289672188537465622166230963968,2810433090093225736,102823139081,168167706273830821572112055185643935503,66139952339991751073618510261680131801835326150432,508976661703661302822213410,20122289672198130222900457934854105,226177628990938454468927647681468474021213035985336291423758565824706307397610,113402812346887854294018511905935913771503122459948520794278734527074941739714847968008191]
def s4 := carry s3 a3
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok3 : fits (run 512 s3 5632 (Replay.Compact.unpack 512 5632 135307511569129399843924583152701608703340873104960778802885914030074840587028269204792516031057463700726120135884358710744182365743869683525625252644150108715697954390907359460125957836893525433583772994738387296115940562636851032239427827311205790810210015648971802867330911602159739067049599645155740918300685373479969395038495334678508179217824036936897973116882559862714609943079139601832514933482506611397164487830936615499689293286908489031540517388636147751067266868357458044952075637191157347914449492116050716864645352139792716489314516390349058282321167422079591635535798061624991021905172601383764848401843253562503354743481791736509875013023668870758456779873981408592021395546694778758583796729493302831386581116316850250327755883511492791866498424515975814362264803062463766047652766476702038007934482644117024412286542573661956107722764862387395720911679607292213625779491725991483243637531811455593030696837593932595721705511412294241693579826656198429854073214989010141691601340463139831850753884833670882869803196323105102467102753533405132031207786265134463574478291478929960446621668038461858158769048312275233192911631072586339693517807864686892016381760923972390409771304059663745749135966466879670410289072959517282355721912676785331194016152116329064333761702990106431996597601299021192935852639798868879231948510291725318694300969342253364078116986619843256967156141314031964869532354805712240904127310584672315704934358541441022250097240703337605653809879403197179159838866870860243159104846429318601845287231079832141634810723727735562009215327594270579367156747945930520050721813473640983631683304225284123938849848115407041746536116443523947329631192934341735381403166907908061882289773945507842569999361424548697377244709438209849355184455445612872226938618135252421751561909448206163435531367010557044192080900630088044516743611601920030816329903613678668824863473898209780405070401388249540465570052194835101586782910560209125664863497445202654253718938824724188800205714174379845931464060782109568557160748317294541380789544874651613510743993365474622400522018411914188324205120320607582768498925328886671055321283758009557949638047792783960731562881784012785415040227765811266003174037413458807326212277071445369710970374852250617610362937084723325063656927014717217793466766813877235223022122326059788537538236378705380064298812553462014205904905859392155241746158423695546924030226391490762003723911568893067920581181155374667167429269928798485955105274655536161403688124695934944155652305364002891765045210245496232318635924587818631501816806829918448078710506245986731277788297129854586790095170228995756613329641998686505361672521645791139962403145923831303532077875161628218205668448)) a3 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step3 {f : Nat → Bool} (h : Good f s3) : Good f s4 := splice h ok3
def a4 : List Nat := [2456334188499577274565870655527,85080734143377154207030551772196116573,261150557382809166008195281,295012731600610368238524627,305894244658814945802492117,2047282288190812301547500559860902143989974,2900654636356606168,23762162853617411594458,696978714916545807370400921198742957758685,10223433859156518355135774653356255,3723878398533908695342758238432,308313424697861878548535521,309522645521213707139389667,2535607095586705494855033198821,309521317409670403855227110,259942518195968130805307624,696981374102832885625458265680313627580649,85080734133502650473727616095751117035,27666474501114692461457323891497203,1742415213866376141121909435269780821940474,3369037809536080123,2179001774795568617424693631228,309518217924320462598314238,208701534226686264848368706165713475842,37340479921228655139077,85080409446555291025315261403993479431,37783490024808610928905,4594166460012501258,33208156686498232375565,4053593749522487566,4053593714894313743,2535607091159018465829089351955,4486128434318416149,3763492480381300687475947510039,25475914766627096899847910121707800,9318321265368873911149021615724841558600435135439221463331,291385068013400438760282405,10304702164991478401066422056655144,308309292032646041163241769,2535609509748473419240485951787,2535609509748473419229479868717,37635573774458804377903,162184477164676966329528653120705009969,1393966072005891313583303992896390014179638,251480184870609704674924855,37635663831053085710648,20771713134087215055784415351216443,227318677565578017557153854616320645438,302259497341747723753036095,2900667843649476928,37340551996411657492804,3050424500902124420003460684101,51428270743479997838819843187676236007865879743506146632538449,35274444571820121528658,37634798873796911339862,3723869934872273547238477404504,102822353241,2436534410725430145578361461082,3486192702064917774345849051484,757354908203175513637917530685531664127978914371606889,3729330174547204458,4269801720039971180,1916598574063458259509621684160089956555122,4558164054496516467,20771653705711036570010122649639287,2476109802223759482598521215352,11419337388782780924555013006094598384135018880,1393964741804221002479084519859043618003333,3387157494051966750919270111622,3152895787706751368,302259497341747719458068873,2738375504645757322,3603101826064488843,512428528081294,472846644156815,163513948826715592325604758328233826707,2535609513438380744113234319767,35274372424054317783448,35274372443847674567065,30992789678531565876357098969733530,696973397598874832533676277728827463965084,696973397598874853085415211177519138511262,85080409446566175637804836508893452703,4594223630059444641,4269832506096916898,3496097423040248503044232190372,27747218134252147841446,3387150244924393752633693903272,265991427100954327112653226,308311653612226236653705643,261140521471301152768432556,19554471415985302552983754734672304,25962910554358576839112192779360690,2079954478262363281442927647155,3723877190198438995841274091956,261155133526670056931203509,2139353838155034741221621406135,3733781919438559667073520114104,85080409416835059856608916077070031289,2535609513438380717723344640442,29856974738307892383735692444309947,3477168185889266108,2179007819424666690570567653821,502932032605588156948683198,2525689064472805861821340195264,2864621454982060481,696981374021653717518251031100181190547917,2535609509748563508813944887758,85080734133502651802055275002784913872,68906675713503955017917880310577506158373622978140116905533447044170774056810456576122981486488394239]
def s5 := carry s4 a4
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok4 : fits (run 512 s4 6144 (Replay.Compact.unpack 512 6144 42724100811609689504313005552685492395462440191691991719852924670833829338734438515805828464059289065560952939806991840368969442904103380095078226945849371749927973925140489990406962223395104143616117684107729136877834728616885987214108226061597158573153442151493860072422371942912976240989796085737924232341599077157197226732470866907034863511804439203892725595509109937670157994147497434831466475999303734917156383941572444202334812826860631128200225467260478247174284984584680125077695749703648228605078143449043825538776432561123664889510841937204059394348947571073927426846605617447452375276796451338409914998002106268980777034507278658932391921576983833245978371912819126889475314612348936743427928424542245665287474841983327620531664753293932090681800674667961902981683137238471954306820762720831646812043247396582721359552447082066974075128059160319059791336976414268646573040698114875413974238816509582311269163792094655620666088736952406160066737249902828056121575795687967489492279588945174459012112597893147752617248257486499725388456751843721453345293865748462244731125094330200027907239677436734579574213857659592324997360408113019235702271560963628475084665768193154687278809549065770551131978613905376187844335742010477834928216706307788525011889639185769573977112112541336805926417560091407236681782071106009743045058611968912620562111371813593420300280795145579075974368657241210411972389369705597017598087757600397602104272413079957313726875280149344579242483324416460902672469549071185387230366426836898539549192217990099759374890763336940942813680858166770394780093383313783879901731330634735619601838929940645563643385030050012673913193016020968374118638293949818694212795586438982072985637893129208239447202638715069894920095708764349618557495454935708935891692461031108718182435038012296484595789436884020544676485558681013731621918163450498025201043567342345008198012353259906446647690550997506964178812620044862325603774893624031328230274926559554847297585299167107397630556147797669423836964894375746930591833266836961317483212625971449151021228543713841187752977237444318880673375360233995960722085246730746397491435076692076227034409914226650227172177117235588237394384985245089066962320944866627604378620778312444128966433523999131178710774802271852810894726345720002817859247411336787436965655223813416308365832076832909887009379473823565320714919797446860734089319602923845883459450353551052322926164070342107438136453426361192914690038287802760447258019514726054407670885316555769336570468758315585354244969622114630391926391200430266023919294446160003924433027660921960947043232115708466600878924804645694720350381544253038393357460445550253987567718371273943727726328683969120087932033825621316924517039799047451885163231901786950700808647673486011567649694565436675821607394885873278353740514355838772272600537420432675100672159719125074368168534951449394920900221590848282914453680904661124198132243867592150733294770284804531100691578226653334942403537302631448646708600804435552184632302820536223403621848018781580314197462082974662194364018293771992369412005020016208444408416)) a4 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step4 {f : Nat → Bool} (h : Good f s4) : Good f s5 := splice h ok4
def a5 : List Nat := [3302963748643606921609958756082751560835499564028138833158686505376265,20771415989786255937234159414188560,3733781910583041524623105071712,2535609513438380735317409569523,4053699314449914671,20690563683795981453724519863491415,295012731618618159744031583,20690563677750319049715484291537767,2594321892443200371,2525703571582568891661859593125,2535607095586705459666366143399,5709649635920062280537047598425715604206918569,20771713134086034446171294494170027,3377255186353266526451082468269,19473341764272217500552294321593262,2864625854103821231,1393966071762393449945506189550689575050161,2535609513881156660471224081333,170159439827955186681187599305086245816,6253339158718204995934739968746500854273643666464874077145,766340952313981929279176497640339597148516790251822046,4314012767138057469223321844046864695327146212041523796483366926064621,40640933782730119825733059083790091553853006148467228986690097777353432057,1125550651346608972420338051433223636114951555322125311]
def s6 := carry s5 a5
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok5 : fits (run 512 s5 6656 (Replay.Compact.unpack 512 6656 335579664899225221540243045334777424989413385912009236940670372983768643013156771125221278496063274180704645275161826566919598084523463371041200035083801573495706103987149916287234940361875063934040012508728889664102264173537659191586763680946647277854789397237870577822736076196985235908064979977053902559880840471736086904230268278986868740843013906484820045510635702352435748138345829831697503310054736920425353575672051917240496616650193727958913204599469675153049033786893572313636939192900589757540872918650092260994298418011630873682513899666707377494141720335100880599900776195727822755963626152189302913936458954676174168841306085722900824460321602646408732458127356042140523299316421834147070007888822356523467154761378772035935766820882632035204236266668922908696263515496638203064630939534526335649191605324028801478743541969988497439556503921567047740118324801850878875513974673102769227070398426759703551877585472477020359373829705760169974261486535432851960742432437865231038957309039175931948283522961606720228877154991923583083516426359158694697209429653440667870312347060923638366365776413782213497311643982951351416812476739851728472985010945902344457417323653761781254399494137644965334100865130380443530721949557431905879736301018579227333709678422495372852628951782021086209721730136123881104657592527567837664628219286423876775743783117074214646761919860710028924586450933445641507285851025975018374961926115803788932934907301912844183983802084821488282073472009373294520149051022677436309047484108720992715957501099755656511386379045608172464938454996076085887392387306856169480487219283311586498867200058511447850724987315444795455420468012108389301637792711114902063480944974977601841016855779734686991626075224745305857690401572394694222961516655569900678320129065039532378602993935060306396689497405844275986515797439420179002001891794414388276750154450416472817130097221164102323601818953694598215921694322201970315011454611256681858586032526625349273665261785911677448116288857613979506563229631872739298708666638720823296131502702444744568975766692630067197312372062415546311419820599855618817275571937446267164650330449263141981383953815699315869821364118138565996079566653275957231887842924981697352079190568080503186441096015909740140416761379606873917615760031466870502060767489338158872718491069787381366331217462175493462455405135575829722619524780449509384659827723331217463879986871934807743906753063480944219000063136184384023531383413650672898769358933882882603902499401238363482881315232333681907260615759369142899589656297457860244613325568083541629059390083765908708880280998268077491135158143854790820358396145517332245552905140456787237187947683542792232983980522259339799994279197830590974686862814482164672501048004838853393017222278086511181573703037949251484124679499051604597804672)) a5 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step5 {f : Nat → Bool} (h : Good f s5) : Good f s6 := splice h ok5
def a6 : List Nat := [35274444560822589332721,560817236548850,20690563658404405693629822644428052,20690563658404406216047368949898528,3603145814046973217,2003732131537542069766782277191750594862371,3723878398533872664346716020004,309520579431803472500268326,37635916076618324090154,169497097648116105216727807098985553226,309522645683349901532929355,37635916048028336594253,230707494080027133480848586460345193990223621471937754226736788260582280830321,93182014782075610567310993237932881674110379400699,18511007032344596488979597489360421305637740031]
def s7 := carry s6 a6
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok6 : fits (run 512 s6 7168 (Replay.Compact.unpack 512 7168 1134086430640092459225326964289593611847004915822183449479569643944630947349744738163909975818308524368832598498619087074214447497896276380940558451522168955364068254733219746934199853623983761184319799834353480603313207104294747280880453667350895149579777934184823047837837735754568424727713257870096505905891949289239618335708215153996138393891179223624544747277617754360695995229348496047241713774790348780376333715256564990090660417784875757624649412624747926730772152346668303906200751433069028610611160771557792006145104097289681987734916562476052821135862346197114610245255708409825198328259524566593611967688514301635642750952244903889522623501367848473472568384633160776313393711832643150686072089929567560176338656939988908533853171139248210800680212936205240158269841883396678269150757875827433592382540383536103934372453804499097609091072831517490283830942622556821371273563939157090566022584300697371584160583857154182253316575325903204566643498620108372231050218741874851348317284006438854975751335299473275807975215068498836937969120470987495549684218960069098469955655574926324097437086013584054694585428556671476211666801720569833444784032390016903992267636874518186630120009740952133464781469085097290218155513336001700550861409416571892779023557048439744757636205271234844157909067524057046051116175086902620365689405931035684414972308515874889484159451033476614315181787825634970118896274535160309918711646240510206259884354932471923008220860614176688198120243584150589764658896885879396951573671955523812828984585850443581864682591363909321879471629604054006696528075698903192302203506144130304711800294511061428572427547147559946305686070212590322072975877555131959792832347641384823023577990372745903242897444407363618282540591343301906584894072675323273622813068938864678187308127471183638618208250205808847697583859134856506374740734866989395586525930898245952940318387737669097009355573170177014300436844543339925861436808305971010228385084277289678177579103772753313820101511639666037841559450610012928002528352698295498563173489723148718642872719304943415916652474504588954910604690080752162684220806881837803693685184480267229674960843002000854060806851363063738662960209917431828643104373623417438566861901285049670327525024718555040008303709376118289608791472082047507459230312525943913284869286502358914027690963353251112654795283763087932438061263547316908149854251648117276022949485564478282901873891852973333860047097907079128429872888124125491069620802129623423029948587575912055942733884825540636107659301324885082584019360943553773422825741298589346649265113014266811728935835456250236370181298872025145001954608921046763739632880105508917141907533140828394724151176571468319907782541380587924718029243752167648005117)) a6 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step6 {f : Nat → Bool} (h : Good f s6) : Good f s7 := splice h ok6
def a7 : List Nat := [143573987109859426783292477270082625126,3260969004756770609,295005056854177621121867577,37635663806857926156118,37635807867068273139543,6277865081356184566142751337950961747344009166211897368439,20690563658404404360467565450010521,20771713134083672740419935598288795,36011359356102146695076,2228553225847157128276899798949,6277865079163396843241031346426466256219020292762082910183,25475914770253874358691797645828073,2228553225847193157073919123435,1043089250969532920060562932718014202276224335954920305096627443038934639863556435461892382717,1328605932012534752951180113707479859372031]
def s8 := carry s7 a7
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok7 : fits (run 512 s7 7680 (Replay.Compact.unpack 512 7680 12400348269530040394835134432781905984795032941602028936098866925270225200175193514066761164607421680784822569973946907869737882562316028257560265682507566876163179043564740526913531878794306727232378070191834350755117196531532852980710091041461071486346224211808452756077845791768663079442127473365706041729721859381270991756074621059044777111681733890832556927829054582918559020254276984017899164438358973587675171369554011959449815812026077143038645487840294333629583436582873055919024025946878747808184738657296246424903777913642010324697399937595082584067059690168377710977283120776446138178664633108956853425861310081207303626875901818959154194336319016268303771455122977435007500585376432786946464684719009331815577543231061542847738704592760228482314771607736704979738406935542714360922267095853736941947026900524241098088683730745737185552582226891869421125770558011663975453774859146842906576238135358718268200079924968536644335457411630270509484686291063509013605711177621170248224104485871410392255829094922009913496847115519366999217354806578423825860804545972323035144354879293026477699335538705241481987245040662477335149684441262023977570975532784819540861825959402500512677509395537921917291744364222339044208991478442705080853341554895979745843304896281675716290881824621064502379050154591349457500258443310240402691741579761697064875347498784269701173225687069087105187019416230159469713570762403632719007368104010912854616527039925188079253535651782954440904998491355222939099555403519612504040794429346243157983916380136900186891503543760784838356638656572529305361327228944912193573413455538075229751114993208007019343235222498891069770747733586496102705889320161098029666221763749167822505741091216461650002838719825924748451651387724225174552577779099434308153563065063455682033951178778340252670169761528953604060157974799141177130062466552199882362756199775424989490189501387180801769184926207762116447905312981158845925352277196088266706493947347541996265141278907042252328743977091434200343187213491520049823064936507907316890007620322311920871617087283824403109600241505672018970384815461540832565870007932271368540919934529775720432220034777281634339372783523190408367837156262206698363462263248221164822453323801051475998356514163036857663345162731823180354093230412404687423227058960426015250594833547035463252776316937812867932022668196649674628780017410138956790370036640826884850653315347581879027875974382794525197670009122512857825484665582928442921483915458194815650414859973745642185196678076361780129441970571663621281206092659792013644710146476400774811092112423546183598395176937187444700931587140729070927559073475413414934604302941107146617119675919418444169634017076149280451580406758632360330817237)) a7 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step7 {f : Nat → Bool} (h : Good f s7) : Good f s8 := splice h ok7
def a8 : List Nat := [18555613971247211487010452786793927653337112632,30830530399283614835536776303386682,1388501613280131897320932553352704697344065,6277775276464138666825560312035785358455899638080397811827,5069032781183353484035836360945258661306461251789031625713718275219585,25962752021863695313028309580292227,2535592584787088904004961869956,1128513115656149547521669260328633063972963357056573665,169494825839859850747184156176257065191,11419370055888788271192770119282010952311152966,272032071576048405366612296,146889511369394916912506330647872020809,20771713103860527412232169717473614,20771713129248412454085742837113168,167500658317420175182046066982562996571,51227231833473596175982654693262609356290985883547292286493037,2525686645587860659281306329456,2525686645587860679074663113073,3693384937730351485,93547479497840953923497059054454447100839478862333,3773395991840173693419877048830,2466273990020489103136080011775]
def s9 := carry s8 a8
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok8 : fits (run 512 s8 8192 (Replay.Compact.unpack 512 8192 258546680056950962882088183658456674076237184790397211556581558020501199044778676629557924801183147998291458579231442212027940752615467854916498810459940719128721548841694412414375185775884984265577819813742473181990044386028958594043199838437574781209705099889807564520315492402514384848137284070019390471723919809894389511214142508855317096203587567525923422310079500007268184551503794840526337309836452742691311380190720719918934162375350378305260357282779956213262944856333931132874816394808862659945158111628267479987261671567276220271812291389580654602522273989942581314637217927801394968375470102011954625530919823473023169617444518840382250578598560805033374467804116154088574981595755083506814532434276160942343235980956040641970809020856479711659839390644987105360316068137437242561067969397162337554825136237225531847214079784208613464260134274619074115007728921533586436359714456709169103896712498537010168625299017841114646983650898341452721639000841638890303607547560707230038569442359755703108036468976951593861890652033735693763733078408322166040004174146847550728857650250308849258059775184507767889185820608469128679486098861401356777051264072082996614287437938011270232141281738093449924260914822533074854042262111671619838087910804246329865324058370341052853227865976272927874694009329097395389887295825077430388436272360036410060931446546935802147035161119170191568540964628174802659142386674754638209825887830698045101425827996728217754199750518808546840508025125883755638938440466667816246924593748557085910242317059151900142779554387676835111242672709092586186130540044367276245129810830900607531174668382170477658786433942208704372883185495282571805672591011267188934281446432163538805455215508494759700658069756025090845391010270675081257130034330555061974134564277587280508312155326185589899026709448067995293392811117952285515720184314156932028640891444287401327950882449972959117741447835790569542546382190340258209987627846497379193775327164534147017612467513759179143510292944789304487381744148179105333312974372463878434005142533781747807190525287711609851628872574659941392645194586025771156538574475862718487665991945897212626366848712511165389809409540856374202951895029088440911760269806425818088244551647912669092097727292863420272524584546432421889868080341975570408233470251561645705869786031733701779717486011011778357474846033598020115644513219752370558865429092930486329335985207037274046123583972074759351408018407955714828025110125077916857022556397823920963919602160175182286164296390548251980820887209918202273072178138426336987441587014376591558712391784458004103047963554260128422155273625875022805539721432586534826605115750893457937609524122890361147178269190681195371819075363455803784937054072550456060415859530230118923120925851927932)) a8 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step8 {f : Nat → Bool} (h : Good f s8) : Good f s9 := splice h ok8
def a9 : List Nat := [308311358410295443220341271,27585225991437814761618774327337497,170161873994446093104884662605880500766,696981374102783336584288458179772557337123,26611551472499923318391359467463220,11419370055888788320739387090959593765880373974,35569538438201992585943,37635880019229707379495,2810433098683687720,170161873835960750757325718839895237422,2810521070353425199,766340952358626975819041344933832720562949202771092452,5709671415985387214280922161650049456648627173,3333000207026234343,231607150196253598970999296874408327318023956769342429883523849276475660870655]
def s10 := carry s9 a9
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok9 : fits (run 512 s9 8704 (Replay.Compact.unpack 512 8704 450758683793483261039753157273767615588557372020558512942089082461814373496069063799502831693596575283075873066747660914119384985974595799165307260540317923580080686437701027900791142176611430337006316335357921776450368839191649035157539979365150079064826005196797562388097980358196931759282009534137874815603304699387369253987479061193410834413894278549965758199036766083698750252102407400770276484875396789540621227336236300972742562762772446112591738487928543608620432037933614937692496894949780878501999525039003384210669236318609139029462740153980997394607825023368410223022774901906907278974823594391391771080700933125853175530989608868395560098931126750188497420796503642534369642773540149107841644981252155828556143158248016873374698981139133530703809335102132393725407433457459026275739949564896643287221767703565554602618585644436946835624430207408345236321578210621182399143331997595299479757076900594417498189367604652412424817524343565540185274365437917776430393430615440057660111276647341750477038804244894280339620853874676395791018947560197942077086390239802487677878689781408777137926656142785524270259648432191742917082777822309347658214885710378766578162189024962150510485768244628509291798542199714246637639475811331143922916472185869584440401900774015683817315303200064459280601140109925254348179937475889100503952590123662848169446124705468841181536887688870346045735683279374633391669283412678596460058688365096481329340495649110108561708400684551394224232695114726976115486455919059068537540605155024096307273593171103257305823188757222587956351385898134279040821764533077795596860353796424402386158817677514797231856986467779213287501286660845318545385999886308323021190225019348785122574510765836591711684661589723158232475061257659147627692193504544788335737931196132587167215588229345556659559592364531841664684023786359222251394944394093759507693966602933001559975875287338310614397565582450165182721250433116907513794102495158154530940858031652305187841158648356032345551107018025849246831867956345629755559518979294742559876380846277017800583600651955864181498058638400634085605862341310353667106838105488065516722827033399681406301543935405347410236749688515635459799116404998569238443364744855820159952373532063018635847535341599638217793257153107682696802452389847904751320954338045590962034429441225338354815187357800047325928851616975730553912892382167046800639785281666855162039043001894403161929667747066149072994674160466350728827899170941275251532880386804306669452973881332724570960609291920212117185474683832592847980559747140986466122327099957147085644974109316973472265280719456055682710732031937575071479173455062901156554160491113270804214074887136590829603549681050272289271338129222899797290957229034320269240538176555363633858606)) a9 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step9 {f : Nat → Bool} (h : Good f s9) : Good f s10 := splice h ok9
def a10 : List Nat := [3451292822257926326943640230524151781573579924073601999262674898297872,295011697790203145453446164,3763492480381300689676313404567,4100212171066924124448875193496,11419370055888788271203651632250163332294812977,4594197233455867186,421300393955045206647718407091889459907697273933063676625827308889,11419370055888788330642907405242635965073368505,12683808369403289875441466185766751528780860514377947107041848909899456854604318029490180588217855]
def s11 := carry s10 a10
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok10 : fits (run 512 s10 9216 (Replay.Compact.unpack 512 9216 9588948791360879936938332859672528978027162618702015494326755414215546003324716970126508279544550382010126681429278525920437861314448131261461573680112217185114967892089296659607437833970172146396546730326264310414375419915930162985165046235033003689658271771151664116795274481122398770551179326995653752649866792536756728195783757561519546584551418293827748982479895720136470581000217620462709257662624791719113241128299689334013894056787239885900190160960001389833785292197680416687928632498632626838285140137431706244555869055173405110088902776931754153441096559730989231497238531363724861465119897380062788119790991767336452878371266317778893234429198380493985091397987960762005298918984355068210984983108155048767984356439727938829240496948285969899843142240244516478055346254525815937137420587105961709947283958660581059772576600346356030250549669139249289322549372530945066015332762656344594401986116940352971618846000538792289930698622804704142493972856503170787848410677986805856242801992575313159847885752249703357447718215846286308893580601492065623884815740803240654399969595182597804599054807023438513035303904917152984404376542959887658009095868657916354544219541584690280555956752598699832593182210874072715053336427648239384378906984259682613043065211667687086829843548531218029008508302288827245381638396045625764084864691539188663089628853050663383846405405302877451949846402932799193785588523972049214568736823756586648513008868052956363524299415238814539974594925614136613997686242715963794731467291806097593539388309327514893375291296086642642470959208114800314801094820297387982514422684141547231615649575795738970497200892178687502736347710965586625320661222593248134903710337651840692278366352271205930603537617562209998897779003444393583927404813579402793607941678081972591362081911669842844094978544040815049791777157192367084532328750373769512540324121978059426998914046061191018717118227330336365789873807248696556710157779958578073097666174450698752377764017973204481505416393278320959174571489497598723865572240573692882664551343537930348684174709022639477502704449652976707623118644085916627387424732760006534032632746687931311327589395775830457449933399712211248190286186039865493551098270290148677445450431733217935900376601117634063929503304741545095775585901032695291800139308039962491417533062165434183174203451876058916321325708448781942464604133024884703080935514676542376987468459028887568692021202559195449115122325695831926248710847358911928856281318669788315186989052827433972404282682303159625866704334264518437354472014260998093962875575968794440945944236251503698438642164133750686216032405309483690747555440532479273462111079118147573161054796089180327763357669192400490517086699939005349720)) a10 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step10 {f : Nat → Bool} (h : Good f s10) : Good f s11 := splice h ok10
def a11 : List Nat := [419648862717993012588345294225505205884680709511527817810656011820,309522645683371894986712682,3763624253738522689202814822029,162181069709958823165982806009686140578,2416724947079145512409830958764,12489642434708058248482170101623850210758928047,10299028608455465273122836698618619646478303205906263484096,11419370055888788271192755508758143032476477358,2535609512847940792173610346417,170161873717110042143558576968635262902,308311358410288846150576055,170161873717110042143486514976281896896,3405132584229152705,3333061792829810626,394969106671361936539343442977781270397752753963268473332347971531,754362849288534500594168210103036025508614170792175582,37635699906023689299936,127330231016535391658488061768473012527036931333893374935632146067932261572860778186450943]
def s12 := carry s11 a11
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok11 : fits (run 512 s11 9728 (Replay.Compact.unpack 512 9728 193573915244138364762038563697545074867633359282627322601420458731322121069981971557663428338311283162988360533918449987178275557740391321134385674404287607403992594878652278396718339121992063456386626460606084793281806136064189076979740696791775493923108132633754600157875444739170473113813726703607243258917140649957635202404966891401072665690141200192638140509412603162688293709531093450228914043517549294421018280803416952172231039713963813200921100951699776192035540678496200538725748533649150699348843243667420830362664259345637292926752174924190371268972005392596546515312505908987628801224288677131413603257900736666224837202114624625796598620089108499776556723863613227540643429811431559600700988103813889080389553831455227037705206988120891430143136521371108284674091894092021877374244065910045888674141567942531073183559112908282431076784711299745916613594674161872196246465691552211513175728597603618323863321773662949745429162322600748502263044632090516759801732681963294451126822110516304594067050528845424253584955290605695506268804794599831257250702322562655136193686903094395964349380640066938281620886863564398185348637623856970731957669606378385888935740116389578516327059020075145147839970241435305704853675751785424083523451490884433752939409678140265988325791549891122801535269085199523243869419714649304801757479616991419943106677624135950708371936678721328714287210377433107569789503368227774517431751335771461750632147656641138328029909401819422289017911259047083284882434599676861018153105827526861714578697018107583365736489215933665455513039968174812473998388636676927719046721159183756854555125150631519066141779652038113418097479748352998526594951994251269139828362750935309988884623211761494855394766146633197359089433872062329513165963484819747457098791386826623416956481431030573036058211439590856872555298039837315044767043630807652981422571120309160722598887061082922794670114860908933753767719602618403151806723029510611614013454282812655523671540396190478370065073465377727308827279486584977192621561700261828515115982975806979876789871660861733792143374937815074397949409795442105486530308587346883953123866971432818082148952112401028191705885667043374120863842963707167135491301250305751694449933670575158715947181684831154195668174489391509358093953563482538197825586745418461332361071173048758537811654798556960514772672004145208178213715412804139538886360758533237784309765214034287021628036538550207456329995843987829043399964050321961168715255042805569043223243787705247436860952214654481702893045636040030896487914559795155467523107270782771601005899283699899494369832853213505689094977280735083167894675642869890576117293210783376404449699828925990590866893584436417719506189703691867955175414694931771443204252259892331824)) a11 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step11 {f : Nat → Bool} (h : Good f s11) : Good f s12 := splice h ok11
def a12 : List Nat := [93547479394389130500484197583326575208063406614776,1393966071762264641311226637231107669403918,68333409204993591865947891653189388019452130240805,1140485371247625733327720387861825974516278557264750925,45941474977064469222813284316560764151335497337145726371501372304928713067,138857820750152151668982881653980938026911038056813,625367266207680546708217277952458157584147869855263380731957487995,2816371211261557320111350111254902479907577093171550856936837363987458826571000207,149553322590653145495484061640981784984,2738454672705366425,3387244546008696476932430703002,6277865079528772252573092461979519184978031436729419999725,15543241081837202167390866986685246014413552956446756038703807273032335270813461621238,1897368296233227648998583013717601037515286771590434841041802158927623590115256831]
def s13 := carry s12 a12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok12 : fits (run 512 s12 10240 (Replay.Compact.unpack 512 10240 149031528660398697337781287688113889934835507820407692976446287924203314122547149128163312052731444315865836533697373456056835620881194791893034701519993330577895585279763722004377093511151305734232703444568864613528582654296596787725021726783110513307911644922508037721653073606996201178097250006190626469694818389772536318568069477376014557295673892413997729509590450890518043240729555616916309690602378931151242365314953310830084510489066352908312047800414001004698168658553978007204486274779768271109480593799540645765711926472491275403882457741486309608798361049050514443063747624720175823350740585218497972872148292118997979530819012276023022141948863377484773228776774758078772743621565257794545399633269965475172181087191863752425807341799736542129427948253082979202337776496567041116739984686582563775585639446279415097922241394731514166916130001353024955686653736475757114685200956916679813366467256972401136905955548483160133850261931346138884955499890006652204621139696858875299511298365852055304644059678836195974962808511697510260316592638915720040392151405963485093332623943197484344978964810360637533088076015807045040039227533463479527692108207281365986478990779566650812345284587462894178533961072483275016690884385714739385998568408190356093187567725496409763716533401396140632463487637609093008633714441488076343774402515311932600306533089976931361342322821498242979120526128076018128270934655434095524352226324618366474658267831821324399132484565484664623158565258723256940465541168314966145619010398253604885342899103813899364870754985925371346187627983450589878598038173223527828733075886556136486290060763321480235818686681529784070629075928385619686084841341278714285982519470393441540293532594449896545453160813000194380081439658886684113760292252184739815414161330434259792936677835566444277768872365918091106985687552356587655454412469775461692020466905263869396173493637023057360704861905927813346121885947296337220997120646212228645264360832896221090765650054899978066274355744070978348395008087318669862123684855419787317996915677233158102069397083973342857215203233273439421958336045050643811299196635011622020431885316226824841622507491176135549261231234792479119655828585259268386468353875036231126597065401414258029969590412524837914893085541141545899320865156336380954789640015773715813749224710321049805516756738273875140835739922446668417099920375634676252147160004682676056105096575687887910381415461196334755671734786092064217401839403101815435212988538083913879300423215147431386101258198428138433986649092964388165109556850788873937548038055079903769982458964466895794579118166288624748225561407561627977011269672420752254401900082286164288187371289402418122303539415248583475617448974521860079228413)) a12 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step12 {f : Nat → Bool} (h : Good f s12) : Good f s13 := splice h ok12
def a13 : List Nat := [3169321156518168462776132446990,11419370043260391906792537529227940157213289372,3711386148812598173,25962752021863400093072133259504543,28883300214535773545686455465159584,1137490388571315917745805659114979001291262270352567203,3367337157157936372267916503972,212694735564308584833526041604590119849,25962752079892577412450061363227563,309521760077484973330574254,1393966069733934558920468126839681247783855,46382768811424355523375555630470929047952501057785636091108705717841472451,11374605215997980614146029150396833648290737113,294999742732520198994537437,696981374021653712680776631060793294466014,261152329495327092909452255,401548312415724454345087260062239223844749944267595992130574658544,295012141214655439283825649,2416739460829880724130621467635,151276303490642488070184186455290154629983269465086,295012731618552189046369279]
def s14 := carry s13 a13
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok13 : fits (run 512 s13 10752 (Replay.Compact.unpack 512 10752 5669171549704602980444865430743046457449016521830835492702914669197169197350942270327507709695134854284610366292819761219285420766621658777119330174356747103688985634968740774574100834987017191846595753390397185821597490269260407402099589473829807980814873130227498005254991978261897723087568624678996740166638466279251578702672839713861250200558907300734726106695755287190782407830601864501665992605418796096059392723112899464144232006546511134125914506226726878901388158697680069723029903861094465700260463015378655146623562375273600859636302684992090034669455949859652357370721190622918867309718703089420495245908264915065468787972397019865593423004725621163761849414943048629698290047693227020922082401595084795578193856843437796888826580122434301651194789209940194171904760690701392122565931726787194506858306242813783857215466967841843922405900077776311581837486156946969936644078133941895982917420808280544493081935602266480795449535908458250401705034531096549393100283143873286882652381798219607093796317737218023313695287505015846314450529496767400317910936652021059902127259904471851855041238554841609809628591854803853041091367216754548832002286255539840541899107405527497336778177738668690473864379038386328361535554578355102672634752686458261326806169570708829509227827950122622411472896029260488941759535199782542625672664164153260923310296158567680347843256803914669124617313248309481393936605105926964014228174840402289797310385945408029947776274678625083969503228039383842814942989413385348625690785794480270804228384182427049237592703366261588414944737434954941499883914849093796896708478649661884740752521757201466412341405607098224706427327416917592926899765706888585121809431817723159033227006344932076351464761608627609548124990713449111373971183766687343436667949568625681204561343960152264519683035209967923936160363481500846378789299948215772871937833175135935635914198001623276765722357846701988207596419206550213649002641860418526053803819145528462860028434129192942379397039914200100859015113996167007163035045421500478901724532568393776150422264532850283765608917633046024821453439767231811272599866367314139575839973032797837614310851046397908189481558863455662800027768384195014245931781733932403821704470990561705094138556814310324914089029686577849267751087654631019670256956758527876984584989470236904757526947970809536015304122607101298835662277679656581417706917465826705730126323269687887207528865070585682854584025328197049427234564785940494886093659125416066916988754019952333794041016462929581394782014930284072241613545539714907571711119495624367048301372799422792025083484079165420707295702238090801206441329573851446264799162687748369617989782725162656781765955886609879669824082290379705653738922028991206019949966550189)) a13 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step13 {f : Nat → Bool} (h : Good f s13) : Good f s14 := splice h ok13
def a14 : List Nat := [2416677796463207175065404615684,252568654493521373645191966818897374221,26713858069393739000848,272041074794409155326159890,41967579004537288991093751526395426985440304273482931533748756523844906014,1239249994932720803746507193856525703910140692605349053,36223330777560633046688412937355667904873209197072893304135539439310646497,2179001774795802811204803112196,2254113484646190218856530814700524784463112,93181345797837263298053134724163029131841107045813,2047282292328552606456527005912323101601215,152006206793912006289231765706030704313099192905160,25256415087059607442835171192719749595614361613236541908429119528180441448230216805844,130939343416618824950044408346765569493,308309292032646025866489303,76338286966236917055529304160187033222569109427453763759812077,33797804233626825141742,138857820750152151669062098935572475941899815529979,33797696129612708195839]
def s15 := carry s14 a14
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok14 : fits (run 512 s14 11264 (Replay.Compact.unpack 512 11264 573362681670683965768547399491374967623890227234619780001715167780597843980676200403807996348141844110061056803351749147173853544173512877273794872444929314959335144157561208278958661801456018424756488312982995279913127998373661699784765206182928367861416096782851658409029789946485520115477755067940838529875064810105537285938364966864660832716536952438836632184685784473311544688579939370757786765290610194546595720556483507690076891953051819005137073868528094864179894912636213928552845184931803963551315986945626165717960482113049939601844104488482495127503651006947473737451200790794914724766331335861097282990753764627925351043695581370484977553395661555730113929708185807755814510177572731177998099372841387027353238809088249466233459820071502278627587222411703323261463352619339601496196159689668583790489582439532121167664893316537987143050933624501556425940572143328516907390767201877772080919908077880275753526976770802714020116990415033204011856320146565483035367678689707070742342824151749090109386222698729687180838690156954225122003443348968238726175107062421309550085440576704314001282987822964348307383943615834753227980635491061383619125386011306595453745959780432589811350046109802164574785431367185310150694429233774617701565930716568279304762619973411770904646136285432287789340874037366739423039807930559222495002745508870146776868754322925488396538838618252000870333745721671588086811645715418083381149015931877513275862945636605769230674321331917443148876292107594956424322009773078621666024919966039676461883260666344180958292775870004757189785544020312286931783820413256837755941297067793128017435627034887013995256350078656949763792172375577160927189785469153415820210073234696879442298595386454570405420062414002852199504488472158658126258775833136106273505348870710142907762993785609175393736981240105695805010016175733151946348978689044670559813072451444268734330122835272292656504410695308426212052277137979766861302054374577891444446931922311019105857865481475885272220306614498427661566255871377879928384183295679338573702253972519778663250783366505590043110786708462865058695980908938829362129623312662613249396847767731364928005364846590158245583168864388925387743405749975631369798111126747886929139258012735547237444539156280409373184161297233493478580204391020372698316254776041345833453179272760819260240341012629869274428282211732826546893266510408758381628023421216290491568509936644887261118835890028886223095835434598845283080506353133281161989644788244072288937097691064484608554446248519630025095324268643523418063333925033416317544875461091909775157256363755176538072764637992659633017664452457901688231574372807640802919722860007630924538522644390121087888486115428605495395363294623865724652692744983309478850314497942884916)) a14 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step14 {f : Nat → Bool} (h : Good f s14) : Good f s15 := splice h ok14
def a15 : List Nat := [252571899154132694743625041960933305863,3621195402294603272,33797804233620110847497,18465714005756971936987113829941025480227597836,763341584775882864262669440144232751600719178305285804,327668424519342,2684411477176921776,14273865442630990773737380889439085324204420797,261151591571659518334742206,1399395301482718058700059298279831978127040,1388501612712858210188762878302154439962355,265991279761195515935076084,265991279527001735822716661,16949764251165813772858667514796628730787540730,3437763482783196968585379466810032057418971447768529752387568927944468,169495880515330683609313323183099522842,763341584775882860937976857913650935707285747501543288,83165297066703740642848911652634350427441067891455392250769286,1388501612712858210188762878302154439962506,29856974738309073029393002677153677,10201053656837716535873266604999194027325264975889793462195,2416724943979461872136325050292,1047163323347227417698792345506458150329533473921025959880374809793915441534110510832597249999,957891929689817335063998124802896505042898568113467366,9220256515433651027961137847148807299016784034726656487410,22828731138156863351465056606386465158122788438359807706409890849573610358976882585599]
def s16 := carry s15 a15
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok15 : fits (run 512 s15 11776 (Replay.Compact.unpack 512 11776 75259833371181702449430081267421115852909217448154003524583017043333767261919186369803504791235790136818805863661314109121821437337468410937991802056953843581059899258441335987097118720068848896654010680920684771849719922649210858806009446003842053453654437912070394886602378149636809121960973395670091093548943779070428996099728213183244879279640056438205338682089495335046236140271773655457420336295779634645257115851367622228982706729550468718767179240251840945779249005040608516675419031857020163601942592743706225129037234488632273862544626233273674817575295508492792652917179960458400380355956963956533470333903048782898832220347865256090253991752348584856137159029242630984510666819213104262561093984182598507111990699783646398468850934990082130347237439793130134062597589790008210432734266490760333274081328994923776395169733971401143389300118499800797640257030529653824089112729344801329821952713104430785017660690165481376331889142694839014523480400113364162158062275554657867261503653681554569486389324515872624796539274567488385387697998277507810271216934063592205020339891569455000708360384706990850675598803819321302499508491767612923604932463881007033071670055946957242201361236272361226974191630975650001562686351726462075371962548755347316703348468716427619281126469221971770399416059050250776565883923726505773074537668681249144926154698788393086326694427791683828587884884076862937638208317304351544132139912694730853155557458781273533223300767142834117880500533990038964582242313818650559768729327374901597999749557434691877309266460248804916281994845280579137930924045098821181433547624861506474714136224986689712922039125944398421622252389611688833338833778401692389824662314541194045155293979545093002753381463013201346392238536619001343733621502877081895535711421317218420975808849380478794115951775759270393297435712902415221689382148007381447242705063756894061871327923599562116933897954279938670912422939061245139224201572274640263285558741123858382210633687272741222423670882127142836896870648874704559792944329733238370456906636618168738410477297032577488944775503867224447598150093246593898618804583758134886180149335205478195256492504282496570166764509409198636104839561419794887363335149604365718829474982813454911446400168337732948949267722424136509364938224583753238444539850497627909007153682022772756696450234604605737777576083484715632156745173278719457506666926834937903532120892094260892033364557376982105613622590907680452399996235733643190282540384845552602052822246894411630814892659588065210395036995404441003388152378586906991185989062121121607447165362179522830587785338845886760351835873966454649628318194172552590069786668032877048967912622634551300127056847117367220552093164695576129719507305118479761461356033750144950164134397)) a15 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step15 {f : Nat → Bool} (h : Good f s15) : Good f s16 := splice h ok15
def a16 : List Nat := [280501931785687406357164085,295010369138117904313528413,152214131589349191340581872536205799520,538787542872162,89522684957933788883632693373209438943553709944939,276871759855834540557349148,11374676000712556554938126796896782506828935554,230705837660913781995701913365288824661454376546934465593960400006661783335327,11374675996059528165223225538397129409753690583,9318336232972651068844007160698746324367480808822454235618,2525685437252084528058115994090,20690543876752105810274801710051820,598677844278977587589018982387748696560174669733474804,5581128613583362253197772694568464780094422409173395000739483537814015]
def s17 := carry s16 a16
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok16 : fits (run 512 s16 12288 (Replay.Compact.unpack 512 12288 57126692375121152920256649355170632696487896807827408020289663651510511139784872862798975721877575504287207010759514001410433565387751360100112821546932312743616190955589333310072987080094038999454957206290682587047937336441592190770771437060317860961755233735489083093643825506913905169896954231545438651996429996146701964307616523621876827040076281736118383490684142093949372365252321263858161936516811557649777100171069098154890263285189960917565640999387570048250662484052277303717380851217610352496982862401045020637265791665459977879053401946406757911754792320027748952587236009776804851248424339323465158055245362047199316021318267486152185837181164998480448752452405111244498665248406674304295521680373467731820274016692167019396750363878285562149999648520673249595714610077841492182564256207116185298862714671855378856830860606241352821404091381916524085642871923433912965221659475115132987342726754466092468907535405423601346544212440477867009798834394997146802293239346626562210415266832684967373799674982863461702188466655104313978096476854112650548951695893649319206733275494463809408432703204209305387163055914157360363102457388215377693683689061808280956231871103188910539949972422276521291113701242293462070164912510438394235242967810118791029943283417138982423371567278046675867072628506435077061329631966388608018979352766989594480659379461445518782349590541913873642045995023248573140040236819263259757259090628860255774158556881592346197213691907138495714486956499744454858558674406304941645933022366448114270788550346341487994698739075426129824211016142628090234783160459944869321808615499319915519330369393490378100171005947515685238820747323098481796115675232633993951601966886815397879934661570473665296275804603947486330393217986669293392020325101580618377002499344945317484097933439108123835938870798152723675739013591447399214142990562145310006143554813857810393672881774313437333199252870915252686561338215031365524145774615339211459200546825371438818125852476685643453985619950588027981403541384853877740996790314205651153133820138048875000889446753119544109657352984809888300699896277201661842824040453656838712468409114739067309170459899871960429507092294602943174405545831448792538254967864941338635196872684079971504514200724262979054087329771815108804713747697650691510290007841760967650609443214570555864708117763647291568748382218777163378389092685697598456700771225087052543944739524253253808993502609261323598956999341130042171825870721613158888634724077465170061778874528498070460402289860280638672424521177343486207232421673131446092229403046349821245092381961472964758760671690357767062017502519606770859450231131540885651452210258979958588221138060024106726260585906144414868707711614191980)) a16 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step16 {f : Nat → Bool} (h : Good f s16) : Good f s17 := splice h ok16
def a17 : List Nat := [36602664210315654476379,6253294259926270754239516763670371770197055550134730011364,6253294259926270727000975781619853141978742617190852375503,3387150242710658358597712032723,299847991454552811915326420,265987294813891301225673685,113202508236836612152020516177275297266568885160359386808279069138674592950645973696943982004374516722,23071520283712567083117661526860294621846872675224755727835682233718200648890787509247]
def s18 := carry s17 a17
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok17 : fits (run 512 s17 12800 (Replay.Compact.unpack 512 12800 302755431483231698793866741183978652621336983818466193353143638995847018610731308828291788212722056476268719128828041962975857645879422686997630381156808773203142025388204228061017788156777011376373643375498094565839328407057692234887272836326537045953168128822156517017102135538216151065009693434860878718408847807102624827399114909330364981153517444147426630275645418138537608760586588028558735706705558449915372591358159264674821284739069184575273212112509571329115801121227531776935015372117168554474232557938228490369618806862915705174633518598076551742226686455595504320061772419775060533905325707118613736880794656704957824786793729981625991417279199898278569457261604147055747298412731733880732684042457293788626418973617520828484725216662350407334670447901353932823177476276563600717143281500459018406662503808403671492072559083343883822483685231731613052351092578825798254163089134700452063014696426228035661363306157861125423566274040031753838250006224359546816852514716085527769894858780599113520118314483095013096677628507868991470758354800594694909121386533368523884527083333167812072935229620903117002064464268762452323414390109119891011180912853581851184191892377564928975391029100944687926592563905394745257533505207384362910800326884764762109580732466020135523884553742691327358822115881876350040599926033450542066715700996149176537389775014322311107626323890786682393638218713701802506368970922992495329552882409167195492645940789687203470609311543868500721088174490797710360796134062956632804826111027430262784206227727975244362860753942894985878335352283642673204810013891071390198708077973758628920867043423686829111142456903681072370894095646001292870783506433693504681296048948138215662086242254772173074965676272868702295527086196694745148120564704547460402527083745623039437499560091860338969582302309093322149828067353970178017946232423101828696894249845329830774536118441416677805960000204290692140522148198247121849898847853690337125658136707387373601778894876569252994259505984022283061675347589240069259210248943104389713532876472296729895176412391600870822498271542291747127559182501416156110290054624310559567501614303306924315043846626915515127235668855194606031308456698546505902730322990798445279828795805040785831499090386657754203366928377389145733610683752229200621807712497978884770061399848864200115977644181211511942238290623848946059154435972407583120585090359295377684264881734577120323077039465528115614994493461022510490052651626549749962091362490912148054539007619237666967126270587585570775242769199557087409755840876338423028181266607913860344584664336794727561400509283050123659464461862386566325980873924385004673962053337117095537263118006060687298084765329)) a17 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step17 {f : Nat → Bool} (h : Good f s17) : Good f s18 := splice h ok17
def a18 : List Nat := [2069037098021378679838680594260784024794349,15254164748946138554231537517639002,1388510253425235371720134450760760573474222,6179770400233652087191783473585975665815883267409688049123,1245234846323363366351473552783493716451662281299211751,27610207471072102974224927456058514003822979807773156026057045462921000434,49017226087101281479005900541749905200941863972711385133757951]
def s19 := carry s18 a18
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok18 : fits (run 512 s18 13312 (Replay.Compact.unpack 512 13312 98194352026289108905193540473104018147294312660462867659298634816792803648227742193845867339691316779401013452877648239525095732469543424186988930659928509016679303565231218628700420229152904207725177521360833385981481983966404553558688742025897467750308078974989432438670130836286763680605444754395217458260374894370801315939564220863601308079490264330178565365163248864212054607847697534095643429288052020366663921135977930645126728048845137604808445518429865439050442949804606840135838040967973582381859141604421323086441349721618976105599756886011206359454565161130445061794528301733941812526898847102556245385266604313927848989623203600546738358762377481283432034373930496281880290939232825968179303254802245911030759650549857604199364112292484166664861834170233356466029433501066841962574087347944164475775256985860766979312301919685051333398666756769849461322199560763255248142077361093373043839017852545386974683899198142331773427438692621401697576496607872535062809298608678920899535267429298240638959530772367796385308266738838035109240474281061428574627646928725882219306168022293390985996955977061346939351939680518575864883484167583733869799866585663755337414171692614036077745192019589240092799722243453214975987685463015611852109957417541815438076352492989075133468226720267438730413404070292158303530113605126929035670551801133056820935194203357232643240085624326527695125469457664296246518957884840249429607238889867525685926946562416281378629945120389210816355082012067902266807415775949165227483519862431766247521938519475460903445439453055959329089080522056608364787346627032938569462384114650520667580949720473471377591597190338523906695463346576340584500485930788539484496459798763626866362135011645535397500018816040885837993940904151496800488623343475124513240482878605660037454058054074341215414113124928779311665882951498673127116821801447258155243302913711654567524210277822716373587617349393222246852143495131435322628037296378716638629164124815881567136054101768245830674558976844476103635882565135255833121384774309607417006871801895208262979113113723157959343822463156377260518521784013280998288915550733329190514227399374262691754333605929216947129180280171438305692340134403209267941397950494215222839773519751737611579131779832384715026114069056948500723654345464037837755500454610751476877253388732174305385174724643947686175125520602795368644326478871774507724856111616490774963736464466403553162905857941975101856525818083722931260506286119729366126086081812838160193890168117200855257853130613909044112005718629854482197682059693050503171524687001079829632559918824080268318925024354842622470262777175468316439447663262138104775416546992874577768220860568055510008337872)) a18 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step18 {f : Nat → Bool} (h : Good f s18) : Good f s19 := splice h ok18
def a19 : List Nat := [34831632655246777530029,1388501613037614577693927167535923725514603,152007544887625247228621687371663612952101515343782,18466002567198693132480786587871155486525667243,187012965468945161484954895558194671821833726804872353885018647801781044553445683704805375]
def s20 := carry s19 a19
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok19 : fits (run 512 s19 13824 (Replay.Compact.unpack 512 13824 227407274717939199717323188448341555659822410878999924579413470380514260950317186067450367984389784024541825318267245576954376087395243546164140214339951864153029046821867489553940957789272086784885660625072944937312500536103660783161608956741864139302470372754845779363957703310564560220781801522334928691837181835324174627443625993458375094693871142988257962042186390144169655608955340609274916431470711552269846959656631812269969605771691758841777109489243751006919182206169946578397805876866362050414555782511695034187571012607034274981711939474504522433374503547219686290795620146325655156541030459449854266941114899226508190777829376853435768865402409086728829522674514490751211204408019882513129267340182156059715217103662095615172411617544569452082981496454532322398682646641981924848411160785745947593796761943857246256784786385527430670621195334870167215025986253548055747899395617304600611069932920185671381449242946952899910386636747269238625998418151387137064855275824063475075534850665420055255289199962915638745409614470500849612402867851407614136848671361494983562335633891047559965689795095535862374423752967812422318422956234250629747363831974944373856263807214668395942797068621495793366129127405013547279214553335711571625696300349019971144331349704748348193048222763418850155984383235787219146685012652594085473691459920788895292531505703047349085363988504651572371180312457777911796270095820428998065180677599261396745882804935699427202961822544075031929896663656909075686368086486241112665627145719055273950206230887117310090460840310203292350666497458753942833135490803666629941798672225820177674583870151010815958405999123251348485551112383545621892097676325752097212875932756039314667568404643647918003420599251956802443538797667163658587263341873509952481601421446460078269170200299527409710664286059480302267465133346119068033070474141983195847059294693351156392010533092749033965139660779909874661967824710184404235287389885880966872621076141423551737941282374872886210308868813395186079206673124292753121171700621916865922651515178619266087591013601379857233392595440046094714479920127274662013888172370724905559883598125784286765183230927362281921370260896143203090492467305884917223743923023700873596212146475657133321539766532884700767512415245127425229879229762012324020219589878073669390582307532807189184838604114682670171751327154233827784044174638349224056837002568666749225106986645354389641907901730445380513810189583180427254927697206276316390838841659197035970099517642503188930094129271603150351433657705489145661602282079683638837411701989518770976097142045176587437270886443612848191420929498595061287295987716311768981253453921371365140010720279310671413719666225817640503888519290821427796)) a19 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step19 {f : Nat → Bool} (h : Good f s19) : Good f s20 := splice h ok19
def a20 : List Nat := [272040188702045547884984345,169494825770612574485734799158653663259,3723878398533872701730648799261,25477232093217512236695173716686882,763342680589884092782773549539798226539289617732122671,35569466310229545760816,464029343234097,3801475731665139762,3909335605877946421,3909313611885721656,3909388382434506811,3909388385120892990,481642735679551,4017487970317318209,4017421996933462084,2720464469087762503,543190959208521,3909335605876373580,3549129003306858574,30108635455094245341264,30108635386924524419155,309521022117658833593448532,538793987553365,4197618765568030808,4197618765567113307,3332927621004277852,3333035391398328414,3909388382436079712,3909388378676410466,261158675986180504375539811,309521317409705596817258596,538793986898022,4269685152475920489,538792913156203,4269863279803906157,4269929250501572719,4269685155698980978,4197601170159843445,19797929617176841428231210399316088,4197618762345887867,253900693057180352771143804,3404994012745971839,551988125055105,309521021829217316309448836,309521021829358071515527301,393660598139014,2792522055609628808,3404848875600492683,3404994012746758285,26861179837974454253712,26861179837989486639252,26861179837989486835863,340889142704280,393665700837529,2792563859868563610,464034445015195,3296967015183104157,2720464469087959199,2720363298985621666,297428516934245598341314723,3188794843964258469,1822441184408178196353467168936,3404994014356584619,4629973125887441070,3404994014357371057,4629964329794418868,4629973128034924726,2900529283439933625,2900529283439540412,2900529283439999167,4630107279459367104,2900458905568950467,2900458905568557253,1584749446703605406305039694025,2900458905031948492,3332927624225503438,3332804475701967055,3404862067592542417,3188689285478365395,3404862069740026070,3333066162691520728,2416674169685748197033971169499,3333066177724299485,3333066162690603231,3332927624226420962,26612115992504192394536138495113444,3441027209422125285,4629977526081435880,3404862071350638827,3404862071351425262,2900529274313128177,2900384138241259764,2900458905568819446,2900529274312997113,2900659049165961466,4017487970315483389,2792522048093436160,3441091004450420993,4017551756753844482,2720464454055377157,3296967015181269255,2792359320372525322,1862040760768021310176846821646,3441027207811512591,3440890868369668370,4629977527156750613,4629977527157012759,4629977526083008794,4629977527155177757,4629977527156226336,4629977523933952290,4629977523935000868,4017487967631128870,543192569821479,543192570935592,551988661926186,543220756855083,3441027209423042862,222465965343991384744147247,261155133526670053709986096,295005647204031185825708337,295005647204097173703244082,27747218096864454392115,295005056800169633320155444,37783111678449780799797,309521317409705588227324214,229723652944902799149250871,20771604159083880686265386021042490,309517479982482315373721915,309521907705524752689805628,309521907705524744099871037,309517775202462693835422014,309517775202445088764475711,309517775130387494726547776,37783219778036588034369,309521317301597208548686146,309521907741557939702282563,309521907741557948292217156,309513052187373504032684357,309513052259448690256656710,309513052259448694551624007,309513052259431098070612296,309512757039468324679858505,3404994008987875660,3404994011135359310,3405128185109559631,3404835679313475922,3404848875601017172,3405075402644666709,27893656907024627022167,265987294922175630145370456,265991427100947726281357657,212794558642941571084335450,265991427100947728428841307,251482546378114711788468572,268409573888082164520532317,268409573888073368427510110,17525487604537522976166258582239584,27303343170230489758050,34831632582670418065763,30108635455098540702053,267204780931709796950391144,267204780931648221076175211,552017923553644,552013628586349,552013628651886,552013626423663,4630252431102327152,552017923619185,552017921390962,4522104459341281651,4522139643713370484,285334240503034159461448053,4269929250501966198,4269929247278512504,4269929250499737978,4269929247280347516,516831403194749,4305958048057801087,4233759698275678592,4269929244057287042,295012584026615990945003907,4269658764196854150,4630221644776749447,4269863279804299657,4269685155697146251,4269863276582680973,4269863279802071439,4269863276580845969,4269911669321382290,4269788524017236371,286545526587043738820196759,4269924866682534296,286549955228785302863788443,4269788517574785436,4269775323435252125,286549955228785302861953440,286549955228758911361661347,4305962459794520484,2540322667446679973,3188794843963341223,2179001769039697793960267757994,2468265085219912108,3765255598414248367,3765220414042159537,1584734938414475596268090964404,2900529273775864246,3765255604856699321,2139341748600321390945778547133,3693261764239571391,2900384138240997826,2900458905031686597,24794892168196845517256,24794892297952102758858,24794892297939217594828,24794892297952102496718,24795396701117885102544,24795396701105000200658,223678138114762767283829205,223678138114762767284746712,281713661005989281802795483,280502669871779273676962268,309520136601859309996358109,251482546378114710714726878,20284846138062690803795623184710111,280502669871783671723473376,2540322671742040545,3693261792425687522,3693261768534931940,20810305314711457544680,3981522957050460649,3981536151189993962,2540126954376935917,30107626648766975097327,2900659046481541616,223678138114762764062603763,26861179736819384498678,27303361114260523235834,280502669691635288582142459,280501489100014571170839036,297427631382417280946878973,297428516826132819005356542,481642737187327]
def s21 := carry s20 a20
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok20 : fits (run 512 s20 14336 (Replay.Compact.unpack 512 14336 358413415965229316214239181948593835160151900214163785836973548355966620631287245198176394065896634414205479466901176463036745856309837218767131055652641366445595741747303101022405702275955656493800368656568855725440952908943128563320014947421249553721674905595333834711531370760500514702355395069834405550727948810816337789157739074065891446647329400100805449937125089047354655245110729391475099772117830613539216826685571162130131353094027928190613801425874656283225312575956665709331869238490403368169809403602520561876550325342769977328680730054849225403375873454207826932075091043031427574455702323314408386979042444379986279060303173092271272044568673968997335232999802607776718962931610028950767019087141299730664885753291207776564492624894118964003841527720341656339604958246732941847641399242833019302301363601538920908144427178459314533342460592259644867927748596461000385701526486384308768832611458658031500385058625830162237828174886378917180318625226814856060272331842609149056301829226812897649218637536894912180674850341906283418694456944715551263605737599310574381015162662620646817498379863026915341219457988747471163780073829904258516629977272604781129943110556029749144800289928025305304910439158934855638479177977092154938886817061325866636380299414999859181122692208875982480498756421912719717882193753690011160188275944679578717483827886068749676623586646202407943259103337751166197420817242681471963184796736241176916104787022463180780591950126771483623518376736588981291965380229474796334554329030806227832681693080059373749595913586166367665522864710567035460372437404023969996472789669283281542826656079281751732703076419437135499186785432465982891929628556921771127728821566731580572856360966874848409217046225366375235718071070284516620515034183128171211545341836845196459234573552988464696326300029084131520553293875670574659721264080278227513268469710512723649026742269761650384806723872435098368001196623738259883717525057756395483956954435309029862763297136611162891392046004369473611884610213788430840467914234205679382421092836622885245098925908529105089724639317548223307642897340436684688545101551606233300655520212553021506726467804248653133722912091842491035960440353426878735422868711405235968881594543902842374948306812970482354414565637535168034640432979360032136206662610052565048753787170399822753949880487418490875216353822824128300870547473681813652739503936874821180331328881709909060272506965320852861676415489015556403000832424468556811263795540257440526365803950394013926413904321099868716533903651907023134696627294563853740486989226107136063445014270329197816695586619680684495078620572836285440444318141647865189067652984997220339794046970591009433237096901889164343181016118143491009822189840681904611287404532119415491725017659302451628446601752865911218615731110126810046600469877256746821147877584979769974642470710794941133594225295064463812743435837791351721376163743558045583925502912826038299347794243466362081908193237499839460493092251661713315324673234272274638233573505946515486380964315508881534774937641193535329185507577993019358795534276271616400835882211062652181076961113865737931560046722184624716119640835255000550753592040859960124602058889070911519836112622163125221913541626860431188522638698892032389619746217000722587158199154215584535246096237376517026291221386074417859446155740306762832099258821390398054959663561146060916673838213930276711769168694442731734218284576610704276854891499935326037356209563152486933075152956922741799463819661455800150323728269367737803443641491413248749620877522994884100548556273790878322149049393738092520039666770432351487470447787729275699110892451229126287673224362311182666747025000380374903328136857)) a20 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step20 {f : Nat → Bool} (h : Good f s20) : Good f s21 := splice h ok20
def a21 : List Nat := [3981663689977641473,3981663682459220483,3981663689975413253,3945494130235161095,3945494157615577609,3945494137751353867,4017692487531313677,4017692479480085007,4017692487533476369,4017692487533148691,268409573888082166668016148,302259497161586142177212949,285334240503047360043432470,227304030166014491901704727,281713661005971689616751130,281713661005989285024021021,4143749286165002783,4143764709392562720,4215875087505734177,34386910944130993797669,214005550966207418919860776,214005550966101865803594283,33945342142012089973293,3134881389465745967,230931693140413786476231218,230931693140550125918075445,230931693140550127528688184,3711348761387055673,4215751927169661498,3711403721937435196,269622632606972250363509311,269622632606972247679154754,309520136673969689182353987,309520136673916904034286148,302267762383909433500449349,3134819809297480263,3711348761386596936,2576369085911153225,4017551754606361162,3441091002302937675,3729294959841917516,2416686261009979831313793169998,3188924607005866575,23761586234516103379536,233959137509047581510133877564958718546,22286062947366245022294,19797870205722967851824703669189208,262354761052225875018037853,262351219097215336421571170,3981632903649835620,4629973128036498023,3981454775249943144,538793985325673,262354761052225875019610734,262354761052221473750301299,262354760872077488655481464,538792911583866,4414040056906136187,4413934498418932348,327661982071422,340888605833855,3981659301863242368,4630186457182517889,3981641709677197954,4630186459330001539,3981632896133642885,4017696910007614086,4017696907860130439,4017696894975228552,4630186444297616009,3909584125302160010,3909584115639270027,3909562118963477132,3909388385120434831,464035518757520,3981659314748144273,4629946733313407636,4629973121592474262,4629977519638985369,4629964329795467932,4629964325499452063,4629973125888490146,4629973128035973795,3909335602118277797,3909388385118861992,4630177648204593833,3765255604858534572,3765464512067812014,3765460114021300912,4017688098882206385,3765460118317054643,32173914188804359436982,4197726519855430328,4197862859297274554,4269924863460915899,4197862857149397693,4197862853927254719,4197726517707553473,4197726519855037123,4197832090420263620,4197832096861141701,4197832094176787142,4197814485347744455,4630212836872174280,4197862857148480202,4197862859295963852,4269924875272469197,4305953663701498574,543207871757007,543207871953616,4450033669553011409,543220755544786,4630243625345497811,543220756658900,393666774579925,3981536154948090582,310712679712929322119510747,310712679784986916157438688,269622631183768794732411620,28188912916191249414890,3909531332636326635,4630177654647831276,3909531339078777581,30506576349909879917184437866740463,3333017807532866288,3441165780369029873,3333035391397411571,3333066177723906805,3333035376365026039,3333035376365943545,4630107283754334970,4630120480041351931,4630190850398173948,4630120481115093757,265991427100934532141824766,265991426992848141084932863,285334240503047353600981760,285334240394947768404556545,2476107382894164710101504375557,2900529273776126726,2900529283439803143,3333052994590620424,2900379739120745227,2900529272702122766,2900384137167256337,2900458903957945108,194651372802360575288458009,3441156977833556762,3441139385647512347,4017564951967120156,4017564950893378333,3441104198589954846,3044734649991183135,3296967015181073185,3296966987800656675,2468265085220174628,2468130931916421927,3333066177722989353,3909456565845637930,3693384928871070508,393660597943085,402469310053166,3333057393710480175,402469307431728,402469307628337,309520136673969680592419634,287759176700890805498821427,309519841453954130643532596,508035310172981,3765460118314433335,302267467199971058545212216,37783183744840985623353,3188911412866333498,2972668238117616443,3080825021809441596,3044796222642993981,3044796200899722046,2972668251002780480,3044796222643256129,3044796222644828994,3044796213784886084,2972595670350183238,4215745300034665288,2337513710559445538330243382090,4215751927169203019,288967807336567059718388556,3333066159469378382,3333035373143800655,252695900208876776013216594,252695900208841591641127765,3044734633616620375,3188920201175382873,3044734620731456347,3188920201174727517,3188920188288908127,3188920182920199009,3765464516362779491,3765464505623526245,3765464516363565927,3765464512065977193,3765319387536964458,4197814496086473579,4305900887143365484,3765464516360944494,4269872090124401519,4017688111767108464,4305962468384455537,4017666091199183731,4017666091201018741,4017688109082426230,4017648513778924407,4017666099254082425,4017666099254410107,4017666088514829181,4017666099252247423,4017630922664786816,4522139652303305601,4450082058265377666,3188858635233540995,144901349133823219849134191889670355847,3188933395314916233,3188933395314260875,3441156982128524172,3188933382428441486,3188924613448317839,3188933382429358993,3441165778221546386,3441152570391804820,3441152553748609942,3441152570390690712,3441152553747692442,3729418120178449308,4161781306925267869,4161763684406016927,4161781306925726624,35274102256442300447649,3441134978205760419,3441134961561648037,4305931677227498406,4450082049675443111,3441126189897169832,3441134959951035306,4305949251964779436,4305958076243983277,4305958076243524526,4305826106662468527,4305896488559983536,4305896475406646194,4305949273708051379,12982267467400806311717228552010677,2436561007091750084027724610489,33945288105411482237883,297427630913880183925652413,288960574339203587943447489,261158970269240612908383172,1862017788374426322114429467591,1916636463795692325614072309806430837291976,2139411874859382312565744090058,2535586537648440792181857598413,2188929472002606168336065117135,227302258882196275537263570,34388009956585591946196,19797097653767791632988659221412822,20284826289905448847676945359846360,222468621639056402794036187,227299897410698060177751007,227304324917506126621850594,253896560878381844193491941,253896560878381844193557480,295012731402221048802196459,309521022027578026697702381,295011993460532464421452783,297429992673582371053255666,19960169120815644304629995424496630,178940503226575527728790522,215210638998255837792582654,305885389230775277746928639]
def s22 := carry s21 a21
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok21 : fits (run 512 s21 14848 (Replay.Compact.unpack 512 14848 1341888965233834477716871337844938020219616936407238127760724608075035095171048125453876265987719925275856825589737036484240986148857560477952526834315584649641183575913171434917410135524651854752227208779294768253623460824272858447266994570333184312889080806442448962980624638147551386021517517799900676385058826451934476964921243160609968639658129587385708765009949797954260969838844531796359151319686877757462690934012964155490338067292131166304940515231056970446457258769257865274915375174304617337387977207140758119097611357226514691320373750022654580481272436296899391170231243466073359926998356969785253386196487948185995456222195997092963349522104646447640614642118429717529221425176341915043167860996446153487975893404130820671859218920402734392713009330142168924444966444515600746688479487197738684110183858911314891412034490280124676528092698778554063220905047570856934915238936424735716697636363577735524017217817655602108486857550726679960076492500954355556883444324082494229321142815095162278227486509684986227811708930945286650586764042317313376372454454137855610485294577544527590990378721006893478326673033607918860360122513549150486453753404370941955317702511547864376372129124496206341405969974469294708812891404403915264920051727453156318109270168797559105825650774750994301886154546112167452172332147262003160478414857029601787831716700057818086948324886799269482536503249662893075525614592793210642547050566473037205953562251214126444764602320786206633194111443329137622815937085032752652609833190615814297657800330022296386064913381410973462044959819643478363252658196725281351772474569493032597399499775780163748095135521559851718642796174815665905695828870239126648165939658620529173094551561741827351897304728277674030099760204043664347494260267830902915455086315824725072471643044358558461837805145888332030206578895538607920053199531775461280715481605127919868748909308661498710312683548298091347806572480296716606516193389621422625209064932707887405282224138485048259506277046225059537438166915014369920815660693215386417977048469517491212881808985421925619839293398267879054708437480272004274203374584742330674809297868918518823697978505379312340999083979422807040000327864435032075838262570164476860982526217231922605089434734408348048393857210585485314828759372688396974060026375740526875096239899842182651909701690010570289236390104539548855100514332802077503598563105873004032746355775760081544949378433276258242675448860462393361760696846172515155647125606102454128085453590804631685537159394340432641102102314956489512080392605805791843483629767486096762447055514172788569176162565832033053119737047137883075662426043895179354395855050628231779896029252218834993877380493301386594356216217199932053469377211807996092590817449077662966348650457688081748600925526078463315819354918294224431780872709197340788183610206431469933097640169839704099918010720825403797316165905954256986702674994353101821457068788767575043323117229187599319251348098713381433789775332465172480799100771790737857374487683284714431377867746423094124596203579606153882781724687972300700537271049685292926640818796249303995868069959321994904684489856401220104376943174225588252163932194379101254205098082643781181576953888283444459430078528839724473639592389664589318760103182568954517724220584070086887210639431034243860397555799823725949097535669212282208562550219798990471834902847432786307480960027381465030992183536899560787003143438491474687201124750640267341057031307636085535664854001867473405802587721393271880670585009101244077974134308388424709786900764497645773484716160083203256436499306298330329777332530121254557556237401968930743664429463342051870389882533408584500893154669570913898842902132299307156581261327381695655542541040444552503881014941956483333446358371930368795219976592287111341224737586236198885180345679683770219454525653787866176510)) a21 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step21 {f : Nat → Bool} (h : Good f s21) : Good f s22 := splice h ok21
def a22 : List Nat := [222468621639056406016048129,2139341748600753815682359770117,261155132806010540784630793,261148049256180663871880205,143569605772624238988365413941470870545,280502668286327467560156181,166828499292906827820227497280958905367,261150115507762287208283160,143567333845580147722294597092966448159,2139339328387931393361793924132,24352170440183073258534,212689055726960237283932125160844868648,17931472532025100451799034669972526,2060181287704068120257170521136,155969288980203687767850035,1328608592659095868902732495505557891365942,295012731600467404611927096,2416724939404651450613618490426,227305210361248067991780413,14929438187508089520926071361911872,2179035627817570763241108290627,2535596211121753634608466639942,17525249891035613172584188924312649,267204928253599367701544012,287757109908769475543448655,20771623968550035493797628031810641,2535598631334360073257549315155,2535603468218824695829374123092,20771663611648611601989458031819862,20771623995127216659456479262948444,170161468177813165923924059079623654496,288967954964510066754927713,1393954106114065040293544507804626042174565,2367204931050850553443844570214,35273904049691459271783,295005056259511152869817448,20771544684763355480449786313718896,32910720952708175346801,709458575161567023363306744365442250773185367295016054,2139382852079269301783479729274,2476109802223452991498623007869,309517774391616823043767424,2079954477524385385892320918659,1531340428250102916,2535603468218752640433017273477,6277850110828690433699075037393116337434977442547296255114,34536322565486465268876,34536232504485276040334,34977260795473318558864,2178967919116730649118830902420,12489293942364421344485817736652110620999203989,4522067079435598998,34684058707055683255450,2535552680641041085551484877982,2535552680641041085551486450850,309520136169463166354865315,2139382852079341359376980786342,1214212565989171578701220236793348524653736,227316080436573298571631918611824426154,265991427100947724402310315,208701371739604289151116393565360372909,1916577303738237712725997696316850756926638,1465838286044301806773513764025,2535567196014765604528758209725,4449939106989620414,20771663582629964478425108410547392,309521021757291681923480769,2535603467923100116571523136708,295005055701117575633976524,20771604179638571621174652308569295,17850580576883501996406935320902865,309517479477901026290973910,2535523666421370264075031690458,37044827386399963757789,309521907543375366842170590,309517479982480116350467295,11419310151569971976482688010827401681598790882,4269801719767416035,35273453658931121896677,2535588959633141468272687070442,309516888839801699788668141,1393940141754993998219156871837875890732272,2416657242362676021826424552689,24351954225629182442738,2069015164136825738992925721650736446192883,2069041750319363927044235757515122771868922,15253837913429559394656975781248252,261155133094205713235590399,143566846830051873174479797353296608514,25476598186909184560250469437324548,33945288105411483811078,233958488471912458624851263858265603338,29856974723800044570442618959871243,281706577618392367849553164,19148654818123022965204587353259280,2535598631332954807236491754771,28558890615315806407566541313326356,3723878399419406515654096600341,2297877871589615669211180842262,17850550866327872476104103329414427,1393940811561922637386066330777558029450527,1197930187898232787085791381510578203966897,2060145021258005555851467177394,696981374021505145368362236227499430133173,44798792981678515943730689481132929950141183049529826384690620,1771357552801529299230456716157713824775183159113722326503692013641612361865117168,766323777662349509022188151624091960906973532580756987,2052708859698534289567150376700037567495679]
def s23 := carry s22 a22
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok22 : fits (run 512 s22 15360 (Replay.Compact.unpack 512 15360 1247620290970284360950785095389890772183016665611358387942317272026446489903971061678081302037741868323265927310136985667638484980222466594304723681987854900527801441627245021520979748884410406812301112370674414933415024384307794415366515286406556862456450518808219512691861078815536062082165801469935922467524107948052387520799774013768718683213715575295761472222298479122333636250721656513617854609745864198809435897874542041707061977243700682286636296780899582744151138903314502853129178474826104771067977481448735601934205635712812393462472822945363888089531067266583789935557102042785074679914391829513590638750992137376717075909103477997566595098895451775451268083286525551091381379905714455876059378581441404882071833453343174863406412185427020738241139889749003335029323311155426556257273541440485721274345724792693695598170190780132851187251049983726813952302171971958816584228273343541034811132155316395175427081654717536263937967575998381468031130266617922343592180280974403220346660512558400314156998912727267020685858482013961021595319080797297333403399227613102195279813971913907190651160548121024849810504773674498734234822540478384351771919828204870250903388818266520313706040629775671336252136758945952787155214742133588480925516721576416086800596087603800190429575409448376941573445620012747407019575096628953862501951369845788774292308394249705904587873656786573174784836837524664992364983569093351192274926556151059875140424583970465220261049839445177158834951844556831864940516986803378230188982261009498968730312152591230524465229040403804368659937537918313956406348628040051237960156449431652758908370540303757494450239208119350852108597031772042464050850302196651824355943149149321077197643586416101096589381445051397576154184386593967239218206186102204040547001941529932765316276493402955385338715365766989869627058283112157710921128297591531797868628904636907370944868635457980066048833701000281967538494185027418600403772489934168414049304419478281991321604486410562448954487903749829330000461159036141753819719434744135875066390565423025457615139001538966911799305184780258960205430420576957197656414013788572503891213043176342878202520979739533431481927978871584103265748656946664619225786994600703658335476911424721784042273811442176087598697520632162461954810602218603600924735657500765117392898170218293486559827939441003988039066538042023274142178837413263662353728633486845135111988203815494055993297979163370559605752102976242127706556191073574852622965859807367000950556754091780673592975383497929359860972588658480816737003392230348636598968098515564151651589554031590845996325077528143959189056684935378286948419178691305628517283990275736103034017610739032956003870558050131811970907700327791167975868000524763085153264607164033299977543759604250681219861021821996619596381668058325814700938508426986867493432908700133410480038129718293212018912641489211412185459304411097179255963724153607743016755289373797249371125884927669401041066433367982022112107455090947158954347964751419141693390984911124187845426946982869859142492021492026794187287167911340768226193237723729070049917092955397415975231027393110614013)) a22 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step22 {f : Nat → Bool} (h : Good f s22) : Good f s23 := splice h ok22
def a23 : List Nat := [227305210901715202279620148,9244396272065581524603407622872969174960772653374730157651,51427412423242757802273201010029314921016317044892591982821143,27747831922914379166236754385321757,28558900489821163078004112544546628,15254115192653627510328088735530832,70709957807565781090289312001300966379862796982349816394170244,696981374021534855929304634939154931466127,1125550648848446325478075628261342863111303285175631768,22829086850543306546384875980220489820919954134310513684907318349927115614130421284769,6277724378936369783850935641295109870622830212658171789301,4745371899549077836959671156751919955710270972752768293309467340029951]
def s24 := carry s23 a23
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok23 : fits (run 512 s23 15872 (Replay.Compact.unpack 512 15872 669529749056120984834585139679363398890276864453760391144387861635864014871095049827700880666707068952603157082275773053655060246589255160336822379263768980941739129086493703804868399277947025160077441497936916048529622053665545391348212497807691864213200236764235810715947617683629574594411605906599645628105437236789626858812397905468179953768174891371660342789087468178013336288930973093968640303298737808399153380752824968027066725104595234899773814125854253587819425256247495902709019333145228476489010149379949823957170180410310015042951298687748653773682710043421744144690923574606984597789239295275776401553502631375173236591225246671769060408542995726674322042212218256691281900336083729581940065722605620921244066491599034882376568327573520957314654112899840598427266288394161901531891085307920422614135035433921870625265669903989128883091447577558216792780083475366911916901926126252271097172015473840308958215894113801337964103943782487663626858525670379895834785748103248738566209216573564074539678901012282183775199757249791996777826854587039270720665268640436462963734116482955100355221871620108900377881937951184872546650491727981802376746682401540302920153978715864719360872346621581802743262510192446358550896509165806779171811795244488429209876369380415449055812012359075327681504418647027719900269385032571528107913001091035337591778496955023560123568846946658013618312748390747838737895092568052345161539019297829221950596940341139993064120238096596880181266494262116607495797366704898176689954406718288547252180661928532487478800450306687718786613105290204580265560211019432674815280493077810954241640314869224877710652299292340560061960322030103973403104827163485832212742273536321783877623766028318290544720167828494696702779599530808907993747951141157339061057866675771014975155644875509103626031841898286306230470851287328206892049016257920646744785602306784986843228328361199274593562414202661375042428253700374482987286778292507633451904757214714126230352969204139431352358778415157379623322098815392408212002430720308393258820185831675606585179999900991321822927206640179272611464781301507698582016801800944959075449231277167007709508851781228627142006770403470640420059166011843664893897662108857191555738758566655698100571032845221978843333505169715740284736271321903587337459562295812774510446067933529328496120346993745796037491504567567923192517558646285395113328206392986079400311336240460294115824864928206650572452904187952663370527507620077297727057054032537792745445063845835522079154636282265503405444736375247768496234923979445825062606561980228336427328234271257727985901214371696699023063384377142234981223583215045255797284227437738714388735016367112900858324105389987429283566538740095200585530250992679331120084369141271117)) a23 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step23 {f : Nat → Bool} (h : Good f s23) : Good f s24 := splice h ok23
def a24 : List Nat := [69792412859413776463745675897662667770816314392672,1198452906013359217077702770793,2254113484646101083546334440602290145607790,28558900489821163078019504096723055,28558900489821163078004110933934192,227302996751809671010336888,4215789310565007555,1317270971268363430884524572983,8631781203356565153937626084782490309680453157890682306879,309517479045548845933936961,3723878398829110705291095982402,421287335915909808588854786220149999753107112686852586446720123211,1203383350537975331182300942282685817438565,696982703249530646889806961069730915402099,1317285480149086237510738002371,93909866286049974149907647263672397996089828327881,1393954103679779698685740509165739033641422,303475654573278418782077391,1393950118429958826380440399029102621770195,13418172752727385600674498219158887100668334435627562469653188222651107593705728393727]
def s25 := carry s24 a24
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok24 : fits (run 512 s24 16384 (Replay.Compact.unpack 512 16384 25789334460985260746734590496477479017463259360527562282178421614935502472765314449757093692650693076731216551981964771383979154000926905798576123618315626748172019252447913304612750476264150125786354286733989282491321359870182781988194965587704527529504387901512966043111337715314535861578539514440867324582485209803864696550657715221377860223821465754921550049091514507757107389093351350624006359026501502986830811645973777154808314253825033395415816792577747825268878546405058827423112855036771719488848901534682119124161085783830790774241686111148544919171604680756702407906598573736801985867000224592040506425286950939240460781635849850531525507186830675753544850445024937113207305158015803365872888195957716240786370792718663851537718776103264283945855697227001270093559667106281523710163081025575947530023430767085098066855565246365284578908696047382815653595753643645309407900503303947350392699496119215390003908771548940579522003375921446416942247961581489811955848970711519659111744776235879905077329353406468058330473847091085776753119701261840866192478708060092468127189724279869260828974187235972238608599544371840530522941031601352342168631357943411330458560604732507208731822436977733064666448765663429060491925321163104065833446826652119020197130442934188749125183054408680151592043459003676061332200656120557305352636350407861897041535918772210132251374933037565600347570276388185966320694893187593756852310543959344478872645570579040385651684770543638108836534409862005673890039893904496435250097114438885326889393430279842475593594431584929027948980759300137149468253668919191035715904923205349515785891518861543491711301895178195906661147975988176856995567720338951802529500789745898371705399884751698070174526511093150478793538965113768828567645844414082379474526322982064468260342632045399771602134013724925793915040861731500664650102884473784611565885591496953206146484407085303334395516316220608535549542566006415891944580613141598347486030330173686897085866813830897661039109408377493492501909859135177819928518949309358120935042445064456209868512292556452329133110476751945895888614413750201187144146818434992226183684620658154169233404684709258855482597298424061151636253168919231449907504287841262506183776763499512687535501761861056200501191152919726962613294378869085578281812197884236052438801649959786910534449094817326482119627662960350345173780169663923166983104478026390885055352392643973424971050394667196605571952952079101938064406232302795753817069272559549279066449829836075642661702862930322733848147422682181539437522344222659133370018287243554803213250461726423066768839284158084365910924239691984525306699236691801441658298025067634554819496245479277285189302903586313062405770406824105752054551686184115949980577649139593560344604620481982530848504)) a24 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step24 {f : Nat → Bool} (h : Good f s24) : Good f s25 := splice h ok24
def a25 : List Nat := [160799678947751668359250449,30992789678531565876372490521920046,1257898213499792208667982185151,20770811727540276555053041862984502,20770445297288648082491671722214325,12008493896337467128834206813799350,170158708957914423655294976608032408541,1393962748367885433997987246779476648936415,28272869498274265933829886854173981019454828033510459762171345881785058277,3733781919438559667073521173479,1897333009977710136071916249859529021091924104658614754603507409872384365670843382,994188451233411323580765316687793475034526323579197020853636315588025557738285968771038495743]
def s26 := carry s25 a25
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok25 : fits (run 512 s25 16896 (Replay.Compact.unpack 512 16896 505685497459286619400358772817747306185591708892774593718583729307580218158576581695551084617739114859897306743710994836146479620558470057673080963350146085841719477578414737359853406473404201798487982320528855141423247545558505353665787039844843956497583006043171868824596189960701551520003056311333179436692499821470867096821658132675007127789028120243011289098939531236413107026575114654973587287755239230896335240915476719456700926743860702276073075550451949932900900416484301195797751474459535071357663891287977363831075788918766179410286920849065507792105369013792198523869085061347694812516750900618159512470517315292845981747818197746282654388564787145779446773619346484209659332368848418101239733130732423705989564307663469915140205680981366518205449730649018712701325311784297000624576554327169489247236363972313128685683818692697259762796740409243931599578302673567973721878631538823546982273474064706118596143664153219013607626701049768052207979851027606588949190797337077639665651114308694194758620628221710690714408755776284616242528771931922986666351219725657189408159617766164800904389193375297041757465247057950574857817314031410669073102060069587552839891269308751867766609975145097950380499643972173267872948328476978671895461962640081876160827875102849168078296558895831129003419147132102190712439269999933548062368282590377015017740957985621370358721793649822191448563179888249893968114768387820593597871822553667428124315095483861472634265861947363291884897322713959760725787440274864520350681480816653674110158015402133626261164733928102385486067990076009205881301591633159506006040088518346435486844433524599217004508957737222167118036577759852312456639370957887245793555768879469628803014186257251913682557966147561006326676916253026390071666590715207355349908287775143304300907379082287198824800822645394837858686203755603726988055837009431669791319929576005986834887173804146181799175424418326141707310630288852001294942415752020080955160053942334048840944932428773466605402490475465900813129752112150634225624779635148220702202154813737054428369654176926287909093552498681344038989344768237999983342241140545533228355881699010900222914561302767002619286894057502321398393230743290906673298830590693087652846188570273582965382577643412789742457889207602104900497978136704690574702999077919448256032307352589990297946872132290884188441145632349445885593776592330499127478040303663549255783160399742287199633634263386794560301644938773790234450559902011613981916043291611422949210160314694286305901221858284242310000560107752673591157014586027564419120314469303864926839994533748092819386019442336896560073567142283380084037712700931662170941061862205665877593540660074446695572580539446688294715611440277516)) a25 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step25 {f : Nat → Bool} (h : Good f s25) : Good f s26 := splice h ok25
def a26 : List Nat := [522730212973194236012593850378917228234076,10304702164991035805320445764060513,1862040760769246302469631133027,1143454043727507277455777829032186898208509790233019754,3783299521305050677263134082411,8385842514888769350011394895661707458819966334,14929616412183102225111127906207104,6244900165855540459343891543997206295935632817,6244715052247935468819767468210763414028600765,421298182943927871034842429446184755433884455427239500759305864668,67601632328797186113106912305221456442373854905844,10928568530630543522657606722196963537263674870,1285061752666593495875732930941475372811769,83086648750906405624236197271744300539,148219307322186890113778419954778916348,295012730825764712262682110,2060145022143647469386687071743]
def s27 := carry s26 a26
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok26 : fits (run 512 s26 17408 (Replay.Compact.unpack 512 17408 5770088447291963527990050736854583531396128226750101447374286365340093418454754172216827323376346913797627334662208927764940791663482348579965849004662079489223661520859981741466600883743489718200702385273467065802800229806899696428996943565030229417796429837268910926723194912799553387031783392185995414740636465746168486148386139121998325098321614602197555922553864176016433164406371222368808337491023965284685541004694080199907910517747840731688475671881330850156022985334925771138434226607733508070571821691741141298599993317510198626035412273608101773934296245197923554369835334584147472524830858037850927691661272642248084798626500269528627041507735753164305361530249803212613790599304630166520000630053280613042674793404079705557654642062075721124025305442366132330819638080845914235281927094984974675473181265770979718465606101046523793016243386202761276554678860201832830817054052409713183220540826398651953666246728151148480201862275694975686816826886637393513160971223858979148995441540470692658400101589530988532967884874653840132131363464835804152663659192578505698969659343675734536968581027648579174975447402756196627219989225253394638742398748089894314370384351470940188929385058172384517921640751176628726872530760202170004721596784036724667240372650169700309175250606826724913301732339065876996878974021925654628633482692296966251654423750365082147113169953975783653411778719996281554402580023341254833969868458752662363669854137361180258878378242220465889275446895141584501872216374963818117925719006101546411148867871419360828784043084611751018601909982121322021360456259479520134138497140557969479345201396586070604892111483260201338370733612412581176663892297701697054709266517011749068952094436921435160644864405272220070100587694914158444778129129828759265430655131784602058737541625507824870901798571266315622756980467676808668708978283044650641527297301687521698314240052037637984169971403540715323356865546842382091019291062026007418590313849962294481068255435716967040682359775979394958580284264837364703005691896996039926074601992157253067062730294906647223453880185608434800382221237006215758356917237642569088928223700910663413479960500033705704615233449266028375964564842300386816384062733521518701654232416423108161072301712966986537289993271502649167503326206106523007889265049463250687817812877847705869858512078771209992463180814071433395098763080498098052631323482889266511830777598693771037620108575705341753048850404359512903528773459964610889049042465527455739873486166180562503740377540516666628884402447024179357055963164441699295267985386426043532342009430347174318189819130795768731257347159402155184093834307683225018492965564352059285721705560837914376295287157888675125421112510672201103740084386895759588557417146944)) a26 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step26 {f : Nat → Bool} (h : Good f s26) : Good f s27 := splice h ok26
def a27 : List Nat := [20771663611646397596335467165927009,231611788776407318281915769274237528249364045796008320302340686771080084506227,253228318989209752806616308317693298297,1862077027363117149589393524435,229723652836768020453738196,227304325025605711818475221,68697178672112576322855961288889438056367640954596,233957190387823319561273713459530188518,1556415769301737944500563084312670890356099213624805154258680567965347680661423881,215211524946524076824807211,4364990335613596728830167833987964686400248217827969648436,2535528504485831964019036931894,128623563362609897829503705203651732124660272777019,2179001770810855669714056529816,56497382632756132850453363721255438268,2188933102911955516578702477245,363697488698415516507634904398053117472373657028551568920432035802,199040845994586379249120500057766766860745991983544064281756799328112274491381,3803074287179288051341171644121326933112398557551124025091366365521647585328962839335794578544985762484721308534926133247]
def s28 := carry s27 a27
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok27 : fits (run 512 s27 17920 (Replay.Compact.unpack 512 17920 26157980846317880187704831786974890966243374877713201324469706209160844693281352955651281646550635534826330695578817238746466068923665019699386535814217722561724383625503704833190308100259940900111844499125238439726835781737973461558336989567822837118642652896165197330711358260436847923496848643656125393014885515608078708515382780925584042718601191483236212480727807192002018885398596229089719791617004717609023574114902237103928246042221334678961694996367236549745165952782157763584855170322198734555841512225883943469358328860022621515243813801103318746592805838049835414410866462733181528917770891991237939640368702710289550929093274824475264642520997754305325989279187216941520226758716300494429447856985814932585956843637924014310502423136370152644605666120881245265441364517963248534880323670717212221707098009230693356303203516344314741091594456032272387259697788000161753706146243860216903239492133053911071911550201714049782803766422471933669185080922214622641815930719717524225290485590727687177053709031816398958244528097545012644743895543157923791977088426209567693804902744051399134283259763586927376813370338169903944401596717219868637847666283319502219877257230310980321722353449591398235437038746968801446132392930340314135338935785110405828797352608339219989717992481015642622378836170254122824513717463017770921848594002007336073442749456414395854934281468659354569184592765620009419816428121682925538530020256445003451435974587522709791510845503300496289577514702555929146245062401434867405255216802631592757403408520784925264772437056199074206080589333644943070464117602812384275646914621338569192750902570762180736880613509466097799935043772650135745994045058768353798880313849164512608013715951328686550499717512843107947456399116767461394875235342521020466758207089951970717683212254629929285693477129988427244295240031372014533817164110147650853285598372099555197959484752721381011040828458176961239299626748198271741727577971476587443410247138392692965713747317913820066422051951117703636600851937741938908243991383409547469883241274828105760807847922090510100957105799018298894691734595553464645163228212830512888969731360140599269481999658115692832170301185153318355519981800275862735747184524695301906872582736075693325501385888753732579960912426521694268127464811814401550712193182811790787297862310798493960611257372183016329040412320663602867388429513623832009514081563119292012453751887537989458221528118385922784568585748511793993292765255128484832556774463919822389719873567544865269345675208792565650606437248401031524504276560829264173448173526124953804556859331157249614273695510045298080192887006578224289456253903581321272605258977649290123964828187902881863085221166869866392799903766673266106885485218057959016133645526103148252248522389086638500073)) a27 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step27 {f : Nat → Bool} (h : Good f s27) : Good f s28 := splice h ok27
def a28 : List Nat := [85080734083956028926662957468696234044,46773628239739662851570036176410650524921639389559,2436553755900015486608018262392,162184558512212172138353769767778929020,46773628250628698593040067007238637962738222156207,10973170019700161813437891582116495447915415985,50222920006894884801415297969862806361750859139655555792030207]
def s29 := carry s28 a28
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok28 : fits (run 512 s28 18432 (Replay.Compact.unpack 512 18432 1151669055260271559639831579911045786603917372019843890332934272192355052199127662547773603677638511458336413209413763265650710035137292224652132534725208918444835677342906770377474788663065318551931146185008052604249743358749888395365141510566879203124395883923927686466707595449933863746693045750109113108596760474886194883845916389838099276869522709903728364857494107637840144664549145483471789586602448519367745367726961751310826506309842574190275820142558668532870438844364134289664159149418933307643740593193581262700933791540888380919737627585437595635723388448310119619067796826818589897157343523106255664755054655919671842161185152795230358629395569189919609319467663700895536588928738785590191116102519625891993646157581884447407212752819316165254282081612274957023829529864704639049153468349222613019479108129726279388134756933375949409600520580248955455231157913430046039148446515855844796882836473408782403461398322904432107463497658279903746727883355217213445258039581236915622370522622445099672570326726715601286040872354226910740697343995996956864334702681449159702293361031653576696531673133000069349128620575878692004372024106957492400628245856863274705414447304249685115343754913773379530353242747981290562573409442988246878067988216836356711485071097754534727981245548002877293349200316374348947992150583058399100840831656697587823691011512960801910227761586928996637275588352389315615542610696584691138636484369253507716160291807399740363000927974050424148356830975514398626664325951052802893498701319853153336480259952221377676909324224527761633023570337560662100980241143114395495093373107885019450441379481963596951487266913779319080940613235296180226286304461956670613287593205969779784100319260379153730706567655988599870295998904212230743551067716761604458573237435286763129522461884632714651689875164746762847417646178317123345942189847160752604043572716805880353416319859397868513683266228682839177555497732678166017844848253976754810575396286227761999226555070289401425672442743576591680679871855595078697767316788865953814618572292341000711563278284866010068698612665941644497015500003042529505999632058913927098587733075844713824101667552474040794627784646684423972172201212699130146120128356268037036103157361200765468373817039704255044233579409731307699825993736452235918529826553929224066441432572631925969190955949241392282162006064291442677468933515618234292143724437545377013113486517678867579359198025837319468078389700004851553768740007864949525833835363767844948210139973815650131029730840455647441823847067812401696420228233724810922137534814646061592749390647948199953645597962480656396201648829215782308895160045100200778244773777478879236093259205907060496303761004914201171911925219360749419187686429)) a28 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step28 {f : Nat → Bool} (h : Good f s28) : Good f s29 := splice h ok28
def a29 : List Nat := [178940502614072778361293412,227304325025605710206945894,5709671400032135731032405455204661733999430376,48600639112644576688658244818260468132417940671307,9219876343411727340987280935042741511410105724979441224527,11419184925000570179506708031067646754269449044,6130535953477965134556600532448557865432441730614566243174,227303144614159761800579948,20660480673895227931056415711260408938265258353080178830980908509253492917194844476649957522056780117076237596176996370664374,258611047722584576758572885279612250900030524262333882277477312800732178704864604886348568958673039722699833405086712406535752703]
def s30 := carry s29 a29
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok29 : fits (run 512 s29 18944 (Replay.Compact.unpack 512 18944 65422844190758377894312911971475634013224207213831852979163743296564657188639354824365875388894673723226912167682008935426156340756191750629738373385307225291856607415512863126638368270823298596743927213161264743912030434214875811905606410723440217899537405219443463363869608950250531554768787277635495654953690068432310560595137942890206713761657188961999840131209306536113368957151522282599240161070507786255544818365983443906275111027058092958293053192414038420941896707377854057399849914793056743031550688593116102427469564432118796914854674434524987329720284390269081280891873378921588294033245395480714939095435636924809054130760208486216544999077531023763321333918580633660099650211367372824934280037466264173588625879056310116501747117418047106429453660049514950397855719475652563417387668385929610328730208680248998019622133297420969351983672490033118175754353359173715809475694924140427429146323188313945282231748176811825374708090870255758537360718597588404358841689741774958847917381801512045182191293852903553038025249905981667344700253854875388130073709072532252938341661614062036413437285646567543834379072328085703861466742946859682007383226647205036038799595921031425743295252911401174083629225661543799332116113374128132390170199883720696766844211150872055163670841660759067753538483229248277506438208402652514158255767527671223592646383084245941388575227758646198736001438337077265919911837891505309377973608627533302562453748566880651774011917187887304877440380355912293795280154686580358896652681023198718547994855562831041246298156353872120114815696459290184962069005826668439047812582468683297917542778321413898764511453263554763046779381555556174100827610000590889758907393945370800049415424503252111250752892543676274761032600374311157700051507003959472531458907001275120029102518405472918204821673577465949659496794594532191189544093580433569846191572305253637690985964799665458012436278366354026243263432478877154478186510138767291232651362194199000984766813689174068215376198611855891859499872934774865861422999641377872755635928177024265862447005567656805044695204110197235143698376732138062197146540086422782088064339884191037637154847282223373970932151374279563400437916957243324690379138370731470166740967261452484376803589196223705397536816830695754861270420281275333712482381874615421010841548545408972274091165356473896102784735620488821329421571994492076564941653114128928051287611374647705888532799987718750828037144374500160360855414760982784772717317974432126745119876439410399007120460119975690538724320568366130983401368496954771087449276359568880899615035908126158543278845515039565967888552802810495814398768685108766078200043734433688528175207778526110814101385166331068915774882467776658825278522274743805)) a29 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step29 {f : Nat → Bool} (h : Good f s29) : Good f s30 := splice h ok29
def a30 : List Nat := [215211524946524076824612215,3763492480381300654491941326230,227304324917462142935256472,628626936989845054347539441846155717568205600768431290417196223899,696981371100352834330040041136757267418594,6913998771647913081910803086480474631909330423,1385311792741966283007893590424959434696038916197767364370563926056654469663959919164866317823]
def s31 := carry s30 a30
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok30 : fits (run 512 s30 19456 (Replay.Compact.unpack 512 19456 11710516003896830144142990856838802469467178699276523203496734663303849286719727703581473864266700543211633671591650405764366080106891434178075576223925053335952189077915601836957222701048998797066446585734691510448931843670355131919614282864868238355002762454306437881537808769969512584934842175937157929074891574099884676752427511475966874470783579559287360769872041706178905122121274137808406774095789194586747601045681914948800948173766741411297043734672751674567735924508994805952118681947043648089123377925503232931245283805171258367249362821529073905633196703295376522305431412269883696374258407173371720230300055848539717380075065502206760916801579759316710127922500851539226923694569354114645603207813271079772625179247120809023363635579293272403635670061231318399720581191115717226622649535924327246195273394791400620315072738528924283092795734266653510866021612869431546724965566105688987754491209317471117929419886561542825075068152861161675587982899690891061308800107220730641752168596865997737953732225896352872212113931965629057911014363880581670088715900512564184832350069649661412056774359607044950634889997720124191896454950843043006063455164558258811185944233693192463082125785242235047765843677486214170942609045023658051911913789873756694363377200750811180141427305917826042703380621766089966499353073919579993833394232688803188847936176526865280059033981167313566131305096987692608621481453298141628382025397075242676296458083667848682026704387762805235271778577573644202693226714121214519590450845448015034660562972715077504363661031015573183262899999107759854714001209404394877413074787998921480247428162362672790080232078872301780600721578566030850330898589356570621393861164213695759378635003764697577049906312371493159526330403848861117608676104957533726827362820753672621425748740530609405544680881015820637941417076454941336626788688305677663594423843874860438298066095827144248462122365529717996251224031315796207847171879103020273303007849296461805325382830532284510544694076982458271088988602207437746048465336855031320666832635737938193223738228730513653312153297021137748018071540573316273520485440646633555529279854096785923660029806717292772862295154558101899149290426853889632438823332723875642012155984069742967194109147143959468511213332603665970048253830187627773410376581729016886732747913361210363212825377625101743029822181109201370754793953553808690284927301679875424257687399485380118967298360459249891738250198366438561799649272896993796298336820832561837003794349916799380949069074662093513166319307892024710483550837509018485957713704924262629126954603149575986807450118306817206576599125122976366315537809878904100071164011668593289461221778885437856524950889692807371968902335452)) a30 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step30 {f : Nat → Bool} (h : Good f s30) : Good f s31 := splice h ok30
def a31 : List Nat := [295000774993570393043652125,83083646270861157048845116495970356882,302267762383909416318521127,2416686253778423729694073835305,696978714916476474264982386881187235286826,11463280014083619186708474530286310331066666796,15254204377536866687000707178319685,3179184777706098137872320188230,102357452209742437205950318870035353415,5002556376946000352811540720803510617968274504895884709732,85080896402660028639841881043818794855,7315406714116356310253490942528789987719303139,3525789856442185996880531574757,70000167609295307180154004295849904522853165239269837632515389213103626856308742651110269401281646591]
def s32 := carry s31 a31
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok31 : fits (run 512 s31 19968 (Replay.Compact.unpack 512 19968 242716568380661252608611248866840224211427009495364060120989775319610760321011781079650459371277694725262187776483745587371022326001724917236066311261124393399124576140766645290263988311419283973699622991764773247550289066418306538514109127441041993557282470134007441459028163890039895225117376657611437626057900115082759964652430216505471388890212075868448101242420388248418260034935044034572964218434024243406150883146614061020533087161186729314415868808607817556461044353575345562447935213124201351097539792336576152521607700379744633724601907468064823548254273562503080284085327304594447038250069950133433487200984597676993536930955972873743068230603472407826615873553215437942197686784748044497082588153997123051662551753072325909674685533709779395324408832385801874172138913630316900666037286942347767703875914876349426721002562406742280835979296768291718474737762661471010067058855162215481826841868816486939592256926052470520317437273155030008030311535568019023410798681994025000081577359333882989389105533552693752237895319139343749790412175607646679513381337506767186564224218836249361065463356182928226728492745585258897231241645240981833763453995710144104038636579211539919131094519528759595212400069550271715494874197729034092834243834581830204786776696937183010793715967765158492897113423829978856603123694506703387418610179725302343735501382962373413799036544799841322007098420202374978241038809847694009337665504657170911506854592043121485340538393743889289138988455766619596791682536611589197584976088182539555893216217775576746843608774128032024417376792969042586472378169573890510392145007582706277063517216312218563428283737992605764616167044582789861356975317829854786192531755266148230279294221163596435772055401412464734529291926345416155672420724517013913589711786283936090593955447961889740662705700657524756976959112521980286208574852661259234566323551645851676709485399690082505603481313081584721445694130521274874221595888611581418005682242700722328939944630464811195755928303083859543867097184733734588960019336740314151716505799303265764130743586885121056810666556471283215975497083240377312179343125201716872837685630641269994779030090431814587795981435292734649601693700692657332697908538264757427048111740859665126941471913290855723999437121001607243621344365977356754119341343052076942450138446905650626382852926530360947732956165150534813537655418580053915732829573603837315388587967556489503025728203806597855701417993504790569423599134548756067249082384148808801781425065916225154967842581865330856676987568145840107342393328823763667144972567733686246555235842066166843320145743306007085863804851615418284526967167680587592002657632877515386659737680810467226412009148176217522904023783792550729503632941828722854791379254709914105144877276392385296)) a31 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step31 {f : Nat → Bool} (h : Good f s31) : Good f s32 := splice h ok31
def a32 : List Nat := [1366659066207492733503746379583384257024054,114633658452,113022586967,56496409017671617389979480252964065620,63809840331979876891739914121905361272,56496409017671617390033530045562278338,143568631692001724794939685649423028678,1018640344497925170593577251489661147497154587449196391466579563345885238515737152899437580797,307865153341159401686302253180914083617569621253997007730233392817683197966842823888794115872095688267699535464911359]
def s33 := carry s32 a32
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok32 : fits (run 512 s32 20480 (Replay.Compact.unpack 512 20480 980280599275785823584150942180346533523911760105998153851443924295767793256849270140089973595267411577769174986805000216718126339902841115301028750206344457169524476563720992361095699668995684052785217903758334954126468761310367519498348289009797142621553556734159840944763855806773305294257282931391037749836756638047157785492823180845179207239255363843801430474245787926605339448414586425295693820395692551706299324708418630456525258887234659272635224517888554941984190399796522999828243007175424354760542307048084711510616728378995095226557792890081303161274289540880875380555119631208946441018048895272714132751729020990914189467935335432048804237768961407846656819108426003750220564943220288902422566421591270075286909446665399671515794698830340302525470208296289056969513102498659008036298117246796542005715489255453301329058923237171994308400822423380770334982777546806710156451089067645456616814440809078398367724092320139336933001710734370977189182064065757629039268828271382229544433418430597303258871244756446161911683158936196030235443951004861328105299319119474157263339076202288241149677356159549007473071224835492717202796017813065736523403527505163150577583926127230894315405903209808096800597964956272385774640114711982507524011355955469236662967862797326847344516678379003362309804831282165075542150681385714319732239311876115462019212990992237789869322292745023767802839006402891108987630733268597807837311360704953535009876665145906354943418796969990392150635845951828079128780063111602721406180550773862213767252100391124054814696803911850663883163124606009486075054277891710864188970965713310200798061412763237683135581453292013744873751487619269682362052306768262073269169075941271589432777635621319221841595899070378845300977598793975490154195195627734760623841178222444016174099670308197756649416927869029639477809955341160817275087893127709830112109170201363438242815999670598480649205793284986885898522630119507580975493770457287120623701560996984190257080871479863187203880914926311776146545778587708302440742464223866319047664784161463742447629528784010734473548006697929466154001666200704489288062982550845136722088004254521416909982303152210782773603396897194291980536811743566159600230013969545499747726430156116470640141471478187612443946570834981012962387562989548586775080398186208553389954624199285241950871234870695432487315889837775713624529973531626888097991806890028483621366238624021366096814789504662716313661410626886697272842650150912989410184692568286893407312027702892054217411943372215579466051007410853088506643009177728482951810804244267877683161848453523521982312489488733984507173567824792550666614303735113343584781595819790698333488061326822496701478634440620343966914352091949351558261771561041480571959078018577831650976081)) a32 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step32 {f : Nat → Bool} (h : Good f s32) : Good f s33 := splice h ok32
def a33 : List Nat := [6896534303914992357175228448821811,85080409446566175342656931329540641332,143571390723706983691033610798794297911,2476175091301586310109243396664,166173459780890634394043350048433984059,309521907561303985727099452,288967364398536516628861501,85080409585234804917150802399112745535,16876549540894263308899413710623296,2535598632218290407782499504706,3397062224620361103849827095107,822207279377142393703076369439114132214345,841854843795753425736380371530,2281419161134938358446809888973286359978572,2535562346734827625166914179663,3496097430124626995241842922066,261155131941134673973367381,696982703249649489134168797501668012839511,2535528504485741876639500751450,2416724941175538743136236753505,19482031767178800026215,227297536119247087384547945,253228318989209753544558128860113293930,12982059460832028502379196352057968,1465880602580131108274844881523,84416120135610191061536125089752273524,686089013181646202910460353801879988392565,28558900489821163023960917016105590,1862077030608663110708699845240,295009779274655323624329849,297427630913871382464189051,696982703574168036743981425088598362346110,702425891810952033396944955175191686861442,170158709047117440191325819968521392773,3783299521305122719465619837574,28558900489821163078034907997393543,27155877354625513443979,696981373615817339210677008224256149934734,233955243335930953367348563525986177683,233957190397734095791747765663678091924,28558900526089675608296515554824853,17850540996659252407963183596753559,146231631844632595875175642670782010023,11419250258548051806451735543653071702133887660,1393962747637243261255917841398660347646708,1214273716805753064185319942016451041317631,19229903306032594525466783772103492,80427056746302973590760540080161870704,5531107544102569559831817423566940268052796329,11419272027979309335485849679804865292444521390,93546676540340724245679851678708480390840759210931,309521907597407550073164724,19392330962053210693746513795273654,3387273556539072474077889090489,1023675710514405512932405553099498145338304,36453720791757076976579,27748544975168081707646068865160133,1007320886982410251457752455051406848185288,11419272027979552773945295719950130108555514829,231610352647003367713702965628734909380178327361323122286016411016580022457318,998265506396894158415201103701574434802282434369812541499647275755255488307182494138772739071]
def s34 := carry s33 a33
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok33 : fits (run 512 s33 20992 (Replay.Compact.unpack 512 20992 783745958546488699634456493422988273914829860159251668888096278897579142024034470002125597147153821817563224265455767635245791083924648890812641300432758894836790956024277794171802069987611451103737513631252432357880234467140990210956711101873638175682773712593495306203910195289323488201493585161833043873802142950155229282933896301335384007449024513777514875898415815191549448205229626570172738506459770740220279403441786936325217957047562288906256447646206191685101864183417013130260077789252826477072999822070141415461926289824213319005113631655204018635079331969581953149525477831946037086109382058819765658429288016203280003424882105483894599629328762733248546196313475882135091598874964097665171124253451095050666144608311530057451439706126166095297983897514647179767879906132435245242803318358427367339928035663072142532551049169296709918016148167249850371975342776318653836160304124362373304842466288644242565344561124551656127971789960461481355163121248539886834059478256397401787728596982357540766443852158234178253285185940812986522057028658832576493682647610238390147444045461435631318182987536230019491858496121154145399594656921691476385487709779134125867024544524859204369965505971290939535524541643777311580816418940690253091718827338448874096668679343479791476482048505084142517407505037843915935717455241817857633765583763424759595300375532011496760912706306062561207646605083172832776970999575337455143629825318112455060375503446167185763262797057924550729471403834260224793771256155132729170345770023758773591326270250377442933142128265221567269418875192479806576329164267630271409683375440573859454091101330222242620514428382036919550802203686218380588144203384970252822269101825560487288281501858755281015289535556638839088489057881851089107201818718376225988514459579116075742823015637263652716349456950246434690167940944666671656693294744074735684838310936293045937646882444486898417291901141467894194446119977123760363505479535779891876330400552213841300573290904821364064707756714983091057747749619296604181012141212763622390302449811997009272745745538874880153202162772381875816788711952139409213131109615556093305142700017142401428686008447253886722103782389786893589749500708130208494825521010716194118623625559107171607109452006615184334583555695962777173921952916892572174652689209298413629381886046091536962418302935242576982564267052901264621731815636322031545188744719296556588745975953972703468972139427234021882621536899750740837172065278074297267924864066134126981736102419010795656100185699328733770560143282829186313868255334480496640064482830485289540116195155696869589970931156641239499191985435536954401804620136518808370701444009975758814700943499511242999976573759424355560895498120197678308236102600178962162859011825859482623573441667921411521452294023510258154955729354232126596645495633266615206897898611860695264945086637089625169284970505179824863791737083706964817311610473564592820061005066484900)) a33 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step33 {f : Nat → Bool} (h : Good f s33) : Good f s34 := splice h ok33
def a34 : List Nat := [27747218061667197408426,170815939614012699394866783866659427515,20770772142470139824442782507390213,20771009875323865203289469905425683,288959394504172196780889364,2367161405736433252528250475797,766334008129285576809480287614196562318130034286056735,93547078051767582522187787124387058048439151383846,6277808200441916483776026494205626639878358328701331854649,30506011840789780536712614140761530,20771505126306263556753721259873725,309521317247553995839919551,421299389349075267984132935474863579123764506285719335492242920914,4197832094177285588,309521907597321788165477846,29856974733472189069180194777519575,522734866975020730959291950146614569653720,1279545450722970522794575584202046189524458,223668987034381783512307179,236621487644028318372981568469512672751,27303343143845431530993,227305210901653616742782451,222460799715027451334514166,83085918415786321121067889502779397627,166163723045572144095761205163908290047]
def s35 := carry s34 a34
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok34 : fits (run 512 s34 21504 (Replay.Compact.unpack 512 21504 1012137718679043506205840325479760759965500565464048888768344913528632139093218167573812843381927199062751803373123566634248428927848041458893829140373697048297749079396165326251814821428905514121106219515125722783371602630773770198405345478983753179855325268965797420966384643675786555107311899932320603149637075947096808005480840845927236132716229853566435263759445121230652607157458827184378865737110535916473241528827402936188823019410155954402811727298726033498617801897725058315860556734262033485861953248686205999608790443019900064513649085094926582974972439066893850455307928601337364708390049519624092134324522441394540217104689155534849783230407097729202799140801116111079005164036170901812188227000538086722275873488701041055767040289790603559571237149304248813376014271454409196596239748890561759617376982095632520424579361182900921862962590965919768362626793700273937001897840315648238716186282191028626690050035210024590243314718517634938160222033246132879539820764878312219122936230818986283747852209070852109136496552118490840525852107225409188597218149943482748395006775000675370730071883356180577010175567193511296796212083731861492882700109313288001553310666459022152167319242445451874114943472490196823453635443013354259519558037410731713151998261508893454332324869479917506589086701981125402396591131922435596903928436571708242070033007670033644456684665609550434621322430427145860276353156798701448006851797788470614611427226175835793794804524572276712391715388642133372529838799212024609533982420691704654193908480004729875681034821758515064243340567099063602425555012027066870448382655561611493816508738476018206742898544622384734109290812088640550354408180029662202462269529239650619194491817878279115508810511908452123543081444142826390615282438554714405394686122100903881943673438774568450003359707508274907175340311167948887572918175094976944342128999580763119155341482238699550920132454516289540571029310632705982840775046313922689873325534344032886627323320337649314296889760918773070047904477959184177608348633421757054879131671787432904055002667528037865546653282298451978109150314877062243031635730169102951869737125986823340187484416237259334702170579743062994084091903447245658154003485727608410943063136181733587939288884052921728100593057810073660170427736155311880264523671058882060909211893542240809129457846403264006481975091492060673509904621097103173718509234024510824727970829827044071519927028851061542572042953253045941998782124673481477473004395419772782190908770218422460832533768127058409504706950755661367507108394212139168023911077912196263715564542813359732326702969092754641778977333268910572696449057075128994923441362766166819264186792615860992120814076085764456741425361432368151341803464430312863247982771808195235464229834847552838531222369595280279310301675552)) a34 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step34 {f : Nat → Bool} (h : Good f s34) : Good f s35 := splice h ok34
def a35 : List Nat := [309521317193286483294443098,28558900489821163023976308568282715,1366696284591364784653412115331547983828759,34643504541972847946087474830399286,653403295872661100929227799400413562853232,166172891338591739148200365719557691251,85080896432399607344208680686349735798,20771663541514236550072381660649336,20771663597138697861373962836727676,2832589371556780384488814106493,170160413383582299936507903893625001856,34536322565486463113090,20771663597139435731136911218792323,3387150241825214643048379275140,106350248156693229353967225722731288457,1862147413749195516107245573081217633113997,478951630238049322248137977675821765206701477955426207,550799050996861803589941598547365386230409519558088652,11195671072365865904995880461569725013209110477,178940502614059584221763547,46408252672507941798937221030057472611990980712422,263307246763525374603229959551002000903206574116396774020801419253,2831203454191396541148644956114996045150916044694831457490648402021572654863538174,19960238464812612583497005052483583]
def s36 := carry s35 a35
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok35 : fits (run 512 s35 22016 (Replay.Compact.unpack 512 22016 41879175758304298105670802683079775794943605703987357296321271565399020976602966708726922495425239644044314930474810023525410145917364083388169837205628481947469796738672283715338231530047205083197187595995723954095640777863015725210035559064297705753386551383547629705258622198435347220964017721245483605303524666407661736330767702256119371560159497687020637296232371927482527212670136150062369641559705563069270827819006552260433616329670690769809486640344004061940452600369299687933551002879107745720403726889854875164878499613513620545578577231111940475134021195787648914990385748751126803464397373338793945694564350559814491426393836326038081492306690232077881260408179488870685574611979705092003598851518996044719563242561151800533870955506022143262210771464480087358915880808071766712260873041317395010237352526375133224502646479023783836923044080936785928118196923180853084073004139396194439018880242615066788358195904846775871784380337525030263573695939591366099421353415428177540133206112516071304092626907019108399781055368177403039649085861556703498832942447184221598019937333808139215739498147926370425198172451708639359508538607754717525467341920423392999329151394838684165463617548791351768026710319784448229177177088973741734249119859185079675626590879280506420891440562383206642901599328743482260612136939627315535743039293280489606463873055078849832964813235347428172540195966882700532013795831313173610841004891465171306607208216020738226991085937156396962336546608631445837432188635527141593777726092008347115290306557662947031898378140202893203451696149700825991446744389984765010050204855551656694669761135659745001828655806962029024050042194143652445129274083262430349977162669197732928741850147088062760877788558335090795785371286270178616209936912460066818429600677358992180362691086319345685541201101797574953209571658366190594533095261910283237678902613295138772034111714097692246775331788775087256660139128994931196141778779527397350346286321762993847843999667458378359352856769818289807085369509222120534299237886778077694220708282959571292105843321311939509588176335379660958408158435215373956524209347652713927029697391222789049212585390177685072059554360026614103224530475244187270825154740887249503751599301309405059917776044824890156307270060166894492169565463358738546203576551075091672986667162222684610280137112016895209015256086084243046167130254865392286780699035646097275858015264181566646107089688275626583903673408243038988492761552783734320631193647983715083653120949319419941484780758484387816363271775745628632702845580185458970949856281357736049305503422334162055411091112031606759099372359591099092727665444580780014519454261148977263936525067111661548155489623294646124898212356969575511170887690814597105389031744760044903994514279875585797170128977311760236353992379296212971918293494345182830188128912008)) a35 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step35 {f : Nat → Bool} (h : Good f s35) : Good f s36 := splice h ok35
def a36 : List Nat := [61151384459251079548553131418596858361,6130712573760725163967466931535869920590512773636597275135]
def s37 := carry s36 a36
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok36 : fits (run 512 s36 22528 (Replay.Compact.unpack 512 22528 484940213490875248421430261688700659497193592294828218107763841099786536921194177892273193307100710213228389789406927717169848789044543115355107395459455659571828671401255233214759691837705147160631473069289131386931792961502995381268822018472522830609743253540100040979363885731485335721845317187980247190272200885081886044177070834803112713343242946585137684190141527280048578114666077853297799768397025181993761184458083878823310662917061664560719253681186783527269339716124605169594704680138400536157691666162951978041547198880064642287508491321039355172052585499578014979648856768300219576144211762845908867924324019910680569102812200688600078982449002502840234712772429567109174674690553006812831172187628008411877174572491431218593635742047654248828126604426862056343554507769750069453093228974632849571395488566134237569445084982536141165286927008458309323899821201604383484518936067689440295229844176384590771794494182172925876365772805204846669810961162496646114808639858578508536419016541035498979068117576782669306919172952410978138735236416041076385256043944317488236920281300741746632662810056518188194560160867252615898948467028770687710018254412857479826986233024336024378584146816947170134218464761026805351525421974370821249594782009514198717510414563650577943774708174210361488803802806860136936137534618599777727594814314952022638035367406772480688988999932345136878178414546543712520215188481505568302491032151724862961417448757596342839585001359483497678387207673505545548834956520037860387546356099289956275518166374357485252630464875162136709774373508507502461014904491358617120472851990078270529566488549834504016015918971660641054639942458470791592711651829355084103971998955863700406778353460649790916517568824404609963089001920653596620822993457243802060568795007544410190134262877224370463898877217833469394171360600543486614471233419762595821378435201114426412878176042067006632268178237341042623180814023141680469129246349259689334742042759411454055042512208231907624307505003303366828880817210111212787027870518845815195658421045112258781768548295770219911558008292136148166548455694941592436696345451732353855251405701561811025727847642132726831805733832504622296629637608471918129724272665119082884838736680469799252568716312204905991456818108633991292892425135563053510893110408677491191621339078527948002848909744173757106679928494958001869409249175071002541987403379342448660243590404424108128402178238334977009042396380014199458762414905942834241300712641280278762103564505753631049043168724728352600937142339584822986526126644727161828336646401594604717208834201238580092906535282807830494390032921851264977499512315883051434024956245266007819934966138456677186335825972317155882493173)) a36 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step36 {f : Nat → Bool} (h : Good f s36) : Good f s37 := splice h ok36
def a37 : List Nat := [28558900526089675536221329330592265,5664917455157622147779169194622853479816944498,696978715322273232442685178436080498793332,4215745322583251829,5664852106985792594022079921118077713345862524,93545918293216596827508197420268712624887538703230,265987294922151439010519968,691536856232048346562072438830242864880547,30830520495764186554722439661018021,36454765969963087649711,5665042679068649053133723716478388370518760373,2476148492572930182280358288310,10304662541237633958188501883739068,2179035620733156281831045225406,3763491271455481086040643918784,10571244734370481289379489634417060259874135001,3050430553942991833956418378716,29074789135630457396189,76536211441173128655812187823327621878752982109395728118733823]
def s38 := carry s37 a37
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok37 : fits (run 512 s37 23040 (Replay.Compact.unpack 512 23040 282729795859711902228151784794297966230729458994212428981209213440552724416124664392716316196329354571031461515034298417174458494206104968348322332696262576950613804408298585713352334692359764810852260837091232540319874233027215164666287811187943421664381325336897430386889340568004203090730342090133030391945447191601803031214517747077824975321078092696761272420135909267114365137095408465207400297573256834283549560024408047367490316584976333688440281499108980989150403992278383966037959708597043920946458406717839622335065980184224376341110824816981300296633663604720401293329915886265104021921279678981451162140510838448778619298708255993459511748989497431619024055096454718495078105323360160254274153509647269499028214062133258303775085169955291374849286818772858320436179718911477897129702826349407646699136947925222827072591421159294501714494640922946003252938094102903522535455324728673412598270264585023627299502869638009592571560289265947298471733400686196506055945511852799329021663258427800883036532167240427811352457202563402206747210226083576139298953556133199866012704379754747219938661503167468047598903664795044941053736092729076498689274828065853179132957842435065307443917873921711749210753208240560368238168885970085855705728776507003818551748039096770948345421999266844152301664363513852876161463088808192466564377753593238354739373393160731131530266016778956707944667798107551344296043334478245083646244071289722868185959491237894642473649650237790584867169923122734575007512598659945348728500517595533619923327598640291819319803432805830910021832312291971919486284281532173738965986028718006254458554358682461003579469633906261100960788072291569558723982137293768099720201141002685451565595084316287404993907111256687822192729127525515305515540301248436742891495706070584027368336830854599818798711632735642548392585018031417791759421487667205941334059490734104686265424146721988789197570996757239602718915332458553199514230026388560897195833855197238891697977628007250371245356466568072080374175689728878386046318766654185960662758749494459330911656082188580253470908135358283419396318129908083296529077810914428635578718097082869352136385345534628680925677229820603239451078699899900095526110045305325093222701321570194196762162024180500671068624818735568319929324316932654077663766486357569371587856541364930637204287437441943200634583165191871565385920793164598428742615882508247309626194261948183763209537807007825309321673751184503945435816223867253973222925980144990903766771437834805464748933672012188485423028623070331079631570857594035761238961207337475326814727968582936615405751312857752654401719085177027821895531886515362019597651472683953049402007746799613351301715266456739181503254842262484265764218822579989994640768017485287766614016251466649901372975279302028997626608433388208636)) a37 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step37 {f : Nat → Bool} (h : Good f s37) : Good f s38 := splice h ok37
def a38 : List Nat := [30507051718885703751330304679926789,691510266965920291559173181736906039417932,1823245980042700736069959530804390668138891171000119049948509731457794735631916188,675176713353715245312931200580181165268225,13381645038010349003893987740342253307942329604,10571576849960596125319829888033913665648516507,69429713539478285224161523127853147235580792462847]
def s39 := carry s38 a38
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok38 : fits (run 512 s38 23552 (Replay.Compact.unpack 512 23552 1212379444016311203946648678990691132076404755575872098580687245279772610653302752195207293302558640500259986253236499930123351224406621367863589378891973010528777041135941605957823342533090146694426805409929003901358338604026805365186186815665896716161317235012135617943423613872698796416504372751615048409869258901519296619059764241450986300613122552025964831874265713235355868021734060128489898547035343055047055574978177159506914633766550615799142686648792465572638138089343963680491360347393508062587292331343132841307067739625369660677925362854689487699358784300172077729909714735836560776078070106110846132370393088576926470110150589902228828027993549130628973411997084783637955258861044675694426831940318998846013682980044672735185285277658720687416883252495335892204814113320188331158483312225282197675153232522022667090231261029569148595411326726994397583779824147306401332349017543588622155097270808472855641082070625085852906335469843199477605689233790588562523584421915924654770194477202033889652265417322397960724434329584277758939924970883369197941573885394148019208670309867656885248324091991279870944277580865793971709499246689945301957290140359737528639812943471235978088147910325816881590035449937841122340844905229193120693826424947804142283359009982123511391040848895598435740521855708173287103715196806177740465539263212149845333342230119259841324664798711483472468036579205586889643545625161417157120238412510764386522005495872625418238468725350317198200088119406116868896493533578386706152916295124649008170203302576664110021265344660050646366827733676637884793367723046456606132379961906096587157805752934677996013700217137117614253067972939873245762290661250763448347953405586186598677300482839741169055163524647890670637861293773208731192035303177004031155890580549112461310738233715153703800529610864815693624159348090050047230181970468607574680870185721116054962062115530163434393082782226191467092826120418149211570507415082806163110536119279544067190596371914182565832697061061330916244613260398294464299750621464261892735738550264033171830950357561259069430863909134659474408562947376861768501492537245828391521328531092433334445259115253905969431845093403689362898790259304193435109899184219671112951754369647302092853187932315779302043963674391672823351400020430994645849007651134625184694447343667358681159918935216678079136766657548800252992238840107834188187030384386622673494031046202014067838416530966678388986948351909671910999882041192069451715112313457166104403882098529982037462939633670903677857659731451455904159724450762113462330525104692370806185472886230835819074122587873624820315636413926010354949520036777288620581479861734756315372197359310078302690279372385680889590855897715124203249990295492462793421168817285455872557134561424720408)) a38 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step38 {f : Nat → Bool} (h : Good f s38) : Good f s39 := splice h ok38
def a39 : List Nat := [17850590534816694935412564659429046,1023625857080756231899426798590311813799678,1116182660883251493961464691811752767315837,284130922385447976535482245,34388009956583444471711,20771623995141681014752196869382083,79290612226634968617122107752903523326520253931519]
def s40 := carry s39 a39
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok39 : fits (run 512 s39 24064 (Replay.Compact.unpack 512 24064 1551406111361687564075548357469183518095942040973734067165565752501272705407067998109481946229675914153993313059426889770827465076709369697842693236768639528362161815773135774942169540310621055556784952732435291849807499268758953720437773368091587520191270405179738843968362475020295553712619863568390113230342499004254268230548497381063277020404704381463067824563209630734362213996772473636695923764465124364496530830113894474106801974607545286851130244390393892678264057338361530750561363933920897810834794808796623607039609871377411703803891419625537214318465145090612635525262812492776483215971456352846886976886262798203282514278855543071897477492602994772267667828346298290128228038156163302833447222853999684104079648490305637958617370888896745315651687454416549812625502578905584333738863971751533173822172256841408923042975429530163346867167541644099870074173766506488016689579437299255829599983856695310370014277904180272319825429600400937077451515766289067450118404183652595253866676767951806263503399049868234027934300285767769413788264643645839146245495258622316622797038953410191731292269774526499066570275315479229667592294356021662534307360993325542300225728288731207619638117239542867017922173751146807719564963928843328351999074123951342195379411280692761609351273176219351870096203233469809046587388740649567743316941846060637290384282331525822047689082458689630798335223897126780063532158952295939630464482840058649197440135881060346554708409461394595325344364979039443565687901955254080706955372872835502884011205100757817539063503149463640983581799168060716924830689651191282330878453874014923553608366274451860604827895779278837159092809443404356809826602706307226023799410591448055296564170177413919031867442900531027476309656659411048000662665299408870447732056187100570064329231682779873649709432359327903668273213172416747873110055935891312378539031851586986552243666736467643421376748540387404735266304454025323743953608949190639842402260599643313289370647429540377427327666341933060473500920628574242426857253936709767177742807115982451218037044303686956276373932892049505530021745443561280984646960196932930489534311703895935037667778512652388681480091989302729696624342900561456769347242937287380038002066403471348178789067266411549226905178513971751362357138872835362330468739311845664435225396605674217062552717152602908998794312394823587375456317895439112389936315002845765871334705046951652939947221643095107345525174716779278347237787344088304289830284528416946156149149531417071203244901495076981315368684451416607653103104478171984917549780697243785907844550251285894575411010433866295451382374627311683228789530956572911077319947897418642780044033081008009405981818594294557271231002021044620774403919424056152434863292231594688308810616190003700435608278792916385554853884208)) a39 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step39 {f : Nat → Bool} (h : Good f s39) : Good f s40 := splice h ok39
def a40 : List Nat := [56497382573333801595979435553033740387,10142403245063541571758180453605477,1307417024586530142936145748071,1366659066207492733503746379576787187261544,275162771528850082796306746579377610857,1257898213499503969488221266034,2535569614457565370476894118003,1197932184255255128607953114889400066171012,1198442028042544255602635858069,1584742191379025358923307442327,5575779808577948534820342691504767691187740898,2060145019929353439854069309669,5575796142131560739866588933485924416061890950,3065353288974861512362944281260129113354412363050945536431,766293447756419532670622108229248953052687708627067322,222456519205638648858436027,3451083822286401577497868518567885803400907246663280342675692225487303,766315005084106793505808238082787200257668324673118686,9318126668613209021715358987505298148113836371264726557163,9317968031014111166856279757187894583710680082808798634483,207406678548125905854877228617884173374801467443856331641656303425546380073072149423514111]
def s41 := carry s40 a40
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok40 : fits (run 512 s40 24576 (Replay.Compact.unpack 512 24576 805312931353885782553995237437661017949123304187350971925536521344964636656490651316959703268152199189900389504675117940182989973543120497221529153972626893412840444800983673038910914599323812275170390775999893774735821579885553140678271437308797548783588505361734100978164856315015394581321499599763865180180557697657615346609744497843610117228506229141621126832299808509481263161597894956105186517056889179515706990858365284796788647985888636014521538028084097271455085876040703327163010111103074147391949310739957341664744366034055557657278636590451957943156330223058934111238504409141742436547069833320751190685680631891280013446408268462698265687209503313493075656270099051479102263504515196072081799339099500817805574122375244337614309296422184399649423558231773937712924159649865499188346431460248423748456974003322201990674988526913922633813837956192683992525085952886732898733142312456173698457632236035095894372548200628215350341345415788781225492541406717103420488383563359632231908779042521904166204095615728520677704581487044117546030245200867006023412168227051198998281274878679551606138056740091143987884845433341109807800048647429666848909327549074502666500279630636501290939313570062074299953423909186192539268831596683805921834050624000000987891265625450423676038576044656278934002183576076697327307634590388101581197651068069751129760740207504087875286715449560629719107055365084821818437589758526528217710770289587554884907914531385129472914132028597868146291854885663781608028997780903936949518189816328063683574979536917774892157996581780611881744910347268172435334331703356687847936389080367239113216240778986076158127905717207360451584090919952499633561827988876331787651673534436940433898001522840079346763733311774774845240823886240472842166453993104151237377710420290920744563619129516926852703298459219555596349484674226474759754274288863649917973720207406072130566104616726437498084262175784590188504536383874442407894941496802345804798996158734725454195758338422060879073024781547638488525360615748741092757821241151984614025559481495177378715933458711585955876383832826213920894398900347833732171185314198185715506429170017795739629586049659478055324621296965440245299291024815216436273813694018112224024876270035609141516026225361434126044298769299320886250155407848529805723228754861635635980959942635256001530242390488103812695313419682516720570818512143372601505258755985445012413233543820486266693944467662616098517960921839990445777249814875882372657943075245519216888312101537968025139691316400997591406892125189386857788129061182724970957230165473195733599393455843951213091328853152949102231248965764455043938331668411810979822012885903811948257256202639963271202930473525093865585671391741637866322831872323206657817358557806210706452831628913818241793451772732197875119102087052617701)) a40 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step40 {f : Nat → Bool} (h : Good f s40) : Good f s41 := splice h ok40
def a41 : List Nat := [146293159786515229651264120,1132582019070772789593884838958237592609506,124961793134527297363079825343017149156,2535598623364970281461831852774,3783299521305050683860203856616,10142046678430590938454047861170921,19797929626853561205993386574242539,2139398573428091102713608954605,2139382853850444941256790139632,128621779008942860494481291656733814726598719202037,295005647204031174551429878,295005056259517751550960375,309521021180690184077533945,2139382853850444818098602664700,2535598632220019807642335732477,3763491271455481050865130693374,3763488851832612105955277464320,34977260815278487692034,277156613522527456605662457169798128387,2535528505667036179848013308676,8207360324732935224552995141690939602732081953,2535603466890064579184571409189,2337467770493036663659427947424,9679525287875696173549950768128111263510356909,6277850114117916709369285306512331933640334888129493656498,9679525291201686948837410062325183708712330231,79294671158285014781253674705086638776572719588345,24795396738501280457722,91354424089779581845242906257506767503783508239359]
def s42 := carry s41 a41
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok41 : fits (run 512 s41 25088 (Replay.Compact.unpack 512 25088 10861181386154485979773245671864610713621877997392620583521292042600010706492704968361876199785654540761948729363080404759866040867057086103276443383781230314361539186450085690944459032197560898896283123908989915574185516898896082464271519415160781344726455637470724374196039437165632466306815326048719476355449805266459560893890235756266672275733907234088513088374058735079449669504609495380366981225030452459761476816726597905975659793980849143018566950292650382491871489086909985448072275019766753980427436696479597652476758682244465388337281937231056721834579686649735333665319027055230644063317388777119519308278012162035459450991632475896118372710561326455263194239427379228693416972036100293951099956310053118439642828036114055869885944073815382304356630762397656083566050222404314184573657009583663715061173388371127953331640204583472083725216181504440008328670665862956851958753768599663555333765221822793367965550741830611438699888073102872843581650808752425811722282649244562276314385640070008330082279016825887119920496234213402509426812159970269820484174566546140186374196622865205985072804061323598109612991521239771948515110884560879800153728583074024121384768911011697794917515353230281700584883524525616129460292006511542402433384534412267574245274843248339785807375362160842755935140963094783352710198890671291163951275559799423495967935353088021991493848561171168173845471990132101790771077998162055547179268867773132651228462861655684229022804224706756701792430272103158641865557130430705346993885929869579662128102039406409657624297158813988498636590680686791314654132009732031232297988833699890101268224390146199801800629570028756557136993889952904672294088522231491306186186414225271837951635715436879886351454999936799610270472845687973663906110047540691040298913767719199462676749098475443339215457826957416327524247201479919271502264177863848652711250917146037737294997810567403844921160386534788983987687723488868901611577529049148364049533184369510276027980147768996920885382081583808668644945845123509610876060058043280256216286140335589620608174481505979015837630851824902589180127230242889399200059947092614276341437051690698743807625184857826737655708651879164760840960579898366454546343920573263207437756243421930006242992621500478135776577236348336387107160424026093570536713659097807254840921258237223686910887848279748062341477464874539723738232316943409333339763364179153822518701285052354970810923954771787315130345180468632989544413016793702994696622754639765098443449932793538922842058447416372654697203490517881743007360614191941239736259736384872709864421916722407912606050469752570402772759846021597344412158091083761289057631772792070970415170210837387891931461262228940006878053982996728779916596382459292272022346360944907016415980850081126534908035990241111678903090803322220876386651831516045776253)) a41 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step41 {f : Nat → Bool} (h : Good f s41) : Good f s42 := splice h ok41
def a42 : List Nat := [19481311094466365252747,287123064924724095604334960205500671119,28884498559839123862979032716600468,144231055070788144374274736932257981589,1198462580962195445604309558423,1862084279737208899713297310988,20771534832029731627527569276626190,170161468306633891232992272972762735887,2139382853850444941243904976266,2030448966096610019133438322060,261151591103100416586180062,17525824338742845138919611322623456,80425190398133569222007963554425267711]
def s43 := carry s42 a42
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok42 : fits (run 512 s42 25600 (Replay.Compact.unpack 512 25600 2103010936918167982802521162127576968728831834197126957573078376791457274419232781895359590182719025410634856577770175798988876490110773417898737595335551336070032044821082140880239421184548732697863580169479615240707656870253718928301423802892482893194901414444838942785348537131779716827747285440876133772501738191746986913620177852260700751972407498193349677757888862401784862593418105532819393813740041394843481869202561396662358112517626712438226004618631784737737075322407835827952895618258040493572087157759888757110758939532169332891006080717559135167527283536153179070046712482264439111000562613579585498982385108653910384284823532531502063551498905957132508589300897788188586786616721856719513432587766861906383280110606925816408826391772652859628097884813705569332105184704272832751049812599091606754114401007041170137315993303964617739583415976465442939298849650201658017778037004573819370924595386422246465624716860124332828787648662191083656890328271704804105448085823815693062958638456837107198424030797698414257183464498465278829572410062683717113408337158945777987333168143652044118804865111541483564605484388101355169691093943667159148591528955935769089589072717902488667919824558888300239178251136297665198955026066718851708642636439495612183203237020871683127950362209618243900022572893512656309228921228504376150506850073270206709934438314129730600195511115359811825408958668282083030846567119182892769324962458837207901728034129901051130952286226321428084605236609523527105886397683234973597324227177466770497350994766798486539156875026113487471446317556026600789137274397501607329509807490063244998561238887467903740499013180590937227221337212495380837569774417412101491767893980548126607829167794856551463146320376410761461933326483361610934680348522774963719694489250230440114443404777068008953430467786922326028772840548179971593846479500386889645495929739421406677007797516298555039834959410218539705947228829401274431530689090101859655730181628684581118460255545475653605569620165944481084184472495463840181566839144554472624968037121879776039474389910870135781786003476832132129692129175321555092318864087412634743694336908277441928178956150740231410145024769687464148841144103475230593837587606876393048421577270638748342841013831220721784762018157150500209392657868007811751491915951685771530865572587051038822549396690323085100347626426333179202904069653827447996700322860860722004151798501723515275989380465983018770930043047976557054606165914337100690414579014627287367960120011154590127965574671265755722962077992839354663135873572024737142448224416799057780997852210179940546091418103348121663079983254460716838656433294072673628823467522464193808920988546308568632949398887130641138289614537303889074351619471205489357353715974278902549557683456134972625377924150503130208421756063658649814750405002936600)) a42 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step42 {f : Nat → Bool} (h : Good f s42) : Good f s43 := splice h ok42
def a43 : List Nat := [309521022099644417903715848,20771604159091850724716283287856649,454574999820965605759805123,3783299521305050712449117710024,3387157494051966750932156606162,6896623451314151779536561150027475,6896623444060596861848786101790421,6896504593354197081985826309727958,9168490999321423463885142178850519,841858470868432260984597571288,841876604755654394240877913817,85745347774806713318981529087684830938,2972677039846909659,31879288692395890239197,27156814112127991047902,31878297830102413666017,34682941583427567249122,37783183533699854132963,16949263332255672410804070607667673992121214693,454573966370951908428539622,454574852319145377717315303,16949263332256889503933094422138743815093282536,411049685295701477432813290,265991426614281858456250091,261150114426746624975333100,227304325025471571130574573,16949246990726367712494670701536891749544421102,16949257887739424476530873927251757046985582319,16949257887739018828338800893843278101959862000,372367009952535209028413169,222465965307826231103481586,116925840440068287244398583682000818574624219653875,2535598632217677814875058530036,2297844012811094458693144176373,3723878398533908750318340204278,4278467070700948196155867686648,3724005336777985952314422912761,2070083603224962338983527737082,17930848520775196220440383373338363,9817835173803248191738478056171260,17525824365341722594201208133281536,28884458940920835214720812751185665,249923746626636680276862799100389779202,80427462463834197409725178481660716803,80427462394501091991190860925938231044,166828499292906827820281540474875930373,1176138825676867330785133067982715604199182,15700900757927595275205235797941139492991428367,10142046679641730385371920691554066,11418852748256149682475768741122961816485553971,1328587318357869327663645415054479309596503,34536322565486464952153,114094040923,111947933532,32468593693245193643870,32765308862096431933280,193450859274640665521842020,222464193483615634893596518,286547592640418585009416040,3763566225299019050816625338220,223668987034293813991630701,2535582907033158461037272196975,9168718846787098684572162750736241,10142353727461674522191672728610677,658569085295193262791350301000814854773197333149706103,10385792185696870026214208710010745,380176406963773301834549693397534483523711320774076283,3138925056693471305495694536185092319230827841670539831164,11419097784793466888600653375239019559299606398,10304424831359697510227923646310271,295005056259649692946294657,84416120086069619604328332739973506948,3763491271455138766296455210885,302259497341694917129955206,295010369642523277441132424,93547256457698592356981539955834224057236826646413,10142403245063246333712832389965710,2198811229291168968606778943375,2297877869817215028660267411344,162180744805114668380779995450946643860,2436534405707068896059181262742,134463860240513539758036171143791815581841362184088,3179184777706134166669339158425,295012731402225464567687067,2198845085706867772596064839583,253896265442083553451730848,2198847497065253061516075755426,2139382852078620761445294958500,22728766788543378646950,85080734133484514815473901388221540265,2416686261009979848927722760106,4463129911874487832894739084621588969969063030464640477106,24297059025592330571355402052144875934749598663321166716174697225942919095,2139382849865011472601759639483,261155133310233358740514748,7847317132555608342754781127698286363026113341847342868415,162180744597126237475716571027415820230,374185710904811265724094884156668982184335398865659850,696973396706349784441266505570185579653068,2416724943979443842336330508248,294995610878112840958044123,27155769131878906226653,3114405127308866379431384809985121386489596133347017549800,345602357491833365242932123610838209168161368195541578285707499541629296535537,196320121346129111684086387368565611979988185912924586999514184641389447538687]
def s44 := carry s43 a43
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok43 : fits (run 512 s43 26112 (Replay.Compact.unpack 512 26112 7278354800105164252175414818211297701700972219779894190270009247035532045829460342562265170251867054833339949351942095406177502730774341426138966175942101155827895594071812833480467876428722052815137875081649776284557342051506168219168808637851949540607357712002769167375633617131807521421727062400094813540746821499569430217700056686498290168476916668017620541555027599787862109782073760625359509670932745648324916962258202527116388016453148164957572260952610245633107129853832516007682278058446258695162505581459892528286065832436053937213972152042600642285432248969816555146184357965363010871002277237281351872005310164055970573745140126287071190575805891864464053374770229015343608936799424073923020276277610843197156188163015891594954127232467829268431276504954116387921106210532102860838585613905873314181943653761546662232422175404296291281473150755740488320115996180919026467650423521621681174314722492202373871451176256762304352217310801409856661958666257186841068029734626776509251826306469938576713689374850772955156824743184388518429811771758301827463273430903378449403488506970442561285408737660043223613928168525184837424039422164718530182661454079413632109441033750749917054138565419513348680875167326083757493581799728255450295560688527156324999483930374928441127998160714234489257709990216772915327685183727660958648262296090637633891487023187714350899202816860869150589553139328060211518345440396628593243398541763751106789172543231418742494761731028543694710284615648482067145291269372659455497311455625319583630384153052317560031217310338970226966187686405749020977402399111554252762145948314341153384479569301582308058133282166295365727756723477068590917038669730577966286887973093954178333478827422031537045771991748426963094331362854708268505417147270447732748420403173765677956850064943506628319188499693025519756617702235101551447422054469586817507277558671856409305409651668572709069974209671963624367152195495318933874047271752952074367290578847706595535045101072531439508766647303842201533465874967822668304037937803520078244132500396426655852452510746624620792325844774247527281072989260179984549284556798068907600513775676283740565434820560737712670083506537831971280137355323301196450779373706170637175849659027682149138895457068215797392766105674404552650546201422846202833193452363285290471239177946370307658068574150635770692423125253250227950741301160375239699448647839106780074276675440441666734182861727413725379308483654647435775813972581964465350814228864913667705663283277089804170042873890542126400579407459463314991482842999053838529386364971231659080733236604284024206064251929087956392474617383389017514162795287830326359432343361101413554701501925747409038616855492406769725481102942496191598927782823491890495511186563033862673644366768743849773800006572145197443031626553184142360709277648428723931287079034419051075457385018687067439951992591087903919667100036563317279866329199337114769530999828221567048344741263924825976320267817090230575774630377229756449379918715570533868807206811354438157292728958481470193930252786041147550310015748823261473099394355486083759908772398964879836498445139192135968993803779058875093682309025131609643014397406583437085820141589074700139599738)) a43 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step43 {f : Nat → Bool} (h : Good f s43) : Good f s44 := splice h ok43
def a44 : List Nat := [2178967915869959563756218247176,17850382415795677575277541605959695,1881862310573575060661037983877,3923631618017209848357906850605185761694791201560583137453,83084620153338302257445842384767346925,279811905220483191107787495941193787634,28383297452989361648242775888109940194171694830006250054326604426685638902,83086486135021838211124845531885660424,1198433564970520271754969147660,680621230575413148574165148795774544570713,680621230737672425403378512187352554858859,5575687253105077698322734538191147118853548405,680621897542170555055695369877185833920892,15903231575286415233894889966692735,691536853229558391746044981552677883406789,9902728806977991908914391257845254689028794826,664560877881682346530429811041890056015376573626771967]
def s45 := carry s44 a44
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok44 : fits (run 512 s44 26624 (Replay.Compact.unpack 512 26624 6043990304437802984543399151941071464663841166682031493169404718042338113042563054050040976165717516446660463971652302358903257583552456894739720369154477963616300012205601216516992116073824081382999254864570724069655798291017489121263314994073086960405799688221532666444314323750543697185065688521271502046669643849593875151801202662959332216451796716765259003184475227003159797663427925045208923592346726232097247071345355102020068164106557417587430837440917246599782975539952330866447354659567331083894987627855072547209812013976433067398640315986772058666295121831991953597823602861640710796783690538403490275144475477506292721020976009897150902376289954600684378814258067749045153761785173071485219912006404819413964507741434919174910223357426854102005141054006403738488147539105791628609299112795228304462147140528949314290017349555601826417676051677128318450208851487429917938011283972648226704781792521543411781784607731182171491607267958434025716572886848237535299994515899542401124872006976282124920305001077165985187934734701993393842541464426058061862249016182626350474898402272114457615103864814522200752973546339481317804001375179638679791422752417816711826202757532234253126704221012214933758542969870064181806285906587060278808912654316019079752916575792420063810325683081192971960738559139474575305731343612694969614630199168418088519849162669681340214358144166245450334044380826345639768148131394365669335382771334586963970866964548407523776463550460281960088813281928112659095223580411893050956224442927466127018212249036251646308409795164423234239374482396631334393111154032911903748519636368481421725892598385084011019443716955941374690228576561681018589187433466008660200698961470678350328700229746524686280293021745831609308664546691914239462663117566567903361457422339753324512300342691804884864014353374188589692539926936163751291387291458717755170084419130867626978077267470944706104166299450265776061203988991430727709352281114082479141501625034467282242046812825659905266335703747356884851044351925737092172552184809561767621080624384640782438491018387435364250622734580933062998402567230175089511294203390805471284874164300805769935924567896654364389768063623279706649029292293598665204814214513658238417322064288402078253579986091179663125455528853871206362405392829936213697526609803629190805049431362711351385250580034792323253155750838943082340210071925868553037628258903219313720652792547791670493544406239730476483019416068068413595559348061044800593553870263560718162466030937626370618680225030040857404230703428591936350248266568860387719820454620209279507786345239755811053768537856544739132507598264107091843706598828672025630249019059984918444327558155290088658154389981430905225093008213199544274721535660836109067626133467935807596)) a44 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step44 {f : Nat → Bool} (h : Good f s44) : Good f s45 := splice h ok44
def a45 : List Nat := [461828406732355221535451689,526624538213544294538073147604450755858613188331105287676805442126,957856485420382521106080971619226794572846232777190089,7136924555201437052991870884084226465149938416,1862084283279506311371218119532,73924446933219164777784073301972402130608020137524690115816316,6896474876746411291310057356192752,46773717464491882317063353482389373067152578505722,25962752021863400093065536189557755,15255452046593990711935182681490192458262244351]
def s46 := carry s45 a45
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok45 : fits (run 512 s45 27136 (Replay.Compact.unpack 512 27136 587782419858902185112429634586951462593779565461464728824231931461032444881865810238511319258965829230335062803564283668367538171252783759725835131896681724227683358524985522443422095152225689631703163008273799341733974667592868083914376350773994258701557567129765495819267715068159306083366500336959352176017558970350807167796325450165534714564588023434196684318039071692416812472667298412545251684838163152044932514214171222989217002040941850542871632938216912993659924592488695419334191884695930673057660830284862852075260983478165708704722164667623569395669195713830386917540745404576578477129199288191375596570958495395030677984273554680409354742212675999770393145266704504089051777186681303131154965742167202306076509145677619159366901642837125632938252264767570152066003002980694435322724110913274970405444106721644719671711372381881908351934418331579411666220161502013562169130432292744100114229549971183927981767715489119530386139833317457554602801512988995820840175968868311945790624214730100634690283192427367875368817583568736389399811047289962579074039312053382030986547310611989228080872429285992194850648577029784379501509242324467906392659433328727174371626770295579034273099380473751050813756675079426759348717417804400430671536823380090218145535786473013390708063357934928033999676904730346793960669738826696770721258555866487274995363386853515154603741619245602254570885763169494248688126549936359076270132224157943025894795841517508469550131455181865473825723190428263662264212728839671569508056227380288956313528238767851365700561821796713630906430818282408569471502420672784000064693215438590640476828374460812274751207263792190215795920601080722632813519840960297929289892322113003635264492308028194326024481176937026478004791398117356794907823429200534321856234427266666413616348925700730983992306719876157785432862712424429229685300830268894361382885621503732563935755940654406919686530333220332886351070340969554412878653852022804685913788636898551591598013371561872333134902405989505775040712755523994735780534322059502658725881134249829744922796538855268765168811957054563159773071936015164389205610345012448756301781428528745620118371771465004913672511566183710769132281120786584256146388967644005765146709004444977763552402745007398452509223183091125660865482762934891304618876759632071855932374760407945124471369443429383726006129667631038574373242994629664532143625302762445279004425796362024311389784663609657535778904368685003035270476190783068168645292638932638705025120554518843362855300150198878731124492794146739956079980873671110223475543623287453136688309994234544307926756918543028962076481310547805803080802862931837975794828405032996800896209307541289033465226914841357071484406858120126090328656597669461324070966773983185150707675087359328036)) a45 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step45 {f : Nat → Bool} (h : Good f s45) : Good f s46 := splice h ok45
def a46 : List Nat := [5709671393385995692680657214399798488114326777,19797493822388461071114506871926048,5709513502367744377233610208581950147664211291,478950168424000103425960278191987921530803401087184229,29731492731866256477102373120559374762426201364511059098135923,67236212361556127937830043914736773930904145030525,7136935419645567778785189425830450349371223457,422920385281088463843889788251415724518414021145803680435908308391,5709644170796642017603580144431203946657410495,658540951299264746505505431893104771748798918205566463]
def s47 := carry s46 a46
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok46 : fits (run 512 s46 27648 (Replay.Compact.unpack 512 27648 1032689204255566353911559310654587516627126590819097660995430156740320659197725130811102041565869718909794288022225890907830017923624604590162074628754157154674489032517613633110713367615803136636198136429255026168513127719235907576981725784612874929422220969187094961886326144106497562404542437366910509536082374305883145598054279937819283711578914474650957272244794914881498155589810199056798425446133843031847147376555204544647956212089285730993240197698766506849452624537709328449925340690138355642361851319229198536507516084790098579335258710976939427680253215756640219227119368163023262139216941979430045082524857462150509080298838382336513086823322320213157533303580722574937544733406918059706165285163876802832273329930158640013273623556734091276404394600573358735746298160387792154790218994997182819977128461409516161541579780134011906201780361197776576051619009501682167812494815599273694948498939342656634053834639065020990680035455925120085083621669036536376538586155051035431686078628300057100087653994991151916325919558298923259163507587439527528588307193605058860784668612407422445825221525920736656575138789625069907900468815229533325609116298055015209303812824232535985324351081627038051132205999004493353699706780299325856887000358944432136886322226274286762643783614334893341868475046597607264808279477914807077344643782832555748232373709847656448450527370132175748081373565071032837342665040178876542679994061741166803522086040315108668250382269604818424044476909805639776326934660373318313221684270192199021551222953719793956873355294434022837143732091097437339233423764846945739686555565516598760375268307831213995564759036273788636360484736013411539296087989627337859937198314499785468726801922345558003548931788363153261658529877405926891054034056475170043169484738648533199923595498465275530903426432489300028426217262677585187016471218867433341002135952242657083454026959523492411073429048407492896860581736481718566441460077837832390850577086481685205159828232530871953692090617668248208400768916573622599921224997085032444257773848232444997221481150193244778834043397028811092786055987994352514354244982411988270146374515276671905165219640330577536344489504127898636864590069994147608280643878642256790799674279490331049900383145475345151362760670175877977112179195959457049930603072787060746285450162482370712673738670731120105385764594674746844133786055880281496064640163564040177493478784695172131993942591466587283022369043306287148783653346844211426724487200394958971990365478511385414701168576500233137182139699148984589923097370205277461583486287301932951070834597221509813512048476527163607099203184770969498520193497516298352569725993979730009179859178494165861588376938241604978048403588754539018124695268540545476288683092398658693390550028)) a46 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step46 {f : Nat → Bool} (h : Good f s46) : Good f s47 := splice h ok46
def a47 : List Nat := [57828314291520586587386954406160428629,696981371100293407161163755308812784037815,5709644176778167998635701572498335717918961600,35339907245162199443231102334476741086229460926980505715492686969023164356,694492428827114998596959536530681024810119210725470156,3853587657018808342373094936010604549861567488042355111930242832344728875586379074011160203229847094520785403186069565400,1630497370709406910857951300662517707821947181800214891091394599409587626128371711]
def s48 := carry s47 a47
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok47 : fits (run 512 s47 28160 (Replay.Compact.unpack 512 28160 1200950476100655278524460881775196298143108537397122054597654659871691360519063854108903710533473219726612460771685604417207054394618018510070035716303886270550265752027676209748529371964284678822779106403462357140606136222957643203709734089628512269599944673567552281563091352364005071845155085400285447816435810289281135177230488923678734094041926131296402615857895879781888176523927855508819639639615357328610003398432855330306747347258026708991224139224851181990686086576489255473547302463450638877264573650315261053228145947185580314847070296490348856757296446633235397433334843382034472209856165216826827090084294519091246577801417564816442397057651435892113966116023011169294493543558925544210367554382638468533938179373184553377862886002236301388967434579615140538978856608158593845983508659451437680072228382929123574146710561955867846881546471142743836138120342281280317686827585853722507768925165454976243649535127256091741139980678982183364740585881399185366951588523945830574916151476681512176569964011581744250091171898339500932667358673968314949931291686159770480733765209004231910229177812406490843732858930026755019303919110235877931322304793407373870666053941628279494015276586162783125373651568001270299339752963677427936641183901117133235575572749206867409251552380823359050558147291660198125237302840133731947283649455143485912464352491430880474875360297010223785849807112918119446373338976969682104651851347889499566738273299036858770932618275715094380873903811088673801981845634634204461818420462001702351721412733366326539327396583704844681862157787267276469601025814550247301746351447789334238690165641598315846872903139266170086770604215002086981882051589980221234820897187993860924204470704321683959803887112712245254653901661011456300181943320241111766058082710338104266687312010608683656999891573378604942473602606534947116157889314559682604592833755501447542209183402870654666408866818560571939199155205227786198994814249730971527407952666273384586382429504638473435670197867636679625417243588145029372540436490892686481427243197650753699030521001173077877362766505686022506787727872801275684725145083215828797770487513051836333082856902886067129845325765704498655153829120704184796538305108723903743923669549570601238461436319024952818530580498315370834750248685905876071076302865535952488005929273792002371437929642582774151691882285887547504721747484646337298889172074804472180763097993371006727620394703680513772373471343884470489205280568041990709888685541935193394051519356982295983284329136183244734307342011911143474829147456495938472232387899395259948272880141571121995883609238023241049698429608357483935744865109625179985842148548811462513664876821201150321777915788683311297748742806824217059641410567503108428630962113)) a47 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step47 {f : Nat → Bool} (h : Good f s47) : Good f s48 := splice h ok47
def a48 : List Nat := [85077488205111361981914999141907493345,653405954328474402557694700355172387975665,70000367894758509311485116440128678171885726536813144519820274433489766380000768985561732424687186431]
def s49 := carry s48 a48
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok48 : fits (run 512 s48 28672 (Replay.Compact.unpack 512 28672 960109915932469557000690961714094108063815699251547536737185625282993697107502224862066986260906105662636403226539008941118265455540418421091566713291966773569863529852840011570556963605575546213257628116866941648276480676208865608709435723757031540797547064591726934190577575740815491915409663671298010737289691111583924187560968685507172734810730839888304121332197270560573658989709118479594718900054026031630791658823781444201498813258185262612413862673618860451895832014143167323366747688123178720058912062424666626736747256942274868833565987411382425259302252460363502127475377467725877453774704714144748981043339088492595863219352416070456794849986343243556028432134516004682274835297730062388577862511067305751474172819100741400128370172328280468943091874128796255398827731112341400177531937771179360088648452037227416567486160500631658422939773128313361073842535956588296321627699309835174306962416035127947645544986116914489696571407152895075335816692534404774480381235509625686640080392470427141540717482815879714135188001280329911677560644838668147687242142363451500847528013473408010083049068770015425116422201134569287503599797348040971697145475535983092791861167696485547084684282906799672869610164043916083141187916882387309293178271311974566034410548786316635659428872617402198838270610490438466679753987480510999567331068647225058830409874368371749586908105692513964282335302395003612167547796266077607585959043250249921018890715375878954977078586190126451869542474902867800499645771658691439572257349321071673816076859790057132666960192732297405096766439230239702547082969395753490397954240732292732153090562318289091896275422153851118164906237595088790670085381211875338180540057795226810754214647329090271941642561846334724459657959843321219623416315486424138790105571657168254267016236074523666819375767714153069016539379751543224656786208358557193477743025090996775592346546524568378087076595395771372856699310066606264235222363721218549554220525674305682874110948716612295381330774625293944527821180608638686587748802937874110805956670817122147558707329245979400665925586911882638089008199538032161387618191914053059681996471647295376152271213823301391417490519133809661769060951902166729620748379081415873605345020090432879631451168607328616949637654473994196570462897844459409211020195691973961141467564065650235200122954077783606331758043286941375247710973771725940419694742572660509453603706969331291147543750915537056280906557054680614710030143143195413636855921932829330269716626240890870704321329605044470715018705102867500041891707655010657007374937367480116494296800511251092367781925249605765284256314719408698908561903928669293000747728603658524121008660070591476231845160655790439693592865423322544322409871821073058714477456408)) a48 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step48 {f : Nat → Bool} (h : Good f s48) : Good f s49 := splice h ok48
def a49 : List Nat := [102765483807699128174178855]
def s50 := carry s49 a49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem ok49 : fits (run 40 s49 29184 (Replay.Compact.unpack 40 29184 2769238623117150751619647261322864669715045309728002427670124826908308144304767567592917787482232638396249068928636170729448960451123830812163391477476451531187114347665113876253772117575104672736564573430113)) a49 = true := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem step49 {f : Nat → Bool} (h : Good f s49) : Good f s50 := splice h ok49
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem last (f : Nat → Bool) (c : Cert012456.Roots f) : Sat f 38685626227740701360390176 := by
  have h := step49 (step48 (step47 (step46 (step45 (step44 (step43 (step42 (step41 (step40 (step39 (step38 (step37 (step36 (step35 (step34 (step33 (step32 (step31 (step30 (step29 (step28 (step27 (step26 (step25 (step24 (step23 (step22 (step21 (step20 (step19 (step18 (step17 (step16 (step15 (step14 (step13 (step12 (step11 (step10 (step9 (step8 (step7 (step6 (step5 (step4 (step3 (step2 (step1 (step0 (start c)))))))))))))))))))))))))))))))))))))))))))))))))) 29223
  rw [show get s50 29223 = 38685626227740701360390176 by decide +kernel] at h
  exact h
end Packed012456
open Q7.Orbit012456
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he h0 h1 h2 h3 h4 h5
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
  have bit3 : assign z 2 = true := by
    have eq : assign z 2 = true ↔ Seen z 1 0 := cell (x:=1) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h3.mpr trivial)
  have bit4 : assign z 10 = true := by
    have eq : assign z 10 = true ↔ Seen z 9 0 := cell (x:=9) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h4.mpr trivial)
  have bit5 : assign z 42 = true := by
    have eq : assign z 42 = true ↔ Seen z 41 0 := cell (x:=41) (s:=0) (by decide) (by decide)
    simp only [Seen,col,pack,layer] at eq
    simp at eq
    exact eq.mpr (h5.mpr trivial)
  have choices : ∀ i : Nat, (38685626227740701360390176 : Nat).testBit i → i=5 ∨ i=18 ∨ i=21 ∨ i=41 ∨ i=46 ∨ i=85 := by
    intro k hk
    have bound : k < 434 := by
      by_contra! e
      have lt : (38685626227740701360390176 : Nat) < 2^k := lt_of_lt_of_le (show (38685626227740701360390176 : Nat)<2^434 by decide +kernel) (Nat.pow_le_pow_right (by decide) e)
      rw [Nat.testBit_lt_two_pow lt] at hk
      contradiction
    exact (show ∀ i : Fin 434, (38685626227740701360390176 : Nat).testBit i.val → i.val=5 ∨ i.val=18 ∨ i.val=21 ∨ i.val=41 ∨ i.val=46 ∨ i.val=85 by decide +kernel) ⟨k,bound⟩ hk
  rcases choices i hit with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bit0,bit1,bit2,bit3,bit4,bit5] at ok
